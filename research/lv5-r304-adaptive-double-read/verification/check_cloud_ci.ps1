[CmdletBinding()]
param(
    [string]$WorktreeRoot = "C:\Users\李则徐\.gemini\antigravity\scratch\EM-FloatFormer-r304-formalization",
    [string]$Branch = "research/r304-formalization-and-papers",
    [string]$WorkflowFile = "r304-lean-and-audit.yml",
    [string]$ProxyUrl = "http://127.0.0.1:10808",
    [string]$CommitMessage = "feat(r304): add Lean 4 S79 formalization, Papers 1 & 2, and verification suite",
    [string]$CiSummaryJsonOut = "",
    [string]$CiSummaryMdOut = "",
    [switch]$SkipCommitAndPush
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Continue"

function Fail([string]$Message) {
    Write-Error $Message
    exit 1
}

if (-not (Test-Path -LiteralPath $WorktreeRoot)) {
    Fail "Worktree root not found: $WorktreeRoot"
}

$currentBranch = (& git -C $WorktreeRoot branch --show-current 2>&1).Trim()
if ($LASTEXITCODE -ne 0) {
    Fail "Failed to inspect git branch in $WorktreeRoot"
}
if ($currentBranch -ne $Branch) {
    Fail "Refusing to operate on branch '$currentBranch' (expected '$Branch')."
}
if ($currentBranch -eq "main" -or $currentBranch -eq "master") {
    Fail "Refusing to push to protected branch '$currentBranch'."
}

$env:HTTP_PROXY = $ProxyUrl
$env:HTTPS_PROXY = $ProxyUrl
$env:http_proxy = $ProxyUrl
$env:https_proxy = $ProxyUrl

if (-not $SkipCommitAndPush) {
    $sub = "research/lv5-r304-adaptive-double-read"
    $stagePaths = @(
        "$sub/lean4",
        "$sub/papers/paper1_cap_core/main.tex",
        "$sub/papers/paper1_cap_core/main.pdf",
        "$sub/papers/paper2_analytical/main.tex",
        "$sub/papers/paper2_analytical/main.pdf",
        "$sub/verification",
        ".github/workflows/$WorkflowFile"
    )

    foreach ($sp in $stagePaths) {
        $full = Join-Path $WorktreeRoot $sp
        if (-not (Test-Path -LiteralPath $full)) {
            Fail "Expected deliverable path missing before staging: $full"
        }
    }

    & git -C $WorktreeRoot add -- $stagePaths
    if ($LASTEXITCODE -ne 0) {
        Fail "git add failed with exit code $LASTEXITCODE"
    }

    & git -C $WorktreeRoot diff --cached --quiet
    if ($LASTEXITCODE -eq 1) {
        & git -C $WorktreeRoot commit -m $CommitMessage
        if ($LASTEXITCODE -ne 0) {
            Fail "git commit failed with exit code $LASTEXITCODE"
        }
    } elseif ($LASTEXITCODE -ne 0) {
        Fail "git diff --cached --quiet failed with exit code $LASTEXITCODE"
    } else {
        Write-Host "No new staged changes to commit; proceeding to push HEAD."
    }

    Write-Host "Pushing $Branch via $ProxyUrl ..."
    & git -C $WorktreeRoot -c "http.proxy=$ProxyUrl" -c "https.proxy=$ProxyUrl" push -u origin $Branch
    if ($LASTEXITCODE -ne 0) {
        Fail "git push failed with exit code $LASTEXITCODE"
    }
}

$headSha = (& git -C $WorktreeRoot rev-parse HEAD 2>&1).Trim()
if ($LASTEXITCODE -ne 0 -or [string]::IsNullOrWhiteSpace($headSha)) {
    Fail "Could not resolve HEAD SHA in $WorktreeRoot"
}
Write-Host "Tracking GitHub Actions workflow '$WorkflowFile' for commit $headSha ..."

Push-Location $WorktreeRoot
try {
    $matchedRun = $null
    $deadline = (Get-Date).AddSeconds(180)
    while ((Get-Date) -lt $deadline) {
        $jsonText = & gh run list --workflow $WorkflowFile --branch $Branch --limit 10 --json databaseId,headSha,status,conclusion,url 2>&1
        if ($LASTEXITCODE -eq 0 -and -not [string]::IsNullOrWhiteSpace($jsonText)) {
            $runs = $jsonText | ConvertFrom-Json
            foreach ($r in $runs) {
                if ($r.headSha -eq $headSha) {
                    $matchedRun = $r
                    break
                }
            }
            if ($null -ne $matchedRun) {
                break
            }
        }
        Start-Sleep -Seconds 5
    }

    if ($null -eq $matchedRun) {
        Fail "Timed out waiting for GitHub Actions run for commit $headSha"
    }

    $runId = [string]$matchedRun.databaseId
    $runUrl = [string]$matchedRun.url
    Write-Host "Found CI run ID $runId ($runUrl). Watching until completion ..."

    & gh run watch $runId --exit-status
    $watchRc = $LASTEXITCODE

    $runInfoJson = & gh run view $runId --json databaseId,headSha,status,conclusion,url,createdAt,updatedAt 2>&1
    if ($LASTEXITCODE -ne 0) {
        Fail "Failed to inspect run metadata for $runId"
    }
    $runInfo = $runInfoJson | ConvertFrom-Json

    $logFile = Join-Path $env:TEMP "r304_ci_run_${runId}.log"
    $logLines = & gh run view $runId --log 2>&1
    if ($LASTEXITCODE -ne 0) {
        Fail "Failed to download CI log for run $runId"
    }
    $utf8NoBom = New-Object System.Text.UTF8Encoding($false)
    [System.IO.File]::WriteAllLines($logFile, [string[]]$logLines, $utf8NoBom)

    $auditPy = Join-Path $PSScriptRoot "audit_static.py"
    $tmpMd = if ([string]::IsNullOrWhiteSpace($CiSummaryMdOut)) { Join-Path $env:TEMP "r304_ci_summary_${runId}.md" } else { $CiSummaryMdOut }
    $tmpJson = if ([string]::IsNullOrWhiteSpace($CiSummaryJsonOut)) { Join-Path $env:TEMP "r304_ci_summary_${runId}.json" } else { $CiSummaryJsonOut }

    & python $auditPy --parse-ci-log $logFile --md-out $tmpMd --json-out $tmpJson
    $axiomRc = $LASTEXITCODE

    if ($watchRc -ne 0 -or $runInfo.conclusion -ne "success") {
        Fail "Cloud CI run $runId did not succeed (watchRc=$watchRc, conclusion=$($runInfo.conclusion), url=$runUrl)"
    }
    if ($axiomRc -ne 0) {
        Fail "Cloud CI AxiomAudit log inspection failed for run $runId (see $tmpMd)"
    }

    $resultObj = [PSCustomObject]@{
        run_id     = $runId
        run_url    = $runUrl
        head_sha   = $headSha
        status     = $runInfo.status
        conclusion = $runInfo.conclusion
        log_file   = $logFile
        md_file    = $tmpMd
        json_file  = $tmpJson
    }
    Write-Host ($resultObj | ConvertTo-Json -Compress)
    exit 0
}
finally {
    Pop-Location
}
