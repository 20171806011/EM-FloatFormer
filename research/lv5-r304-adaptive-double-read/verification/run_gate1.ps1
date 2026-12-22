[CmdletBinding()]
param(
    [string]$AuthorRoot = "C:\Users\李则徐\.gemini\antigravity\scratch\r304_formalization_and_papers",
    [string]$WorktreeRoot = "C:\Users\李则徐\.gemini\antigravity\scratch\EM-FloatFormer-r304-formalization",
    [string]$Branch = "research/r304-formalization-and-papers",
    [string]$ProxyUrl = "http://127.0.0.1:10808",
    [string]$GateResultPath = "C:\Users\李则徐\.gemini\antigravity\scratch\teamwork\4eb56f46-57d9-4886-a3f5-885befd5594b\.agents\teamwork\orchestrator\GATE_RESULT.md",
    [switch]$StaticOnly,
    [switch]$SkipLatex,
    [switch]$SkipCommitAndPush
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Continue"

$utf8NoBom = New-Object System.Text.UTF8Encoding($false)
$auditPy = Join-Path $PSScriptRoot "audit_static.py"
$cloudCiPs1 = Join-Path $PSScriptRoot "check_cloud_ci.ps1"

$staticMd = Join-Path $env:TEMP "r304_static_audit.md"
$staticJson = Join-Path $env:TEMP "r304_static_audit.json"
$ciMd = Join-Path $env:TEMP "r304_cloud_ci_audit.md"
$ciJson = Join-Path $env:TEMP "r304_cloud_ci_audit.json"

$pyArgs = @(
    $auditPy,
    "--author-root", $AuthorRoot,
    "--worktree-root", $WorktreeRoot,
    "--md-out", $staticMd,
    "--json-out", $staticJson
)
if ($SkipLatex) {
    $pyArgs += "--skip-latex"
}

Write-Host "=== Step 1: Static Pre-Flight, LaTeX Build & Parity, Cross-Deliverable Consistency ==="
& python @pyArgs
$staticRc = $LASTEXITCODE

$staticSummary = if (Test-Path -LiteralPath $staticMd) { [System.IO.File]::ReadAllText($staticMd, $utf8NoBom) } else { "Static audit produced no markdown summary." }

if ($staticRc -ne 0) {
    $failReport = @(
        "# Gate 1 Verification Result: FAIL",
        "",
        "- **Timestamp (UTC)**: $((Get-Date).ToUniversalTime().ToString('yyyy-MM-ddTHH:mm:ssZ'))",
        "- **Stage Failed**: Local Static Pre-Flight / LaTeX / Cross-Deliverable Audit",
        "- **Cloud CI**: Not triggered (blocked by local pre-flight failure)",
        "",
        $staticSummary
    ) -join "`n"
    $gateDir = Split-Path -Parent $GateResultPath
    if (-not (Test-Path -LiteralPath $gateDir)) { New-Item -ItemType Directory -Path $gateDir -Force | Out-Null }
    [System.IO.File]::WriteAllText($GateResultPath, $failReport, $utf8NoBom)
    Write-Error "Local static pre-flight failed (exit $staticRc). Wrote failure report to $GateResultPath"
    exit $staticRc
}

if ($StaticOnly) {
    Write-Host "StaticOnly mode passed (exit 0). Skipping git push and Cloud CI."
    exit 0
}

Write-Host "=== Step 2: Git Push & Cloud CI Verification (r304-lean-and-audit.yml) ==="
$ciArgs = @{
    WorktreeRoot      = $WorktreeRoot
    Branch            = $Branch
    ProxyUrl          = $ProxyUrl
    CiSummaryMdOut    = $ciMd
    CiSummaryJsonOut  = $ciJson
}
if ($SkipCommitAndPush) {
    $ciArgs["SkipCommitAndPush"] = $true
}

$ciOutput = & $cloudCiPs1 @ciArgs
$ciRc = $LASTEXITCODE

$ciSummary = if (Test-Path -LiteralPath $ciMd) { [System.IO.File]::ReadAllText($ciMd, $utf8NoBom) } else { "Cloud CI audit produced no markdown summary." }
$ciMetaLine = ($ciOutput | Where-Object { $_ -is [string] -and $_.Trim().StartsWith("{") } | Select-Object -Last 1)
$ciMeta = $null
if (-not [string]::IsNullOrWhiteSpace($ciMetaLine)) {
    try { $ciMeta = $ciMetaLine | ConvertFrom-Json } catch {}
}

$ciHeaderLines = @("## Cloud CI Run Details", "")
if ($null -ne $ciMeta) {
    $ciHeaderLines += @(
        "- **Workflow**: ``r304-lean-and-audit.yml``",
        "- **Branch**: ``$Branch``",
        "- **Commit SHA**: ``$($ciMeta.head_sha)``",
        "- **Run ID**: ``$($ciMeta.run_id)``",
        "- **Run URL**: $($ciMeta.run_url)",
        "- **Status / Conclusion**: ``$($ciMeta.status)`` / ``$($ciMeta.conclusion)``",
        ""
    )
} else {
    $ciHeaderLines += @("- **CI Exit Code**: ``$ciRc``", "")
}

$statusLabel = if ($ciRc -eq 0) { "PASS" } else { "FAIL" }
$timestamp = (Get-Date).ToUniversalTime().ToString("yyyy-MM-ddTHH:mm:ssZ")

$fullReport = @(
    "# R304 Gate 1 Audit & Cloud CI Report ($statusLabel)",
    "",
    "- **Timestamp (UTC)**: $timestamp",
    "- **Authoring Root**: ``$AuthorRoot``",
    "- **Worktree Root**: ``$WorktreeRoot``",
    "",
    $staticSummary,
    ($ciHeaderLines -join "`n"),
    $ciSummary
) -join "`n"

$authorAuditReport = Join-Path (Join-Path $AuthorRoot "verification") "AUDIT_REPORT.md"
$worktreeAuditReport = Join-Path (Join-Path $WorktreeRoot "research\lv5-r304-adaptive-double-read\verification") "AUDIT_REPORT.md"

[System.IO.File]::WriteAllText($authorAuditReport, $fullReport, $utf8NoBom)
[System.IO.File]::WriteAllText($worktreeAuditReport, $fullReport, $utf8NoBom)

$gateDir = Split-Path -Parent $GateResultPath
if (-not (Test-Path -LiteralPath $gateDir)) { New-Item -ItemType Directory -Path $gateDir -Force | Out-Null }
$gateReport = @(
    "# GATE_RESULT: $statusLabel",
    "",
    "- **Timestamp (UTC)**: $timestamp",
    "- **Canonical Audit Report**: ``$authorAuditReport``",
    "",
    $staticSummary,
    ($ciHeaderLines -join "`n"),
    $ciSummary
) -join "`n"
[System.IO.File]::WriteAllText($GateResultPath, $gateReport, $utf8NoBom)

if ($ciRc -ne 0) {
    Write-Error "Cloud CI verification failed (exit $ciRc). See $GateResultPath"
    exit $ciRc
}

Write-Host "Gate 1 PASSED. Reports written to $authorAuditReport and $GateResultPath"
exit 0
