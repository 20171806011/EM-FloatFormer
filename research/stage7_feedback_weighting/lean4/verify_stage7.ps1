param(
    [string]$LabRoot = "C:\lean4\math_lab"
)

$ErrorActionPreference = 'Stop'
$ScriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$Stage7Dir = Join-Path $ScriptDir "Stage7"
$VerifyPs1 = Join-Path $LabRoot "verify.ps1"

if (-not (Test-Path -LiteralPath $VerifyPs1)) {
    Write-Error "verify.ps1 not found under LabRoot=$LabRoot. Provide a Lean 4.36.0 + Mathlib4 project root."
    exit 2
}

$tc = (Get-Content -Raw (Join-Path $LabRoot "lean-toolchain")).Trim()
Write-Output "=== Stage 7 Lean 4 Reproducible Kernel Audit ==="
Write-Output "lean-toolchain: $tc"
if (Test-Path (Join-Path $LabRoot "lake-manifest.json")) {
    $mh = (Get-FileHash -Algorithm SHA256 (Join-Path $LabRoot "lake-manifest.json")).Hash
    Write-Output "lake-manifest.json SHA256: $mh"
}

$modules = @(
    "BinaryCache.lean",
    "QuarterTurnLeak.lean",
    "RankTraceBatch.lean",
    "TriangularGaussian.lean"
)

$allOk = $true
foreach ($m in $modules) {
    $full = Join-Path $Stage7Dir $m
    Write-Output ""
    Write-Output ">>> Verifying $m"
    & powershell -ExecutionPolicy Bypass -File $VerifyPs1 $full
    if ($LASTEXITCODE -ne 0) {
        Write-Output "FAILED: $m (exit=$LASTEXITCODE)"
        $allOk = $false
    }
}

if (-not $allOk) {
    Write-Output "OVERALL_LEAN_AUDIT: FAILED"
    exit 1
}
Write-Output "OVERALL_LEAN_AUDIT: ALL_MODULES_VERIFIED_CLEAN"
exit 0
