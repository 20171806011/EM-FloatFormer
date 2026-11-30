param(
    [string]$MathLabRoot = $env:MATH_LAB_ROOT
)
$ErrorActionPreference = "Stop"
if ([string]::IsNullOrWhiteSpace($MathLabRoot)) {
    throw "MATH_LAB_ROOT is not set. Pass -MathLabRoot or set env:MATH_LAB_ROOT."
}
$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$srcDir = Join-Path $scriptDir "Stage8Math"
$verifyScript = Join-Path $MathLabRoot "verify.ps1"
if (-not (Test-Path $verifyScript)) {
    throw "Local Mathlib4 verify.ps1 not found at $verifyScript. Pass -MathLabRoot <path>."
}
$dstDir = Join-Path $MathLabRoot "MathLab\Projects\Stage8Math"
New-Item -ItemType Directory -Force -Path $dstDir | Out-Null

$modules = @(
    "Prelude.lean",
    "M8MemoryTradeoff.lean",
    "M6M7HostFrontier.lean",
    "M9M5FeedbackIdent.lean",
    "M1M4Frontier.lean"
)
foreach ($f in $modules) {
    Copy-Item (Join-Path $srcDir $f) (Join-Path $dstDir $f) -Force
    Write-Host "=== Verifying Stage8Math/$f ==="
    & powershell -NoProfile -ExecutionPolicy Bypass -File $verifyScript "MathLab\Projects\Stage8Math\$f"
    if ($LASTEXITCODE -ne 0) {
        throw "Lean 4 verification FAILED for $f"
    }
}
Write-Host "ALL 5 STAGE 8 LEAN 4.36.0 MODULES VERIFIED CLEAN."
