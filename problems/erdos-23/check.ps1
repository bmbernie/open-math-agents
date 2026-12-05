param(
  [string]$Lean = 'lean',
  [string]$Target = 'GraphReduction',
  [string]$OutputDirectory,
  [int]$MemoryMiB = 5300,
  [switch]$Rebuild
)

$ErrorActionPreference = 'Stop'
$workspace = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
if (-not $OutputDirectory) {
  $OutputDirectory = Join-Path $workspace '.lake/build/erdos-23'
}
$output = (New-Item -ItemType Directory -Force -Path $OutputDirectory).FullName
$packages = Join-Path $workspace '.lake/packages'
if (-not (Test-Path -LiteralPath $packages -PathType Container)) {
  throw 'The workspace Mathlib packages are missing from .lake/packages.'
}

$byModule = @{}
foreach ($file in Get-ChildItem -LiteralPath $PSScriptRoot -Recurse -Filter '*.lean') {
  if ($byModule.ContainsKey($file.BaseName)) {
    throw "Two sources define module $($file.BaseName)."
  }
  $byModule[$file.BaseName] = $file
}
if (-not $byModule.ContainsKey($Target)) {
  throw "Unknown Erdős 23 module $Target."
}

$finished = [System.Collections.Generic.HashSet[string]]::new()
$inProgress = [System.Collections.Generic.HashSet[string]]::new()

function Build-LeanModule([string]$module) {
  if ($finished.Contains($module)) { return }
  if (-not $inProgress.Add($module)) { throw "Circular import involving $module." }

  $source = $byModule[$module]
  $artifact = Join-Path $output "$module.olean"
  $latestInput = $source.LastWriteTimeUtc
  foreach ($line in [System.IO.File]::ReadLines($source.FullName)) {
    if ($line -match '^\s*import\s+(\S+)') {
      $dependency = $Matches[1]
      if (-not $byModule.ContainsKey($dependency)) { continue }
      Build-LeanModule $dependency
      $dependencyTime = (Get-Item -LiteralPath (Join-Path $output "$dependency.olean")).LastWriteTimeUtc
      if ($dependencyTime -gt $latestInput) { $latestInput = $dependencyTime }
    }
  }

  if ($Rebuild -or -not (Test-Path -LiteralPath $artifact) -or
      (Get-Item -LiteralPath $artifact).LastWriteTimeUtc -lt $latestInput) {
    $staged = Join-Path $output "$module.new.olean"
    if (Test-Path -LiteralPath $staged) { Remove-Item -LiteralPath $staged }
    & $Lean -j 1 -M $MemoryMiB -o $staged $source.FullName
    if ($LASTEXITCODE -ne 0 -or -not (Test-Path -LiteralPath $staged)) {
      throw "Lean failed while checking $module."
    }
    Move-Item -LiteralPath $staged -Destination $artifact -Force
    Write-Output "Checked $module"
  }
  [void]$inProgress.Remove($module)
  [void]$finished.Add($module)
}

$oldLeanPath = $env:LEAN_PATH
$packagePaths = @(Get-ChildItem -LiteralPath $packages -Directory | ForEach-Object {
  Join-Path $_.FullName '.lake/build/lib/lean'
})
$env:LEAN_PATH = (@($output) + $packagePaths + @($oldLeanPath)) -join [System.IO.Path]::PathSeparator
Push-Location $workspace
try {
  Build-LeanModule $Target
  Write-Output "Lean accepted $Target"
} finally {
  Pop-Location
  $env:LEAN_PATH = $oldLeanPath
}
