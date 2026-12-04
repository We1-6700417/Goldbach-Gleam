param(
    [Parameter(Mandatory)]
    [string] $SourceDirectory,
    [string] $Lean = 'lean',
    [switch] $Rebuild
)

$ErrorActionPreference = 'Stop'
$source = (Resolve-Path -LiteralPath $SourceDirectory).Path
$runner = (Get-Command $Lean -CommandType Application).Source
$weight = Join-Path $source 'PsiAnchorTrillionWeight.lean'
$merge = Join-Path $source 'PsiAnchorTrillionLargeReplay.lean'
$batchImports = Select-String -LiteralPath $merge -Pattern '^import (PsiAnchorTrillionLargeBatch\d+)$'
if (-not $batchImports) { throw "No batch imports found in $merge" }
$batches = foreach ($match in $batchImports) {
    Join-Path $source ($match.Matches[0].Groups[1].Value + '.lean')
}

$priorLeanPath = $env:LEAN_PATH
$sourcePath = if ($priorLeanPath) { "$source$([IO.Path]::PathSeparator)$priorLeanPath" } else { $source }
Push-Location -LiteralPath $source
try {
    $env:LEAN_PATH = $sourcePath
    $weightTime = [DateTime]::MinValue
    $batchTime = [DateTime]::MinValue
    foreach ($file in @($weight) + @($batches) + @($merge)) {
        $inputFile = Get-Item -LiteralPath $file
        $outputPath = [IO.Path]::ChangeExtension($file, '.olean')
        $outputFile = Get-Item -LiteralPath $outputPath -ErrorAction SilentlyContinue
        $cutoff = @($inputFile.LastWriteTimeUtc, $weightTime, $(if ($file -eq $merge) { $batchTime })) |
            Sort-Object -Descending | Select-Object -First 1
        if ($Rebuild -or -not $outputFile -or $outputFile.LastWriteTimeUtc -lt $cutoff) {
            Write-Output "$(Get-Date -Format s) $($inputFile.BaseName) starts"
            $temporary = [IO.Path]::ChangeExtension($file, '.pending.olean')
            & $runner -j 1 -s 65536 -o $temporary $file
            if ($LASTEXITCODE -ne 0) { throw "$file failed with exit code $LASTEXITCODE" }
            Move-Item -LiteralPath $temporary -Destination $outputPath -Force
            $outputFile = Get-Item -LiteralPath $outputPath
            Write-Output "$(Get-Date -Format s) $($inputFile.BaseName) verified"
        }
        if ($file -eq $weight) { $weightTime = $outputFile.LastWriteTimeUtc }
        elseif ($file -ne $merge -and $outputFile.LastWriteTimeUtc -gt $batchTime) { $batchTime = $outputFile.LastWriteTimeUtc }
    }
} finally {
    $env:LEAN_PATH = $priorLeanPath
    Pop-Location
}
