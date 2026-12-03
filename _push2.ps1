$ErrorActionPreference = 'Stop'

Add-Type @"
using System;
using System.Runtime.InteropServices;
public class CredMan4 {
  [StructLayout(LayoutKind.Sequential, CharSet=CharSet.Unicode)]
  public struct CRED { public int Flags; public int Type; public string TargetName; public string Comment;
    public long LastWritten; public int BlobSize; public IntPtr Blob; public int Persist;
    public int AttrCount; public IntPtr Attrs; public string TargetAlias; public string UserName; }
  [DllImport("advapi32.dll", SetLastError=true, CharSet=CharSet.Unicode)]
  public static extern bool CredReadW(string target, int type, int flags, out IntPtr cred);
  [DllImport("advapi32.dll")] public static extern void CredFree(IntPtr cred);
  public static string Blob(string target) {
    IntPtr p; if (!CredReadW(target, 1, 0, out p)) return null;
    CRED c = (CRED)Marshal.PtrToStructure(p, typeof(CRED));
    byte[] b = new byte[c.BlobSize];
    if (c.BlobSize > 0) Marshal.Copy(c.Blob, b, 0, c.BlobSize);
    CredFree(p);
    return System.Text.Encoding.UTF8.GetString(b).TrimEnd((char)0);
  }
}
"@

$tok = [CredMan4]::Blob('gh:github.com:Marscarponetomako')
if (-not $tok) { Write-Output 'NO_TOKEN'; exit 1 }

$b64 = [Convert]::ToBase64String([Text.Encoding]::ASCII.GetBytes("x-access-token:$tok"))
$auth = "AUTHORIZATION: basic $b64"
$env:GIT_TERMINAL_PROMPT = '0'
$env:GCM_INTERACTIVE = 'never'

$dir = 'C:\Users\21790\.minimax\sessions\mvs_5f9eecc14c7d42e9b55bfc278a9fe8c5\workspace\goldbach-chen-window'
Set-Location -LiteralPath $dir
Write-Output ("CWD = " + (Get-Location).Path)

git init -q
git add -A
git -c user.name='Marscarponetomako' -c user.email='2179067523@qq.com' commit -q -m '例外集攻关材料：Codex §20-§22 + 我们的 M36-M51'
git branch -M main
git remote remove origin 2>$null
git remote add origin 'https://github.com/Marscarponetomako/goldbach-chen-window.git'
git -c "http.https://github.com/.extraheader=$auth" push -u origin main 2>&1 | ForEach-Object { Write-Output ("PUSH: " + $_) }
Write-Output ("PUSH_EXIT=" + $LASTEXITCODE)

$hdr = @{ Authorization = "Bearer $tok"; 'User-Agent' = 'mcode'; Accept = 'application/vnd.github+json' }
$tr = Invoke-RestMethod -Method Get -Uri 'https://api.github.com/repos/Marscarponetomako/goldbach-chen-window/git/trees/main?recursive=1' -Headers $hdr -UseBasicParsing
Write-Output ("TREE entries = " + $tr.tree.Count)
$tr.tree | ForEach-Object { Write-Output ("  " + $_.path + "  " + $_.size) }
