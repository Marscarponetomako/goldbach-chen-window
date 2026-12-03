$ErrorActionPreference = 'Stop'

Add-Type @"
using System;
using System.Runtime.InteropServices;
public class CredMan3 {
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

$tok = [CredMan3]::Blob('gh:github.com:Marscarponetomako')
if (-not $tok) { Write-Output 'NO_TOKEN'; exit 1 }
$hdr = @{ Authorization = "Bearer $tok"; 'User-Agent' = 'mcode'; Accept = 'application/vnd.github+json' }

$repo = 'goldbach-chen-window'
$owner = 'Marscarponetomako'

# 1) 建私有库（已存在则跳过）
try {
  $body = @{ name = $repo; private = $true; description = '移动窗陈氏筛平台租约：例外集攻关材料' } | ConvertTo-Json
  $r = Invoke-RestMethod -Method Post -Uri 'https://api.github.com/user/repos' -Headers $hdr -Body $body -ContentType 'application/json' -UseBasicParsing
  Write-Output ("CREATED  " + $r.full_name + "  private=" + $r.private)
} catch {
  if ($_.Exception.Message -match '422|already exists') {
    Write-Output 'REPO_ALREADY_EXISTS'
  } else {
    Write-Output ("CREATE_ERROR: " + $_.Exception.Message); exit 1
  }
}

$r2 = Invoke-RestMethod -Method Get -Uri "https://api.github.com/repos/$owner/$repo" -Headers $hdr -UseBasicParsing
Write-Output ("REPO  " + $r2.full_name + "  private=" + $r2.private + "  default_branch=" + $r2.default_branch)

# 2) git init / commit / push（用 http.extraheader 传令牌，不写入 .git/config）
$st = 'C:\Users\21790\.minimax\sessions\mvs_5f9eecc14c7d42e9b55bfc278a9fe8c5\workspace\goldbach-chen-window'
$b64 = [Convert]::ToBase64String([Text.Encoding]::ASCII.GetBytes("x-access-token:$tok"))
$auth = "AUTHORIZATION: basic $b64"
$env:GIT_TERMINAL_PROMPT = '0'
$env:GCM_INTERACTIVE = 'never'

Set-Location -LiteralPath $st
git init -q 2>&1 | Out-Null
git add -A 2>&1 | Out-Null
git -c user.name='Marscarponetomako' -c user.email='2179067523@qq.com' commit -q -m '例外集攻关材料：Codex §20-§22 + 我们的 M36-M51' 2>&1 | Out-Null
git branch -M main 2>&1 | Out-Null
git remote remove origin 2>&1 | Out-Null
git remote add origin "https://github.com/$owner/$repo.git" 2>&1 | Out-Null
git -c "http.https://github.com/.extraheader=$auth" push -q -u origin main 2>&1 | ForEach-Object { Write-Output ("PUSH: " + $_) }
Write-Output ("PUSH_EXIT=" + $LASTEXITCODE)

# 3) 确认远端有内容
$br = Invoke-RestMethod -Method Get -Uri "https://api.github.com/repos/$owner/$repo/branches/main" -Headers $hdr -UseBasicParsing
Write-Output ("BRANCH main sha=" + $br.commit.sha)
$tr = Invoke-RestMethod -Method Get -Uri "https://api.github.com/repos/$owner/$repo/git/trees/main?recursive=1" -Headers $hdr -UseBasicParsing
Write-Output ("TREE entries=" + $tr.tree.Count)
