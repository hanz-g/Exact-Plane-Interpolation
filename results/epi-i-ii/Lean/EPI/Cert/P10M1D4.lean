import EPI.HasseCertificate

/-! Input data for N = 10, m = 1, strict degree cutoff 4, rank 10 in F_17. The kernel checks every number below against the original labelled jets and the left-inverse identity. -/
namespace EPI.Cert.P10M1D4
open EPI.Packed EPI.Hasse BiranII EPIShared.ActualAtSitesMatrix
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def fmt : Layout := ⟨18,5,8191⟩
private def blocks : Blocks := [(0,4),(1,3),(2,2),(3,1)]
private def test := checkRow (2^fmt.width) 17 4 10 (fun _ => 1) ten blocks

private def r0 : List ℕ := [
  1,
  0x200004000100002000080002000040001000040001,
  0x300004000080018000300006000200004000080001,
  0x2c001800020006c00090000c0002800090000c0001,
  0x280024000240030000300003000340010000100001,
  0x2c0028000200060000f0000c000180008000140001,
  0x40006000040002000180001000300002000180001,
  0x18003800020004b0008c00050000c000f0001c0001,
  0x14001000008008f00160000b00008000d000200001,
  0x800750003400680012000080003c000d000240001]
private theorem hr0 : Matches test r0 :=
  matches_of_compare [(0,0,0),(1,0,0),(2,0,0),(3,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),(8,0,0),(9,0,0)] (by decide +kernel)

private def rows : List ℕ := r0
private theorem rowsOk : Matches test rows :=
  hr0

private def product := audit fmt 17 10 rows

private theorem product0 : Covered product 0 10 :=
  covered_of_batch [
  1,
  0x1cc0042a4a105,
  0x86180884b1a9,
  0x18f414814960a,
  0xc44186563d50,
  0x140481a769560,
  0x187529e36b1e5,
  0x1c752dc571606,
  0x8a53d645acc3,
  0x1480b04078022] (by decide +kernel) (by decide +kernel)

private theorem invertible : Covered product 0 10 :=
  product0

theorem verified : planeExact (fun _ : Fin 10 => 1)
    (atIntegers (ZMod 17) (marks 10 ten)) 4 := by
  apply exact_checked (p := 17) (N := 10) (d := 4) (n := 10)
    fmt (fun _ => 1) ten blocks rows
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rowsOk invertible
  rw [uniform_length]
  decide

end EPI.Cert.P10M1D4
