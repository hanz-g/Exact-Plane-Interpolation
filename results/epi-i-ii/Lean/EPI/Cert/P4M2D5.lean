import EPI.HasseCertificate

/-! Input data for N = 4, m = 2, strict degree cutoff 5, rank 12 in F_17. The kernel checks every number below against the original labelled jets and the left-inverse identity. -/
namespace EPI.Cert.P4M2D5
open EPI.Packed EPI.Hasse BiranII EPIShared.ActualAtSitesMatrix
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def fmt : Layout := ⟨18,5,8191⟩
private def blocks : Blocks := [(0,4),(1,4),(2,2),(3,2)]
private def test := checkRow (2^fmt.width) 17 5 4 (fun _ => 2) four blocks

private def r0 : List ℕ := [
  1,
  0x1000000000000000000,
  0x40000,
  0x40001000040001,
  0x40001000040001000000000000000000,
  0xc0002000040000,
  0x1000000001000000000000000001000000000000000001,
  0x3000000002000000000000000001000000000000000000,
  0x40000000040000000000000000040000000000000000040000,
  0x40001000040001000040001000040001000040001000040001,
  0xc0003000080002000040001000040001000000000000000000,
  0x400000000400000000c00020000400000000c0002000040000]
private theorem hr0 : Matches test r0 :=
  matches_of_compare [(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,0,1),(1,1,0),(2,0,0),(2,0,1),(2,1,0),(3,0,0),(3,0,1),(3,1,0)] (by decide +kernel)

private def rows : List ℕ := r0
private theorem rowsOk : Matches test rows :=
  hr0

private def product := audit fmt 17 12 rows

private theorem product0 : Covered product 0 12 :=
  covered_of_batch [
  1,
  0x400,
  0x2001bc0e,
  0x2078402,
  0x20,
  0x201004010c210,
  0x8006f0382070803,
  0x81e100a001400f,
  0x80c00001ee,
  0x40600b80f70043,
  0xbc0000022,
  0x5e0808011020f] (by decide +kernel) (by decide +kernel)

private theorem invertible : Covered product 0 12 :=
  product0

theorem verified : planeExact (fun _ : Fin 4 => 2)
    (atIntegers (ZMod 17) (marks 4 four)) 5 := by
  apply exact_checked (p := 17) (N := 4) (d := 5) (n := 12)
    fmt (fun _ => 2) four blocks rows
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rowsOk invertible
  rw [uniform_length]
  decide

end EPI.Cert.P4M2D5
