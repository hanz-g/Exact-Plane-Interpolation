import EPI.TorsionParity

/-! A criterion stated only in terms of dimensions. A jump from one multiple to the next occurs precisely at a positive even multiple when the double class is a pencil. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {x : Fin 2 → K} {y : Fin 2 → L}

variable {k d n : ℕ}

theorem jumps (r : Actual w a g) (n : ℕ) :
    h0 w (n • a) < h0 w ((n+1) • a) ↔ tower w g a (n+1) 0 ≠ ⊥ := by
  have h := tower_base r n
  rw [Ne,← Submodule.finrank_eq_zero]
  omega

variable (t : Frame p v w a f g x y)
include t

theorem Frame.double :
    tower w g a 2 0 ≠ ⊥ ↔ h0 w (a+a) = 2 := by
  have h := (jumps t.right 1).symm
  rw [one_smul,t.first',show 1+1=(2:ℕ) from rfl,two_smul] at h
  have q := (t.marks.dim.all_h0 _).trans_eq t.second
  rw [h]
  omega

theorem Frame.powers (h : h0 w (a+a) = 2) (n : ℕ) :
    tower w g a (n*2+2) 0 ≠ ⊥ := by
  let := in_domain t.prime'
  obtain ⟨z,m,q⟩ := (Submodule.ne_bot_iff _).mp (t.double.mpr h)
  have b := tower_power t.null.degree.le m (n+1)
  rw [mul_zero,add_mul,one_mul] at b
  exact (Submodule.ne_bot_iff _).mpr ⟨_,b,pow_ne_zero _ q⟩

theorem Frame.criterion [CharZero K] (n : ℕ) :
    h0 w (n • a) < h0 w ((n+1) • a) ↔ Even (n+1) ∧ h0 w (a+a) = 2 := by
  rw [jumps t.right]
  by_cases j : Even (n+1)
  · obtain ⟨r,e⟩ := j
    obtain _|r := r
    · omega
    have l : n+1 = r*2+2 := by omega
    rw [and_iff_right (show Even (n+1) from ⟨r+1,e⟩),l]
    exact ⟨fun h => t.double.mp (t.even r h),fun h => t.powers h r⟩
  have l : n+1 = (n/2)*2+1 := by rw [Nat.even_iff] at j;omega
  exact ⟨fun h => (h (l.symm ▸ t.odd (n/2))).elim,fun h => (j h.1).elim⟩

end
end EPI.Incidence.Coble.Torsion
