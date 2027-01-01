import EPIEllipticBinaryTaylorIdentity

/-! Removing precisely the common Xᵗ factor makes the odd column primitive. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}


def oddPart (K : Type*) [Field K] (t : ℕ) (d : ℤ) : PowerSeries K :=
  if Even (d-1) then X ^ (t*(d.natAbs^2-1)) else 0

theorem odd_scale (t : ℕ) (d : ℤ) : atom K t 1 d = X^t * oddPart K t d := by
  unfold atom oddPart
  split
  · rename_i e
    have h : 0 < d.natAbs := by rw [Int.even_iff] at e;omega
    have a : 0 < d.natAbs^2 := by positivity
    rw [← pow_add,show t + t * (d.natAbs^2-1) = t*d.natAbs^2 by
      calc
        _ = t * (1+(d.natAbs^2-1)) := by rw [mul_add,mul_one]
        _ = _ := by rw [Nat.add_sub_of_le a]]
  rw [mul_zero]

theorem odd_even (t : ℕ) (d : ℤ) : oddPart K t (-d) = oddPart K t d := by
  simp only [oddPart,Int.natAbs_neg,
    show Even (-d-1) ↔ Even (d-1) from by simp only [Int.even_iff]; omega]

theorem odd_decay (q : 0 < t) : Decay (oddPart K t) := by
  intro r
  apply (atom_decay (K:=K) q 1 (r+t)).subset
  intro d e h
  rw [odd_scale,pow_add,mul_comm (X^t)] at h
  obtain ⟨y,r⟩ := h
  apply e
  refine ⟨y,mul_right_cancel₀ (pow_ne_zero t X_ne_zero) ?_⟩
  rw [r]
  ring

end
end EPI.Elliptic.Binary
