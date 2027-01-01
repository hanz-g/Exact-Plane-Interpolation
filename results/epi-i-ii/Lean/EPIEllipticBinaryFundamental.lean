import EPIEllipticBinaryMarkedDirection

/-! A single step returns to the same member of the finite period strip, even at height one. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}



def slot (q : 0 < h) (i : Fin (n+1)) (v : ℤ) : Fin (n+1) × Fin h.toNat :=
  (if Even (v/h) then i else i.rev, ⟨(v%h).toNat, by
    have := Int.emod_lt_of_pos v q
    omega⟩)

variable (q : 0 < h)

theorem slot_next (i : Fin (n+1)) (v : ℤ) : slot q i.rev (v+h) = slot q i v := by
  have a := Int.add_mul_ediv_right v 1 q.ne'
  have b := Int.add_mul_emod_self_right v 1 h
  rw [one_mul] at a b
  apply Prod.ext
  · simp only [slot,a,Int.even_add_one,Fin.rev_rev]
    split_ifs <;> tauto
  apply Fin.ext
  exact congrArg Int.toNat b

theorem slot_in (i : Fin (n+1)) (v : Fin h.toNat) : slot q i v.val = (i,v) := by
  have a : (v.val:ℤ) < h := by omega
  apply Prod.ext
  · simp [slot,Int.ediv_eq_zero_of_lt (by omega) a]
  apply Fin.ext
  simp [slot,Int.emod_eq_of_lt (by omega) a]

theorem parity_step (e : 2*N = n+h) (i : Fin (n+1)) (v : ℤ) :
    Even (v+h+N-i.rev.val) ↔ Even (v+N-i.val) := by
  rw [Fin.val_rev,Int.even_iff,Int.even_iff]
  omega

end
end EPI.Elliptic.Binary
