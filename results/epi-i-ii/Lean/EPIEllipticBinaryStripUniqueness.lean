import EPIEllipticBinaryStripEntries

/-! Equality of two solutions is periodic as a predicate on complete rows. -/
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

variable {B : Fin (n+1) → ℤ → LaurentSeries K}

theorem Base.periodic (a : Base h N R A) (b : Base h N R B) :
    Function.Periodic (fun v => ∀ i, A i v = B i v) h := by
  intro v
  apply propext
  constructor
  · intro z i
    have u := z i.rev
    rw [a.next,b.next] at u
    exact mul_left_cancel₀ (mul_ne_zero R.ne_zero (zpow_ne_zero _ (parameter K).ne_zero)) u
  intro z i
  simpa only [Fin.rev_rev] using
    (a.next i.rev v).trans ((congrArg (_ * ·) (z i.rev)).trans (b.next i.rev v).symm)

theorem Base.strip_ext (q : 0 < h) (a : Base h N R A) (b : Base h N R B)
    (z : ∀ p : Entry n h N, A p.val.1 p.val.2.val = B p.val.1 p.val.2.val) : A = B := by
  have e (v : ℤ) : ∀ i, A i v = B i v := by
    have u := (a.periodic b).int_mul (v/h) (v%h)
    rw [Int.cast_id,Int.emod_add_ediv_mul] at u
    apply Eq.mpr u
    intro i
    by_cases c : Even (v%h+N-i.val)
    · let r : Fin h.toNat := ⟨(v%h).toNat,by have := Int.emod_lt_of_pos v q;omega⟩
      have l : (r.val:ℤ) = v%h := Int.toNat_of_nonneg (Int.emod_nonneg _ q.ne')
      rw [← l] at c ⊢
      exact z ⟨(i,r),c⟩
    rw [a.support i _ c,b.support i _ c]
  exact funext fun i => funext fun d => e d i

end
end EPI.Elliptic.Binary
