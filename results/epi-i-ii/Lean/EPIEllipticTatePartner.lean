import EPIEllipticTateSupport

/-! Exact second term and extraction of the two-point constant coefficient. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

theorem term_partner (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (g : Fundamental n N l v d) (r : Index n l) :
    constantCoeff (term n h N l v d r.1 r.2.val L ξ (v-h,n-d)) =
      if v = l d then
        (constantCoeff L.val)⁻¹ * mode N l (constantCoeff ξ) r (n-d) (v-h) else 0 := by
  have y : r.1.val ≤ n := Nat.le_of_lt_succ r.1.isLt
  have a := b.height
  by_cases w : v = l d
  · rw [ite_eq_left w,mode]
    split
    · rename_i q
      have c : Contributes n h N l v d (v-h) (n-d) r.1 := ⟨q.2,Or.inr ⟨w,rfl,rfl⟩⟩
      have t : delay n h N l v d r.1 (v-h,n-d) = 0 := by
        simp [delay,c.eq b p g.bound]
      rw [term,ite_eq_left ⟨Orbit.next h v g.bound,q.1⟩,t,pow_zero,mul_one,atom_other a]
    rename_i q
    rw [mul_zero]
    by_cases z : r.1.val ≤ n-d
    · exact term_zero b p m g y (fun c => q ⟨z,c.1⟩)
    rw [term,ite_eq_right (fun t => z t.2),map_zero]
  rw [ite_eq_right w]
  apply term_zero b p m g y
  rintro ⟨_,c|c⟩
  · have := c.1
    omega
  exact w c.1

theorem first_terms (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (g : Fundamental n N l v d) (r : Index n l) :
    (∑ᶠ y, constantCoeff (term n h N l v d r.1 r.2.val L ξ y)) =
      mode N l (constantCoeff ξ) r d v +
        if v = l d then
          (constantCoeff L.val)⁻¹ * mode N l (constantCoeff ξ) r (n-d) (v-h) else 0 := by
  have a := b.height
  have e : (v,d) ≠ (v-h,n-d) := by simp; omega
  rw [finsum_eq_sum_of_support_subset _ (s:={(v,d),(v-h,n-d)}),
    sum_pair e,term_here b p m g,term_partner b p m g]
  apply Function.support_subset_iff.mpr
  rintro ⟨u,i⟩ t
  by_contra y
  apply t
  apply term_zero b p m g (by omega)
  rintro ⟨_,⟨rfl,rfl⟩|⟨_,rfl,rfl⟩⟩ <;> simp at y

end
end EPI.Elliptic
