import EPI.PolarRank

/-! Multiply the rate at a label of capacity b by t^(b-a), with a
the required count. Precisely its first a terms then have poles. This
keeps the full regular factors of every tensor, including shifted jets. -/
namespace EPI.Polar
open Matrix Module LinearMap
noncomputable section
set_option autoImplicit false

variable {J : Type*} [Fintype J] [DecidableEq J]

open Filter
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Finset
variable {a b : ℕ}

theorem lower_rate {t : K} (u : t ≠ 0) (l : a ≤ b) {j : ℕ} (h : j < a) :
    t^(b-a)*(t^(b-j))⁻¹ = (t^(a-j))⁻¹ := by
  rw [show b-j=b-a+(a-j) by omega,pow_add,mul_inv,← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ u),one_mul]

theorem upper_rate {t : K} (u : t ≠ 0) {j : ℕ} (r : j < b) (h : a ≤ j) :
    t^(b-a)*(t^(b-j))⁻¹ = t^(j-a) := by
  rw [show b-a=j-a+(b-j) by omega,pow_add,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ u),mul_one]

theorem rate_sum {t : K} (u : t ≠ 0) (l : a ≤ b) (v f : Fin b → K) :
    t^(b-a)*(∑ j, v j * ((t^(b-j.val))⁻¹ * f j)) =
      (∑ j : Fin a, v (j.castLE l)*((t^(a-j.val))⁻¹*f (j.castLE l))) +
      ∑ j : Fin b with ¬ j.val < a, v j * (t^(j.val-a)*f j) := by
  rw [Finset.mul_sum,← sum_filter_add_sum_filter_not _ (fun j : Fin b => j.val < a)]
  congr 1
  · symm
    refine sum_bij (fun j _ => j.castLE l) ?_ ?_ ?_ ?_
    · exact fun j _ => mem_filter.mpr ⟨mem_univ _,j.isLt⟩
    · exact fun _ _ _ _ e => Fin.ext (congrArg (fun z : Fin b => z.val) e)
    · exact fun j h => ⟨⟨j.val,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩
    intro j _
    rw [← lower_rate u l j.isLt]
    simp only [Fin.val_castLE]
    ring
  refine sum_congr rfl fun j h => ?_
  rw [← upper_rate u j.isLt (Nat.le_of_not_gt (mem_filter.mp h).2)]
  ring

theorem one_label {v f : Fin b → K → K} {y : K → K}
    (l : a ≤ b) (hv : ∀ i, Regular (v i)) (hf : ∀ i, Regular (f i))
    (e : ∃ h, Regular h ∧ ∀ᶠ t in cofinite, y t =
      (∑ j, v j t * ((t^(b-j.val))⁻¹ * f j t)) + h t) :
    ∃ g, Regular g ∧ ∀ᶠ t in cofinite, t^(b-a)*y t =
      (∑ j : Fin a, v (j.castLE l) t*((t^(a-j.val))⁻¹*f (j.castLE l) t)) + g t := by
  obtain ⟨h,r,q⟩ := e
  have g := regular_sum (univ.filter (fun j : Fin b => ¬j.val<a))
    (fun t j => v j t * (t^(j.val-a)*f j t))
    (fun i => (hv i).mul (((param K).pow _).mul (hf i)))
  refine ⟨_,g.add (((param K).pow (b-a)).mul r),?_⟩
  have nz : ∀ᶠ t : K in cofinite, t ≠ 0 := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [q,nz] with t ht nt
  rw [ht,mul_add,rate_sum nt l (fun j => v j t) (fun j => f j t),add_assoc]

end
end EPI.Polar
