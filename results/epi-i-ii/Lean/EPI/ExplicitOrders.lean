import EPI.ExplicitParity

/-! Height and cost estimates before making any modifications to the base lists. -/

namespace EPI.Quartet.Asymptotic
open EPI.Quartet.Cluster EPI.Endpoint EPI.Matching BiranII
open Module LinearMap
noncomputable section
set_option autoImplicit false
open EPI.Quartet.Criteria EPI.Collision Filter Topology
namespace Explicit

variable {K I J : Type*} [Field K] [Fintype J] [Fintype I]
  (n : J → ℕ) (q : I → Cluster K) {r : ℝ}

abbrev directionAt (r : ℝ) := transform (ray r (totalWeight n q))

omit [Fintype J] [Fintype I] in
theorem row (p : 0 < r) (i : I) (k : Fin 4) :
    directionAt n q r (.inr (i,k)) = realBlock (q i).v k / r :=
  scaled (fun j => (q i).v.w j) _ p k

omit [Fintype J] [Fintype I] in
theorem row_sum (p : 0 < r) (i : I) :
    spread (directionAt n q r) i =
      ((near (q i).orders:ℝ) + 3 * bit (q i).v / 2) / r := by
  rw [spread,row n q p,row n q p,row n q p,← add_div,← add_div,spread_eq]
  rfl

omit [Fintype J] [Fintype I] in
theorem height_eq (p : 0 < r) (i : I) :
    excess (directionAt n q r) i = (((q i).v.core.h:ℝ) - 2 * bit (q i).v) / r := by
  rw [excess,spread,row n q p,row n q p,row n q p,row n q p,← add_div,← add_div,
    ← sub_div,excess_eq]

omit [Fintype J] [Fintype I] in
theorem height_ok (p : 0 < r) (s : ∀ i, 2 / r < excess (directionAt n q r) i) :
    (∀ i, (q i).v.core.even = true → 2 ≤ (q i).v.core.h) ∧ Heights q := by
  have t (i : I) : (2:ℝ) + 2*bit (q i).v < (q i).v.core.h := by
    have y := s i
    rwa [height_eq n q p,div_lt_div_iff_of_pos_right p,lt_sub_iff_add_lt] at y
  constructor
  · intro i e
    have b := t i
    simp only [bit,e,ite_true,Nat.cast_zero,mul_zero,add_zero] at b
    exact_mod_cast b.le
  · intro i e
    have b := t i
    norm_num [bit,e] at b
    omega

theorem lower_cost (p : 0 < r) :
    cost (ray r (vector n (plain q))) ≤ cost (directionAt n q r) := by
  unfold cost
  refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)) le_rfl
  intro i _
  rw [row_sum n q p]
  have a : spread (ray r (vector n (plain q))) i = (near (q i).orders:ℝ)/r := by
    simp [spread,vector,ray,plain,tuple,near,add_div]
  rw [a]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) p.le

end Explicit

end
end EPI.Quartet.Asymptotic
