import EPI.CobleRayBound

/-! Signed plane dimensions in every degree, including degree minus one or smaller. Restriction along a prime is a difference of these dimensions. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

def h0 (v : Ten → K × K) (a : Div) : ℕ :=
  if 0 ≤ a.1 then finrank K (sections v a) else 0

theorem h0_eq (h : 0 ≤ a.1) : h0 v a = finrank K (sections v a) := ite_eq_left h

theorem h0_negative (h : a.1 < 0) : h0 v a = 0 := ite_eq_right (not_le.mpr h)

theorem h0_positive : 0 < h0 v a ↔ Effective v a := by
  by_cases h : 0 ≤ a.1
  · rw [h0_eq h,sections,system_dimension,effective_iff,and_iff_right h]
  rw [h0_negative (lt_of_not_ge h),effective_iff]
  simp [h]

theorem effective_lower (d : 0 ≤ a.1) (h : Kdot a ≤ norm a) : Effective v a := by
  have t := signed_lower v d
  rw [← h0_positive,h0_eq d]
  omega

theorem Dominates.all_h0 {L : Type*} [Field L] {y : Ten → L × L}
    (u : Dominates v y) (a : Div) : h0 y a ≤ h0 v a := by
  by_cases h : 0 ≤ a.1
  · rw [h0_eq h,h0_eq h,sections,sections,system_dimension,system_dimension]
    exact u _ _
  rw [h0_negative (lt_of_not_ge h),h0_negative (lt_of_not_ge h)]

theorem Actual.full_exact (u : Actual v a f) (d : 0 ≤ b.1) :
    finrank K (W v f b) + h0 v (b-a) = h0 v b := by
  rw [h0_eq d]
  rcases le_or_gt a.1 b.1 with l|l
  · rw [h0_eq (sub_nonneg.mpr l)]
    exact u.exact l
  rw [h0_negative (sub_neg.mpr l),add_zero]
  have h : Function.Injective (restrictTo v f b) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x e
    by_contra y
    have n : x.val ≠ 0 := fun h => y (Subtype.ext h)
    obtain ⟨g,j⟩ := res_zero.mp (show res f x.val = 0 from e)
    have s := u.forward (j ▸ n) d (j ▸ x.property)
    have := s.1
    rw [Prod.fst_sub] at this
    omega
  exact LinearMap.finrank_range_of_inj h

theorem Actual.restrict_le [IsAlgClosed K] (u : Actual v a f)
    (inj : Function.Injective v) (p : Prime f) (b : Div) :
    h0 v b ≤ h0 v (b-a) + (pair b a + 1).toNat := by
  rcases le_or_gt 0 b.1 with d|d
  · have e := u.full_exact d
    by_cases t : 0 < finrank K (W v f b)
    · have := u.restriction_bound inj p d t
      omega
    omega
  rw [h0_negative d]
  exact Nat.zero_le _

end
end EPI.Incidence.Coble
