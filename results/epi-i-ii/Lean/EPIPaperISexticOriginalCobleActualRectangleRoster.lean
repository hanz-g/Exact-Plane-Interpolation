import EPIPaperISexticOriginalCobleRectangleShiftedPairEntries
import EPI.FiveBlocks

/-! Compare every entry of the actual Euler rectangle with the integral
    roster already used for the finite tests. In particular both pair terms
    use the same order, derivative, sign, twist and homogeneous frame. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj EPI.ProductTwistCoefficientBox
open EPI.Sextic.Sample EPI.Roster EPI.Roster.Rect EPI.Roster.Transform
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalRosterOrder : Contact ≃ ActualE0BranchIndex where
  toFun e := (e.2.2,e.2.1,e.1)
  invFun i := (i.2.2,i.2.1,i.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem original_roster_product :
    EPI.Roster.product (coords K) = originalCobleEulerAllBranchPolynomial K := by
  exact Fintype.prod_equiv originalRosterOrder _ _ (fun _ => rfl)

theorem original_roster_scale (e : Contact) :
    scale (coords K) e = originalCobleOppositeLeadingGraphC K (originalRosterOrder e) := by
  rw [scale,den,slope,original_roster_product]
  rfl

theorem original_roster_pair_factor {h p : ℕ} (a : Grid h p) (u₀ : ℤ)
    (w k : ℕ) (e : Contact) :
    factor (coords K) (prefactor (coords K) (phi (coords K)) u₀ w) (scale (coords K))
      e (a.1.val + 2*a.2.val) k =
    originalCobleRectangleShiftedPairTerm K (originalRosterOrder e) a w k u₀ := by
  have he : originalCobleRectangleShiftedWeight a w =
      ((a.1.val + 2*a.2.val : ℕ) : ℤ) - ((2*w : ℕ) : ℤ) := by
    unfold originalCobleRectangleShiftedWeight
    push_cast
    ring
  unfold factor prefactor phi originalCobleRectangleShiftedPairTerm
  rw [den, original_roster_product, original_roster_scale, he]
  change _ = (coords K e)^(_ - _ : ℤ) * _ /
    ((originalCobleEulerAllBranchPolynomial K).eval (-coords K e))^u₀
  rw [zpow_sub₀ ((coords_regular K).nonzero e), zpow_natCast, zpow_natCast,
    pow_mul (coords K e) 2, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

theorem original_roster_match_entry (h p t w : ℕ) (u₀ : ℤ) (g : Fin 5)
    (i : Fin 2) (k : Fin (min h (t/2)+1)) (a : Grid h p) :
    originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inr ((i,g),k)) a =
      row (coords K) (prefactor (coords K) (phi (coords K)) u₀ w) (scale (coords K))
        h g a.1.val a.2.val (.matchAt i k.val) := by
  rw [original_Coble_rectangle_matrix_shifted_pair_entry, row,
    original_roster_pair_factor K a, original_roster_pair_factor K a]
  rfl

theorem original_roster_opposite_entry (h p t w : ℕ) (u₀ : ℤ) (g : Fin 5)
    (i : Fin 2) (b : Bool) (r : Fin (p+1)) (l : Fin (u₀.toNat-2*r.val)) (a : Grid h p) :
    originalCobleRectangleConstraintMatrix K h p t w u₀ (Sum.inl ((b,(i,g)),⟨r,l⟩)) a =
      row (coords K) (prefactor (coords K) (phi (coords K)) u₀ w) (scale (coords K))
        h g a.1.val a.2.val (.opposite i b r.val l.val) := by
  rw [original_Coble_rectangle_matrix_weight_entry]
  rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
