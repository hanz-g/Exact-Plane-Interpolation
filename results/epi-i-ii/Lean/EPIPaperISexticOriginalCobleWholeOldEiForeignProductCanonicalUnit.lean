import EPIPaperISexticOriginalCobleWholeOldEiForeignIdealPowersUnit
import EPIActualNativePulledIdealUnitAlongImage

/-! The product of the ORIGINAL labelled foreign ideal powers becomes
the actual structure module along the whole original E_i, via the
canonical pullback of its honest inclusion. This is the entire
foreign factor of the coefficient line in §13.3, with all labels
retained; it does not merely assert an unspecified line isomorphism. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback EPI.ActualNativePulledIdealUnitAlongImage
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev π := originalCobleGluedOldProjection K
private abbrev μ (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev p (i : Fin 10) := pullback.fst (π K) (μ K i)
private abbrev D (l : Fin 10) := originalCobleOldIndividualExceptionalIdeal K l

abbrev originalCobleOldForeignWeightedIdeal (i : Fin 10) (n : Fin 10 → ℕ) : (Y K).IdealSheafData :=
  ∏ l ∈ Finset.univ.erase i, (D K l)^(n l)

theorem original_coble_whole_old_Ei_foreign_weighted_product_canonical_module_unit
    (i : Fin 10) (n : Fin 10 → ℕ) :
    IsIso (nativePulledIncludedIdeal (p K i) (originalCobleOldForeignWeightedIdeal K i n)) := by
  apply actual_native_pulled_ideal_inclusion_isIso_of_unit_affine_at_image
  intro x
  obtain ⟨U,hU,hAll⟩ := original_coble_whole_old_Ei_foreign_powers_unit_on_same_selected_neighbourhood K i x
  refine ⟨U,hU,?_⟩
  have hProd (S : Finset (Fin 10)) (hNone : ∀ l ∈ S, l ≠ i) :
      (∏ l ∈ S, (D K l)^(n l)).ideal U = (⊤ : Ideal Γ(Y K,U.val)) := by
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using (show (1 : (Y K).IdealSheafData).ideal U = (⊤ : Ideal Γ(Y K,U.val)) from rfl)
    | @insert l S hl ih =>
      rw [Finset.prod_insert hl]
      change ((D K l)^(n l)).ideal U * (∏ j ∈ S, (D K j)^(n j)).ideal U = ⊤
      rw [hAll l (hNone l (Finset.mem_insert_self l S)) (n l),
        ih (fun j hj => hNone j (Finset.mem_insert_of_mem hj)), Ideal.top_mul]
  exact hProd (Finset.univ.erase i) (fun l hl => (Finset.mem_erase.mp hl).1)

end EPIPaperISexticProj.E0AlgebraicSpecialization
