import EPIPaperISexticOriginalCobleActualEiIntrinsicGlobalPhysicalSymbolScalar
import EPIPaperISexticOriginalCobleActualEiWeightedScalarAtBothContacts

/-! The chosen actual global symbol scalar is read through the original two
    ordered A-contacts on the same old E_i, on any actual opens containing
    those field-valued points. No local polynomial ratio or frame comparison
    is required for this equality of global-function field values. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite
open EPI.ActualAffineRefinementCoefficientNaturality EPI.ActualFieldPointRestrictScalar
open Stage18PairNative
open scoped AlgebraicGeometry
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev EI (i : Fin 10) :=
  OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev contact (i : Fin 10) (b : Bool) :=
  originalCobleGammaAOrderedContactToExceptional K (b,originalCobleFinTenOrder i)

theorem actual_original_Ei_intrinsic_global_physical_symbol_scalar_both_contacts
    (i : Fin 10) (d t : ℕ) (m : AS K t ⟶ BS K d)
    (G : OriginalCobleEiPhysicalPairGlobalData K i d t m)
    (F : OriginalCobleEiPhysicalCubicCalibrationData K (v K) i)
    (k : Fin (t/2+1))
    (U : Bool → (EI K i).Opens)
    (hU : ∀ b, (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ (contact K i b)⁻¹ᵁ U b)
    (b : Bool) :
    actualFieldPointOpenCoeff (contact K i b) (U b) (hU b)
      ((EI K i).presheaf.map (U b).leTop.op
        (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m G F k).val) =
      (originalOldFibreSpecCoefficient (contact K i false)).hom
        (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m G F k).val := by
  let c : Γ(EI K i,⊤) :=
    (actual_original_Ei_intrinsic_global_physical_symbol_scalar K i d t m G F k).val
  calc
    _ = (originalOldFibreSpecCoefficient (contact K i b)).hom c :=
      actual_field_point_global_scalar_restriction (contact K i b) (U b) (hU b) c
    _ = _ := by
      cases b
      · rfl
      · exact (original_coble_actual_Ei_global_scalar_equal_at_ordered_A_contacts K i c).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization.Stage18IntrinsicOldScalar
