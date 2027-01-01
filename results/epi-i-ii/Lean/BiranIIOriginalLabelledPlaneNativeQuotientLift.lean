import BiranIIOriginalLabelledPositiveTwisting
import BiranIINativeIsoUniversalQuotientLift
import BiranIIOriginalPlaneNativeGlobalQuotientLift

/-! Genuine quotient-section lifting on the actual labelled plane and
its actual selected isomorphic E_i, for the exact native positive line.
The Fin3 Laurent proof is transported by the actual graded rename,
then by the chosen selected-ground isomorphism. -/
namespace BiranII.OriginalLabelledPlaneNativeQuotientLift
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules BiranII.OriginalLabelledProjectiveSpace
open BiranII.OriginalLabelledPositiveTwisting BiranII.NativeIsoUniversalQuotientLift
open BiranII.OriginalPlaneNativeGlobalQuotientLift
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u

theorem actual_original_labelled_plane_positive_quotient_lift
    (k : Type u) [Field k] (n : ℕ) :
    NativeUniversalQuotientLift
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ)) := by
  let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) k) (n : ℤ)
  let M := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ)
  have hT : NativeUniversalQuotientLift T := by
    intro N Q f g hfg hC
    exact actual_original_plane_native_global_quotient_lift k (n : ℤ) N Q f g hfg hC
  obtain ⟨eM⟩ := actual_original_labelled_positive_twisting_rename k n
  intro N Q f g hfg hC
  exact actual_native_universal_quotient_lift_of_iso_pullback (originalPlaneOrdinaryProjectiveIso k)
    M T eM.symm hT f g hfg hC

theorem actual_original_selected_plane_positive_quotient_lift
    (k : Type u) [Field k] (n : ℕ) {E : Scheme.{u}}
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w] :
    NativeUniversalQuotientLift
      ((pullback w).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (n : ℤ))) := by
  intro N Q f g hfg hC
  exact actual_native_universal_quotient_lift_of_iso_pullback (asIso w) _ _
    (Iso.refl _) (actual_original_labelled_plane_positive_quotient_lift k n) f g hfg hC

end
end BiranII.OriginalLabelledPlaneNativeQuotientLift
