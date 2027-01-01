import EPIPaperISexticOriginalCobleDVRSecondNativeOneTwistLinearQuotient
import EPIPaperISexticOriginalCobleDVRSecondActualEulerProduct
import EPIPaperISexticOriginalCobleWNativeHomGeometry
import EPIActualNativeGlobalHomSectionsLinear

/-! Evaluate a specified actual same-family Hom line isomorphism
at top under the original W scalar action already used by the
extending-Hom restriction quotient. No numerical rank assumption. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeExplicitScalarTop
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev z := originalCobleDVRSecondActualEulerProjection K
private abbrev kW := originalActualGlobalFieldScalar K (originalCobleSecondWToK K (v K))

def originalCobleWActualNamedHomTopLinearEquivOfIso (d t : ℕ) (e : nativeLinearHomModuleSheaf (A K (v K) t) (B K (v K) d) ≅ D K (v K) (z K) d t) :
    letI : Module K (A K (v K) t ⟶ B K (v K) d) := originalCobleExtensionWHomModule K (v K) d t
    letI : Module K Γ(D K (v K) (z K) d t,⊤) := actualNativeTopModule (kW K) (D K (v K) (z K) d t)
    (A K (v K) t ⟶ B K (v K) d) ≃ₗ[K] Γ(D K (v K) (z K) d t,⊤) := by
  let _ : Module K (A K (v K) t ⟶ B K (v K) d) := originalCobleExtensionWHomModule K (v K) d t
  let _ : Module K Γ(D K (v K) (z K) d t,⊤) := actualNativeTopModule (kW K) (D K (v K) (z K) d t)
  exact (actualNativeGlobalHomSectionsLinearEquiv (kW K) (A K (v K) t) (B K (v K) d)).trans
    (actualNativeTopIsoLinearEquiv (kW K) e)

theorem original_Coble_W_actual_named_Hom_top_linear_equiv_of_iso_apply (d t : ℕ) (e : nativeLinearHomModuleSheaf (A K (v K) t) (B K (v K) d) ≅ D K (v K) (z K) d t)
    (f : A K (v K) t ⟶ B K (v K) d) :
    originalCobleWActualNamedHomTopLinearEquivOfIso K d t e f =
      e.hom.app ⊤
        (nativeGlobalLinearHomSectionsEquiv (A K (v K) t) (B K (v K) d) f) := rfl

end EPIPaperISexticProj.E0AlgebraicSpecialization
