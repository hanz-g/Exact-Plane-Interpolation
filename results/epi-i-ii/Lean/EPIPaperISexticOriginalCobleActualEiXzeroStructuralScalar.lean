import EPIPaperISexticOriginalCobleDVRFirstPhysicalProductFrameOldScalar
import EPIPaperISexticOriginalCobleMarkedPlaneOverK
import EPIPaperISexticOriginalCobleGammaAOrderedContact
import EPIPaperICobleWholePlaneXZeroScalarChain
import EPIPaperISexticOriginalCobleDVRSecondEiWeightedNativeCoefficientFrame
/-! Every actual marked old E_i carries the SAME structural λ_d
from the true whole X0 plane frame. Both true ordered contacts read
this exact K scalar under the original marked field arrows. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleWholePlaneXZeroConstants
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev S := OriginalCobleGluedOldArm K
private abbrev p := originalCobleGluedOldProjection K
private abbrev P := Proj.basicOpen (planeGrade K) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K)
private abbrev E (i : Fin 10) := OriginalCobleGluedOldUnderlyingExceptionalFibre K (originalCobleFinTenOrder i)
private abbrev m (i : Fin 10) := originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder i)
private abbrev l (i : Fin 10) := pullback.fst (p K) (m K i)
private abbrev b (i : Fin 10) := pullback.snd (p K) (m K i)

def originalCobleActualEiStructuralScalar (i : Fin 10) (W : (E K i).Opens) (d : ℕ) : Γ(E K i,W) :=
  (b K i).appLE ⊤ W le_top ((Scheme.ΓSpecIso (CommRingCat.of K)).inv (originalCobleActualPlaneCutXzeroScalar K d))

theorem original_Coble_actual_Ei_scalar_on_old_preimage (i : Fin 10)
    (V : (S K).Opens) (hV : V≤p K ⁻¹ᵁ P K) (d : ℕ) :
    (l K i).app V (originalCobleActualOldXzeroFrameScalarOn K V hV d) =
      originalCobleActualEiStructuralScalar K i ((l K i) ⁻¹ᵁ V) d := by
  let c := Proj.toSpecCoeff (planeGrade K)
  have hOver : ((l K i)≫p K)≫c=b K i :=
    (Category.assoc _ _ _).trans
      (original_Coble_old_exceptional_field_projection_over_K K (originalCobleFinTenOrder i))
  exact (ConcreteCategory.congr_hom ((l K i).app_eq_appLE (U := V)) _).trans
    (actual_plane_Xzero_scalar_one_pullback K (p K) (l K i) (b K i) hOver
      V ((l K i) ⁻¹ᵁ V) hV le_rfl (originalCobleActualPlaneCutXzeroScalar K d))

theorem original_Coble_actual_Ei_structural_scalar_at_ordered_contact
    (i : Fin 10) (ε : Bool) (W : (E K i).Opens) (d : ℕ)
    (hW : (⊤ : (Spec (CommRingCat.of K)).Opens)≤
      (originalCobleGammaAOrderedContactToExceptional K (ε,originalCobleFinTenOrder i)) ⁻¹ᵁ W) :
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom
      ((originalCobleGammaAOrderedContactToExceptional K (ε,originalCobleFinTenOrder i)).appLE W ⊤ hW
        (originalCobleActualEiStructuralScalar K i W d)) =
      originalCobleActualPlaneCutXzeroScalar K d := by
  let x := originalCobleGammaAOrderedContactToExceptional K (ε,originalCobleFinTenOrder i)
  have hx : x≫b K i=𝟙 _ := pullback.lift_snd _ _ _
  exact actual_structural_K_scalar_field_read K (b K i) x hx W hW
    (originalCobleActualPlaneCutXzeroScalar K d)

end EPIPaperISexticProj.E0AlgebraicSpecialization
