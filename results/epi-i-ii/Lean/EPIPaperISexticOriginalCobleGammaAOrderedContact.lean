import EPISharedSpecMap
import EPIPaperISexticOriginalCobleOriginalGammaAExceptionalIdeal
import EPIPaperISexticOriginalCobleStrictTransformExceptionalFibreIntersection

/-! The named normalized ordered K point of the true Γ_A lies in the
true old exceptional fibre with precisely its original label. The proof
uses the literal old plane arrow, not merely the conductor support. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero.NativeScheme (parameterization)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
def originalCobleGammaAOrderedContact (i : ActualE0BranchIndex) :
    Spec (CommRingCat.of K) ⟶ OriginalCobleActualStrictTransform K :=
  M (originalOrderedABranchRead K i).toRingHom≫originalCobleGammaConormalAChart K

private theorem ordered_contact_read_on_image (i : ActualE0BranchIndex) :
    (originalOrderedABranchRead K i).toRingHom.comp (actualImageFactorRing K) =
      originalY0MarkedAffineRead K i.2 := by
  apply RingHom.ext
  intro x
  rcases i with ⟨b,i⟩
  cases b
  · rfl
  · exact (originalANormalization_pairRead K i x).symm

theorem originalCobleGammaAOrderedContact_over_original_plane (i : ActualE0BranchIndex) :
    originalCobleGammaAOrderedContact K i≫originalCobleActualStrictTransformInclusion K≫
      originalCobleGluedOldProjection K =
      originalCobleGluedOldMarkedPlaneFieldPoint K i.2 := by
  let β := (originalOrderedABranchRead K i).toRingHom
  let r := actualImageFactorRing K
  let q := originalCobleAffinePlaneQuotient K
  let a := originalCobleGammaConormalAChart K
  let g := originalCobleActualStrictTransformInclusion K
  let π := originalCobleGluedOldProjection K
  let p := parameterization K
  let b := originalY0SpecInclusion K
  let f := literalSexticOriginalQuotientToPlane K
  let ρ := originalY0MarkedAffineRead K i.2
  change (M β≫a)≫g≫π=(M ρ≫b)≫f
  calc
    _ = M β≫(a≫g)≫π := by simp only [Category.assoc]
    _ = M β≫M (r.comp q)≫p :=
      congrArg (M β≫·) (originalCobleGammaConormalAChart_over_original_plane K)
    _ = M β≫(M r≫M q)≫p :=
      congrArg (fun z => M β≫z≫p) (EPI.Shared.specMap_comp q r).symm
    _ = (M β≫M r)≫M q≫p := by simp only [Category.assoc]
    _ = M (β.comp r)≫M q≫p := congrArg (·≫M q≫p) (EPI.Shared.specMap_comp r β)
    _ = M ρ≫M q≫p := congrArg (fun x => M x≫M q≫p) (ordered_contact_read_on_image K i)
    _ = M ρ≫b≫f := congrArg (M ρ≫·) (originalCobleAChart_over_originalPlane K).symm
    _ = _ := (Category.assoc _ _ _).symm

def originalCobleGammaAOrderedContactToExceptional (i : ActualE0BranchIndex) :
    Spec (CommRingCat.of K) ⟶ OriginalCobleGluedOldUnderlyingExceptionalFibre K i.2 :=
  pullback.lift (originalCobleGammaAOrderedContact K i≫originalCobleActualStrictTransformInclusion K)
    (𝟙 _) ((Category.assoc _ _ _).trans
      ((originalCobleGammaAOrderedContact_over_original_plane K i).trans (Category.id_comp _).symm))

theorem originalCobleGammaAOrderedContactToExceptional_over_old (i : ActualE0BranchIndex) :
    originalCobleGammaAOrderedContactToExceptional K i≫
      pullback.fst (originalCobleGluedOldProjection K) (originalCobleGluedOldMarkedPlaneFieldPoint K i.2) =
        originalCobleGammaAOrderedContact K i≫originalCobleActualStrictTransformInclusion K :=
  pullback.lift_fst _ _ _

end EPIPaperISexticProj.E0AlgebraicSpecialization
