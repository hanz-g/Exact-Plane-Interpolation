import EPIPaperISexticOriginalCobleCubicSquareActualAffineFrames
import EPIPaperISexticOriginalCobleOldGammaExceptionalSchematicUnion
import EPIActualGoodAffineOpenLocus
import EPIActualNativeCofinalAmbientImageGluing
import BiranIIIdealModuleOpenRestriction

/-! Assemble the single F/C² framing of the original Γ∪E_i from its
pointwise actual affine coverage. The canonical arrow relation is
kept on a real neighbourhood before pulling the frame to the actual
closed schematic union. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory TopologicalSpace
open Scheme.Modules EPI.ActualGoodAffineOpenLocus EPI.ActualNativeCommonImageOpenRestriction
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev Y := OriginalCobleGluedOldArm K
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev D (i : Fin 10) := originalCobleOldGammaTwiceExceptionalIdeal K i
private abbrev Z (i : Fin 10) := originalCobleOldGammaExceptionalUnion K i
private abbrev j (i : Fin 10) := originalCobleOldGammaExceptionalUnionInclusion K i

abbrev originalCobleOldCubicFrameNeighbourhood
    (i : Fin 10) (p : planeGrade K 3) : (Y K).Opens :=
  goodAffineOpenLocus (originalCobleOldCubicSquareGoodAffine K i p)

theorem original_coble_old_cubic_common_frame_on_actual_neighbourhood
    (i : Fin 10) (p : planeGrade K 3) :
    let U := originalCobleOldCubicFrameNeighbourhood K i p
    let F := originalCobleOldSexticPulledArrow K
    let G := (D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K p
    ∃ e : (O (Y K)).restrict U.ι ≅ ((D K i).sheaf).restrict U.ι,
      e.hom ≫ (restrictFunctor U.ι).map G = (restrictFunctor U.ι).map F := by
  let P := originalCobleOldCubicSquareGoodAffine K i p
  let U := originalCobleOldCubicFrameNeighbourhood K i p
  let F := originalCobleOldSexticPulledArrow K
  let G := (D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K p
  apply native_iso_on_open_of_cofinal_ambient_common_images U F G
  intro W hW x
  have hStable {A B : (Y K).affineOpens} (hBA : B.val ≤ A.val) : P A → P B :=
    original_coble_old_cubic_square_good_affine_restrict K i p hBA
  obtain ⟨V,hV,hx,hP⟩ := goodAffineOpenLocus_cofinal P hStable W hW x
  exact ⟨V.val,hV,hx,original_coble_old_native_square_fraction_images_on_good_affine K i p V hP⟩

def originalCobleOldCubicFrameOnUnionFromAmbient
    (i : Fin 10) (U : (Y K).Opens) (a : Z K i ⟶ U.toScheme) (ha : a ≫ U.ι = j K i)
    (e : (O (Y K)).restrict U.ι ≅ ((D K i).sheaf).restrict U.ι) :
    O (Z K i) ≅ (pullback (j K i)).obj ((D K i).sheaf) :=
  let Q := (D K i).sheaf
  let eU : O U.toScheme ≅ (pullback U.ι).obj Q :=
    (restrictUnitIso U.ι).symm ≪≫ e ≪≫ (restrictFunctorIsoPullback U.ι).app Q
  (EPI.ActualPullbackOpenFrame.pullbackUnitIso a).symm ≪≫ (pullback a).mapIso eU ≪≫ ((pullbackComp a U.ι).app Q) ≪≫
    ((pullbackCongr ha).app Q)

theorem original_coble_old_cubic_common_frame_descends_to_original_Gamma_union_Ei
    (i : Fin 10) (p : planeGrade K 3)
    (hCover : ∀ x : Z K i, ∃ V : (Y K).affineOpens, (j K i) x ∈ V.val ∧
      originalCobleOldCubicSquareGoodAffine K i p V) :
    let U := originalCobleOldCubicFrameNeighbourhood K i p
    let F := originalCobleOldSexticPulledArrow K
    let G := (D K i).sheafι ≫ originalCobleOldCubicSquarePulledArrow K p
    ∃ (a : Z K i ⟶ U.toScheme) (ha : a ≫ U.ι = j K i)
      (e : (O (Y K)).restrict U.ι ≅ ((D K i).sheaf).restrict U.ι)
      (eZ : O (Z K i) ≅ (pullback (j K i)).obj ((D K i).sheaf)),
      e.hom ≫ (restrictFunctor U.ι).map G = (restrictFunctor U.ι).map F ∧
      eZ = originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e := by
  let U := originalCobleOldCubicFrameNeighbourhood K i p
  have hR : Set.range (j K i) ⊆ Set.range U.ι :=
    goodAffineOpenLocus_contains_morphism_range (j K i) (originalCobleOldCubicSquareGoodAffine K i p) hCover
  let a := IsOpenImmersion.lift U.ι (j K i) hR
  have ha : a ≫ U.ι = j K i := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨e,he⟩ := original_coble_old_cubic_common_frame_on_actual_neighbourhood K i p
  exact ⟨a,ha,e,originalCobleOldCubicFrameOnUnionFromAmbient K i U a ha e,he,rfl⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
