import EPIPaperISexticOriginalCobleReesAffinePuncture
import Mathlib.AlgebraicGeometry.Gluing

/-! The Coble scheme's two actual arms, as an ordinary open cover. The mixed intersection is the
existing old Rees overlap. No category structure on the cover's index is needed. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.ActualPlaneChartZero.NativeScheme (originalPlane parameterization)
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0
open TwoOpenBase TwoOpenRees TwoOpenRelativeCover TwoOpenRelativeGlue
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev oldRightOpen :=
  centerComplement (originalCobleOldCenterIdeal K)

abbrev originalCobleDVROldRightInclusion :
    (Scheme.Opens.toScheme (X := originalPlane K) (oldRightOpen K)) ⟶
      OriginalCobleGluedOldArm K :=
  originalTwoOpenRight (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K) rfl

private abbrev oldRightToPlane :=
  Scheme.Opens.ι (X := originalPlane K) (oldRightOpen K)

private abbrev oldOverlapLeft :=
  sourceOverlapLeft (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K)

private abbrev oldOverlapRight :=
  sourceOverlapRight (originalCobleOldRosterA K) (originalCobleOldRosterB K)
    (originalCobleOldCenterIdeal K)

private theorem oldRight_open :
    IsOpenImmersion (originalCobleDVROldRightInclusion K) :=
  MorphismProperty.of_isPullback
    (originalTwoOpen_right_cartesian (originalCobleOldRosterA K)
      (originalCobleOldRosterB K) (originalCobleOldCenterIdeal K) rfl)
    (inferInstance : IsOpenImmersion (oldRightToPlane K))

/-- The same physical old mixed intersection, not merely an abstract
intersection with the same image. -/
theorem originalCobleDVROldArmIntersection :
    IsPullback (oldOverlapRight K) (oldOverlapLeft K)
      (originalCobleDVROldRightInclusion K) (originalCobleOldLeftEmbedding K) := by
  let a := originalCobleOldRosterA K
  let b := originalCobleOldRosterB K
  let I := originalCobleOldCenterIdeal K
  have hLeft := originalTwoOpen_left_cartesian a b I rfl
  have hRight := originalTwoOpen_right_cartesian a b I rfl
  have hLegs := originalTwoOpen_overlap_legs_in_glued a b I rfl
  have hBase : IsPullback (oldOverlapRight K) (oldOverlapLeft K)
      (oldRightToPlane K) (actualX₀Projection a b ≫ parameterization K) :=
    (sourceOverlapLeft_isPullback a b I).paste_horiz (baseOverlap_isPullback I)
  have hOut : IsPullback ((oldOverlapRight K) ≫ 𝟙 _) (oldOverlapLeft K)
      (oldRightToPlane K) (originalCobleOldLeftEmbedding K ≫ originalCobleGluedOldProjection K) :=
    (congrArg₂ (fun u g => IsPullback u (oldOverlapLeft K) (oldRightToPlane K) g)
      (Category.comp_id (oldOverlapRight K)).symm hLeft.w).mp hBase
  exact hOut.of_right (hLegs.2.trans hLegs.1.symm) hRight

private def oldArmScheme (b : Bool) : Scheme.{u} :=
  Bool.rec (actualX₀Rees (originalCobleOldRosterA K) (originalCobleOldRosterB K))
    (Scheme.Opens.toScheme (X := originalPlane K) (oldRightOpen K)) b

private def oldArmArrow : ∀ b, oldArmScheme K b ⟶ OriginalCobleGluedOldArm K := by
  intro b
  cases b
  · exact originalCobleOldLeftEmbedding K
  · exact originalCobleDVROldRightInclusion K

/-- Pull the already verified original plane cover back along the same
old projection, then omit the overlap index which factors through the
left arm. -/
def originalCobleDVROldTwoArmOpenCover : (OriginalCobleGluedOldArm K).OpenCover.{0} := by
  let a := originalCobleOldRosterA K
  let b := originalCobleOldRosterB K
  let I := originalCobleOldCenterIdeal K
  let C : (originalPlane K).OpenCover.{0} := originalSpanOpenCover a b I rfl
  have hopen (i : Bool) : IsOpenImmersion (oldArmArrow K i) := by
    cases i
    · exact originalCobleOldLeftEmbedding_isOpenImmersion K
    · exact oldRight_open K
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool (oldArmScheme K)
    (oldArmArrow K) ?_ hopen
  intro y
  obtain ⟨i, z, hz⟩ := C.exists_eq (originalCobleGluedOldProjection K y)
  change WalkingSpan at i
  rcases i with (_ | _ | _)
  · have hz₀ : (baseOverlapLeft I ≫ parameterization K) z =
        originalCobleGluedOldProjection K y := hz
    obtain ⟨p, _, hp⟩ := Scheme.exists_preimage_of_isPullback
      (originalTwoOpen_overlap_cartesian a b I rfl) z y hz₀
    have hl := (originalTwoOpen_overlap_legs_in_glued a b I rfl).1
    refine ⟨false, oldOverlapLeft K p, ?_⟩
    change originalCobleOldLeftEmbedding K (oldOverlapLeft K p) = y
    exact (Scheme.Hom.comp_apply (oldOverlapLeft K) (originalCobleOldLeftEmbedding K) p).symm.trans
      ((congrArg (fun g : (sourceOverlap a b I).toScheme ⟶ OriginalCobleGluedOldArm K => g p)
        hl).trans hp)
  · have hz₀ : parameterization K z = originalCobleGluedOldProjection K y := hz
    obtain ⟨p, _, hp⟩ := Scheme.exists_preimage_of_isPullback
      (originalTwoOpen_left_cartesian a b I rfl) z y hz₀
    exact ⟨false, p, hp⟩
  · have hz₀ : oldRightToPlane K z = originalCobleGluedOldProjection K y := hz
    obtain ⟨p, _, hp⟩ := Scheme.exists_preimage_of_isPullback
      (originalTwoOpen_right_cartesian a b I rfl) z y hz₀
    exact ⟨true, p, hp⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
