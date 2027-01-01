import EPIPaperISexticOriginalCobleDVRFirstGenericGlobalMarkedBlowup
import EPIPaperISexticOriginalCobleDVRFirstExceptionalIdealSpecialization

/-! Exact coverage by the original generic marked affine Rees chart and
the actual off-centre identity chart, and the literal first exceptional
ideal on this whole actual generic coefficient fibre. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := OriginalCobleDVRFirstGenericBlowup K v
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev U := originalCobleDVRGenericPlaneParameterization K
private abbrev V := originalCobleDVRFirstGenericCentreComplement K v
private abbrev l := originalCobleDVRFirstGenericBlowupLeft K v
private abbrev r := originalCobleDVRFirstGenericBlowupRight K v
private abbrev g := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev j := originalCobleDVRFirstGenericBlowupToFirst K v
private abbrev p := originalCobleDVRGenericPlaneToDVR K

private theorem genericLeft_open : IsOpenImmersion (l K v) :=
  MorphismProperty.of_isPullback (originalCobleDVRFirstGenericBlowup_left_cartesian K v)
    (originalCobleDVRGenericPlaneParameterization_isOpenImmersion K)
private theorem genericRight_open : IsOpenImmersion (r K v) :=
  MorphismProperty.of_isPullback (originalCobleDVRFirstGenericBlowup_right_cartesian K v)
    (inferInstanceAs (IsOpenImmersion (V K v).ι))
attribute [local instance] genericLeft_open genericRight_open

theorem originalCobleDVRGenericPlane_actual_two_marked_opens_cover :
    let _ := originalCobleDVRGenericPlaneParameterization_isOpenImmersion K
    (U K).opensRange ⊔ V K v = ⊤ := by
  let _ : IsOpenImmersion (U K) := originalCobleDVRGenericPlaneParameterization_isOpenImmersion K
  have hU : (U K).opensRange =
      (p K) ⁻¹ᵁ originalCobleDVRPlane_X₀Open K :=
    (originalCobleDVRGenericPlaneParameterization_range K).trans
      (originalCobleDVRGenericPlane_preimage_coordinate K 0).symm
  apply top_unique
  intro x _
  have hx : p K x ∈ originalCobleDVRPlane_X₀Open K ⊔ originalCobleDVROffCenter K v :=
    (originalCobleDVRProjectiveCenter_baseCover K v).ge (TopologicalSpace.Opens.mem_top _)
  rcases hx with hx | hx
  · exact Or.inl (hU.ge ((Scheme.Hom.mem_preimage (p K)).mpr hx))
  · exact Or.inr ((Scheme.Hom.mem_preimage (p K)).mpr hx)

private def cellScheme (b : Bool) : Scheme.{u} :=
  Bool.rec (OriginalCobleDVRFirstGenericLeftArm K v) (V K v).toScheme b
private def cellArrow : ∀ b, cellScheme K v b ⟶ Y K v := by
  intro b
  cases b
  · exact l K v
  · exact r K v

def originalCobleDVRFirstGenericBlowupTwoArmCover : (Y K v).OpenCover.{0} := by
  let _ : IsOpenImmersion (U K) := originalCobleDVRGenericPlaneParameterization_isOpenImmersion K
  refine Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool (cellScheme K v) (cellArrow K v) ?_ ?_
  · intro x
    have hx : g K v x∈(U K).opensRange ⊔ V K v :=
      (originalCobleDVRGenericPlane_actual_two_marked_opens_cover K v).ge
        (TopologicalSpace.Opens.mem_top _)
    rcases hx with hx | hx
    · obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp hx
      obtain ⟨b,_,hb⟩ := Scheme.exists_preimage_of_isPullback
        (originalCobleDVRFirstGenericBlowup_left_cartesian K v) z x hz
      exact ⟨false,b,hb⟩
    · let z : (V K v).toScheme := ⟨g K v x,hx⟩
      obtain ⟨b,_,hb⟩ := Scheme.exists_preimage_of_isPullback
        (originalCobleDVRFirstGenericBlowup_right_cartesian K v) z x rfl
      exact ⟨true,b,hb⟩
  · intro b
    cases b
    · exact genericLeft_open K v
    · exact genericRight_open K v

theorem originalCobleDVRFirstGenericBlowupTwoArmCover_arrows :
    let C := originalCobleDVRFirstGenericBlowupTwoArmCover K v
    C.f (show C.I₀ from false)=l K v ∧ C.f (show C.I₀ from true)=r K v :=
  ⟨rfl,rfl⟩

abbrev originalCobleDVRFirstGenericExceptionalIdeal : (Y K v).IdealSheafData :=
  (originalCobleDVRGenericProjectiveCenter K v).comap (g K v)

theorem originalCobleDVRFirstGenericExceptionalIdeal_exact :
    (originalCobleDVRFirstMarkedExceptionalIdeal K v).comap (j K v) =
      originalCobleDVRFirstGenericExceptionalIdeal K v := by
  let I := originalCobleDVRProjectiveCenter K v
  let π := originalCobleDVRFirstProjection K v
  have h : j K v≫π=g K v≫p K := pullback.condition
  change (I.comap π).comap (j K v)=(originalCobleDVRGenericProjectiveCenter K v).comap (g K v)
  exact (comap_comp I (j K v) π).symm.trans
    ((congrArg (fun f => I.comap f) h).trans ((comap_comp I (g K v) (p K)).trans
      (congrArg (fun I => I.comap (g K v)) (originalCobleDVRGenericProjectiveCenter_exact K v))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
