import EPIPaperISexticOriginalCobleDVRSecondGlobalWNativeChartRestriction
import EPIPaperISexticOriginalCobleDVRSecondGlobalAmbientNativeRestriction

/-! The exact native exceptional chart on the actual global W is the
inverse image of its original global degree-one principal open. No
merely set-theoretic analogue of the original Rees is substituted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev A (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  Spec (CommRingCat.of (actualReesChart (I K v U) t))
private abbrev B (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  Spec (CommRingCat.of (nativeExceptionalChartRing (I K v U) t))
private abbrev b := originalCobleDVRSecondGlobalDegreeOneArrow K v
private abbrev w := originalCobleDVRSecondGlobalWNativeChart K v
private abbrev P (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev q (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  Spec.map (CommRingCat.ofHom (nativeExceptionalChartQuotient (I K v U) t))

theorem original_Coble_DVR_second_global_W_native_principal_cartesian
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    IsPullback (q K v U t) (w K v U t) (b K v U t) (f K v) :=
  (nativeExceptionalFibreChart_cartesian (I K v U) t).flip.paste_vert
    (originalCobleDVRSecondNativeExceptionalToGlobalW_cartesian K v U)

theorem original_Coble_DVR_second_global_W_native_principal_isOpenImmersion
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    IsOpenImmersion (w K v U t) :=
  MorphismProperty.of_isPullback
    (original_Coble_DVR_second_global_W_native_principal_cartesian K v U t)
    (original_Coble_DVR_second_global_degree_one_isOpenImmersion K v U t)

attribute [local instance] original_Coble_DVR_second_global_W_native_principal_isOpenImmersion

theorem original_Coble_DVR_second_global_W_native_principal_range
    (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :
    (w K v U t).opensRange = (f K v) ⁻¹ᵁ P K v U t := by
  let C := original_Coble_DVR_second_global_W_native_principal_cartesian K v U t
  have h : Set.range (w K v U t) = (f K v) ⁻¹' Set.range (b K v U t) := by
    apply Set.ext
    intro x
    change (∃ z : B K v U t, w K v U t z = x) ↔
      (∃ y : A K v U t, b K v U t y = f K v x)
    constructor
    · rintro ⟨z,hz⟩
      have hw : f K v (w K v U t z) = b K v U t (q K v U t z) :=
        (Scheme.Hom.comp_apply (w K v U t) (f K v) z).symm.trans
          ((congrArg (fun j : B K v U t ⟶ X K v => j z) C.w.symm).trans
            (Scheme.Hom.comp_apply (q K v U t) (b K v U t) z))
      exact ⟨q K v U t z,hw.symm.trans (congrArg (fun y : W K v => f K v y) hz)⟩
    · rintro ⟨y,hy⟩
      obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback C y x hy
      exact ⟨z,hz⟩
  have hP : Set.range (b K v U t) = (P K v U t : Set ↥(X K v)) :=
    congrArg (fun H : (X K v).Opens => (H : Set ↥(X K v)))
      (original_Coble_DVR_second_global_principal_open_is_native_range K v U t).symm
  exact TopologicalSpace.Opens.ext (h.trans (congrArg (fun H : Set ↥(X K v) =>
    (f K v) ⁻¹' H) hP))

end EPIPaperISexticProj.E0AlgebraicSpecialization
