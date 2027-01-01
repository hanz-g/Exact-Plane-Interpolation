import EPIActualNativeSignedModelFactorOverlap

/-! Actual section of the pulled named Proj twist from any homogeneous
form, and its exact coefficient on an arbitrary degree-one chart.
This is the generic form readback needed for the original pencil, not
an identification of the actual old conormal. -/
noncomputable section
namespace EPI.ActualPulledHomogeneousFormSection
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousLocalization Scheme.Modules
open EPI.ActualNativePullbackSections EPI.ActualSignedProjPulledFrames EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u v
variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (G : ℕ→σ) [GradedRing G] {X : Scheme.{u}} (p : X⟶Proj G)
variable {n : ℕ} {F f : A} (hF : F∈G n) (hf : f∈G 1)
private abbrev L := (Scheme.Modules.pullback p).obj (Proj.twistingSheaf G (n:ℤ))
private abbrev T := Proj.twistingSheaf G (n:ℤ)
private abbrev U := Proj.basicOpen G f
private def top : Γ(T G (n:=n),⊤) := Proj.toTwistingSheaf G rfl ⊤ ⟨F,hF⟩
private abbrev gen :=
  Proj.twistingSheaf.epiThinChartGenerator (n:ℤ) f hf (U G (f:=f)) le_rfl

private theorem top_restrict_frame :
    (T G (n:=n)).presheaf.map (U G (f:=f)).leTop.op (top G hF)=
      signedHomogeneousChartCoeff G F hF hf (U G (f:=f)) le_rfl • gen G (n:=n) hf := by
  let V := U G (f:=f)
  have hRes : (T G (n:=n)).presheaf.map V.leTop.op (top G hF)=
      Proj.toTwistingSheaf G rfl V ⟨F,hF⟩ :=
    Proj.res_toTwistingSheaf rfl V.leTop ⟨F,hF⟩
  rw [hRes]
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.val.isPrime
  rw [Proj.twistingSheaf.smul_apply,Proj.toTwistingSheaf_apply_apply,
    signedHomogeneousChartCoeff_value,Proj.twistingSheaf.epiThinChartGenerator_apply,
    Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp [mul_comm]

def actualPulledHomogeneousFormSection : Γ(L G p (n:=n),⊤) :=
  actualNativePullSectionLE p (T G (n:=n)) ⊤ ⊤ le_rfl (top G hF)

theorem actual_pulled_homogeneous_form_section_chart_read
    (V : X.Opens) (hV : V≤p⁻¹ᵁ U G (f:=f)) :
    (L G p (n:=n)).presheaf.map V.leTop.op (actualPulledHomogeneousFormSection G p hF) =
      p.appLE (U G (f:=f)) V hV
        (signedHomogeneousChartCoeff G F hF hf (U G (f:=f)) le_rfl) •
      nativeSignedModelFactorSection G p (n:ℤ) hf V hV := by
  let N := L G p (n:=n)
  let M := T G (n:=n)
  let D := U G (f:=f)
  let φ := top G hF
  let a := signedHomogeneousChartCoeff G F hF hf D le_rfl
  let s := gen G (n:=n) hf
  have h₁ : N.presheaf.map V.leTop.op (actualPulledHomogeneousFormSection G p hF) =
      actualNativePullSectionLE p M ⊤ V le_top φ :=
    actualNativePullSectionLE_restrict_source p M ⊤ le_rfl V.leTop.le φ
  have h₂ : actualNativePullSectionLE p M D V hV (M.presheaf.map D.leTop.op φ) =
      actualNativePullSectionLE p M ⊤ V le_top φ :=
    actualNativePullSectionLE_restrict_target p M D.leTop.le V hV φ
  have h₃ : actualNativePullSectionLE p M D V hV (a • s) =
      p.appLE D V hV a • actualNativePullSectionLE p M D V hV s := by
    unfold actualNativePullSectionLE
    rw [actualNativePullSection_mul,Scheme.Modules.map_smul]
    rfl
  have hR : nativeSignedModelFactorSection G p (n:ℤ) hf V hV =
      actualNativePullSectionLE p M D V hV s :=
    actual_signed_Proj_pulled_frame_ambient_section_on_subopen G p (n:ℤ) hf D le_rfl V hV
  exact h₁.trans (h₂.symm.trans
    ((congrArg (actualNativePullSectionLE p M D V hV) (top_restrict_frame G hF hf)).trans
      (h₃.trans (congrArg (p.appLE D V hV a • ·) hR.symm))))

end EPI.ActualPulledHomogeneousFormSection
