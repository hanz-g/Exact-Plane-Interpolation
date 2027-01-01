import EPIPaperISexticOriginalCobleDVRSecondActualConormalQuotientFrameRead

/-! Invert the actual conormal centre quotient scalar map with the
literal scheme-chart read. This is the actual closed Cartesian square
as used to identify the chosen Euler scalar with the binary ratio. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualNativeAffineOpenIdealTopRead
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
variable (U : (Y K v).affineOpens)
private abbrev R := Γ(Y K v,U.val)
private abbrev Q := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev W := (c K v) ⁻¹ᵁ U.val
private abbrev j := originalCobleDVRSecondCenterAffineChart K v U
private abbrev q := Ideal.Quotient.mk ((I K v).ideal U)
private abbrev σ := originalCobleDVRSecondActualConormalQuotientStructureRingIso K v U

theorem original_Coble_DVR_second_actual_conormal_affine_chart_top_le :
    (⊤ : (Spec (CommRingCat.of (Q K v U))).Opens)≤(j K v U) ⁻¹ᵁ W K v U := by
  let _ : IsOpenImmersion (j K v U) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v U
  have h : (j K v U).opensRange=W K v U :=
    TopologicalSpace.Opens.ext (originalCobleDVRSecondCenterAffineChart_range K v U)
  exact (j K v U).preimage_opensRange.ge.trans
    ((j K v U).preimage_mono h.le)

def originalCobleDVRSecondActualConormalAffineRingRead : Γ(G K,W K v U) →+* Q K v U :=
  (Scheme.ΓSpecIso (CommRingCat.of (Q K v U))).hom.hom.comp
    (((j K v U).appLE (W K v U) ⊤
      (original_Coble_DVR_second_actual_conormal_affine_chart_top_le K v U)).hom)

theorem original_Coble_DVR_second_actual_conormal_affine_read_quotient (a : R K v U) :
    originalCobleDVRSecondActualConormalAffineRingRead K v U ((c K v).app U.val a)=q K v U a := by
  let f := U.property.fromSpec
  let w := j K v U
  let k := CommRingCat.ofHom (q K v U)
  let s := Spec.map k
  let hw := original_Coble_DVR_second_actual_conormal_affine_chart_top_le K v U
  let hf := actual_native_affine_fromSpec_top_le U
  let hs : (⊤ : (Spec (CommRingCat.of (Q K v U))).Opens)≤s⁻¹ᵁ (⊤ : (Spec (R K v U)).Opens) :=
    s.preimage_top.ge
  have h₀ : (c K v).appLE U.val (W K v U) le_rfl=(c K v).app U.val :=
    (c K v).appLE_eq_app
  have h₁ := Scheme.Hom.appLE_comp_appLE w (c K v) U.val (W K v U) ⊤ le_rfl hw
  have h₂ := Scheme.Hom.appLE_comp_appLE s f U.val ⊤ ⊤ hf hs
  have h₃ := Scheme.Hom.congr_appLE _
        (originalCobleDVRSecondCenterAffineChart_over_first K v U) U.val ⊤ (hw.trans (w.preimage_mono (show W K v U≤(c K v)⁻¹ᵁ U.val from le_rfl))) (hs.trans (s.preimage_mono hf))
  have h₄ : f.appLE U.val ⊤ hf=(Scheme.ΓSpecIso (R K v U)).inv :=
    actual_native_affine_fromSpec_top_read U
  have h₅ : s.appLE ⊤ ⊤ hs=s.appTop := s.appLE_eq_app
  have hMap : (c K v).app U.val≫w.appLE (W K v U) ⊤ hw =
      (Scheme.ΓSpecIso (R K v U)).inv≫s.appTop :=
    (congrArg (fun z => z≫w.appLE (W K v U) ⊤ hw) h₀.symm).trans
      (h₁.trans (h₃.trans (h₂.symm.trans (congrArg₂ (·≫·) h₄ h₅))))
  let eR := Scheme.ΓSpecIso (R K v U)
  let eQ := Scheme.ΓSpecIso (CommRingCat.of (Q K v U))
  have hVal := ConcreteCategory.congr_hom hMap a
  exact (congrArg eQ.hom hVal).trans
    ((ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality k) (eR.inv a)).trans
      (congrArg k (eR.inv_hom_id_apply a)))

theorem original_Coble_DVR_second_actual_conormal_affine_read_inverse (x : Q K v U) :
    originalCobleDVRSecondActualConormalAffineRingRead K v U (σ K v U x)=x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (congrArg (originalCobleDVRSecondActualConormalAffineRingRead K v U)
      (original_Coble_DVR_second_actual_conormal_quotient_scalar_read K v U a)).trans
    (original_Coble_DVR_second_actual_conormal_affine_read_quotient K v U a)

theorem original_Coble_DVR_second_actual_conormal_affine_read_injective :
    Function.Injective (originalCobleDVRSecondActualConormalAffineRingRead K v U) := by
  intro a b h
  obtain ⟨x,rfl⟩ := (σ K v U).surjective a
  obtain ⟨y,rfl⟩ := (σ K v U).surjective b
  exact congrArg (σ K v U) ((original_Coble_DVR_second_actual_conormal_affine_read_inverse K v U x).symm.trans
    (h.trans (original_Coble_DVR_second_actual_conormal_affine_read_inverse K v U y)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
