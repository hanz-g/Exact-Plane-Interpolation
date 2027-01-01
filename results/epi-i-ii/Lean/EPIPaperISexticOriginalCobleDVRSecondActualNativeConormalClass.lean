import EPIPaperISexticOriginalCobleDVRSecondActualConormalPairSectionBasis

/-! Included elements of the SAME original centre ideal give genuine pulled conormal sections.
On each actual pair chart these sections agree exactly modulo the square, by the verified actual
trace and the real affine Gamma open immersion; ring operations agree with the actual centre
structural map. No new geometric model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open EPI.ActualNativePullbackSections BiranII.NativeOpenImmersionUnitSectionBijection
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K×K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev c := originalCobleDVRSecondCenterInclusion K v
private abbrev I := originalCobleDVRSecondCenter K v
private abbrev R (U : (F K v).affineOpens) := Γ(F K v,U.val)
private abbrev J (U : (F K v).affineOpens) := (I K v).ideal U
private abbrev W (U : (F K v).affineOpens) := (c K v) ⁻¹ᵁ U.val
private abbrev M : (G K).Modules := (Scheme.Modules.pullback (c K v)).obj (I K v).sheaf

def originalCobleDVRSecondActualConormalIncludedSection (U : (F K v).affineOpens)
    (x : J K v U) : Γ((I K v).sheaf,U.val) :=
  (I K v).sectionMk x.val (by rw [(I K v).sections_eq_ideal U]; exact x.property)

def originalCobleDVRSecondActualNativeConormalClass (U : (F K v).affineOpens)
    (x : J K v U) : Γ(M K v,W K v U) :=
  actualNativePullSection (c K v) (I K v).sheaf U.val
    (originalCobleDVRSecondActualConormalIncludedSection K v U x)

private abbrev s := originalCobleDVRSecondActualConormalIncludedSection K v
private abbrev z := originalCobleDVRSecondActualNativeConormalClass K v

theorem original_Coble_DVR_second_actual_native_conormal_class_add
    (U : (F K v).affineOpens) (x y : J K v U) :
    z K v U (x+y) = z K v U x+z K v U y := by
  let pull : Γ((I K v).sheaf,U.val) → Γ(M K v,W K v U) :=
    actualNativePullSection (c K v) (I K v).sheaf U.val
  have hx : s K v U (x+y)=s K v U x+s K v U y := by
    exact (I K v).sectionMk_add _ _
  have h : pull (s K v U x + s K v U y)=pull (s K v U x)+pull (s K v U y) :=
    map_add (((pullbackPushforwardAdjunction (c K v)).unit.app (I K v).sheaf).app U.val).hom _ _
  exact (congrArg pull hx).trans h

theorem original_Coble_DVR_second_actual_native_conormal_class_smul
    (U : (F K v).affineOpens) (a : R K v U) (x : J K v U) :
    z K v U (a • x) =
      (show Γ(G K,W K v U) from (c K v).app U.val a) • z K v U x := by
  let pull : Γ((I K v).sheaf,U.val) → Γ(M K v,W K v U) :=
    actualNativePullSection (c K v) (I K v).sheaf U.val
  have h : s K v U (a • x)=a • s K v U x :=
    ((I K v).smul_sectionMk a
      (show x.val ∈ (I K v).sections U.val from by
        rw [(I K v).sections_eq_ideal U]; exact x.property)).symm
  exact (congrArg pull h).trans
    (actualNativePullSection_mul (c K v) (I K v).sheaf U.val a (s K v U x))

/-- The literal original ideal quotient detects equality of actual pulled conormal sections. The
native topological comparison is the verified map on the very same Gamma affine quotient, with a
genuine open immersion, not an arbitrary chosen abstract cotangent space. -/
theorem original_Coble_DVR_second_actual_native_conormal_class_eq
    (r : OriginalCobleDVRSecondCentralPairIndex K v) (x y : J K v r.U) :
    z K v r.U x=z K v r.U y ↔ (x.val-y.val)∈(J K v r.U)^2 := by
  let Q := CommRingCat.of ((R K v r.U) ⧸ J K v r.U)
  let b := originalCobleDVRSecondCenterAffineChart K v r.U
  let C := ModuleCat.of Q (J K v r.U).Cotangent
  let B := W K v r.U
  let _ : IsOpenImmersion b := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v r.U
  have hRange : b.opensRange=B :=
    TopologicalSpace.Opens.ext (originalCobleDVRSecondCenterAffineChart_range K v r.U)
  have hPre : b ⁻¹ᵁ B=⊤ :=
    (congrArg (fun U : (G K).Opens => b ⁻¹ᵁ U) hRange.symm).trans b.preimage_opensRange
  let d : (⊤ : (Spec Q).Opens)⟶b ⁻¹ᵁ B :=
    homOfLE (original_Coble_DVR_second_actual_conormal_chart_top_le K v r)
  have hd : d=eqToHom hPre.symm := Subsingleton.elim _ _
  let _ : IsIso d := by rw [hd]; infer_instance
  let N := (Scheme.Modules.pullback b).obj (M K v)
  let e := originalCobleDVRSecondActualLocalConormalTildeIso K v r.U
  let read : Γ(M K v,B) → Γ(tilde C,(⊤ : (Spec Q).Opens)) :=
    fun w => e.hom.app ⊤
      (actualNativePullSectionLE b (M K v) B ⊤
        (original_Coble_DVR_second_actual_conormal_chart_top_le K v r) w)
  have hU : Function.Bijective (actualNativePullSection b (M K v) B) :=
    actual_native_openImmersion_unit_section_bijective b B hRange.symm.le (M K v)
  have hD : Function.Bijective (N.presheaf.map d.op) :=
    ConcreteCategory.bijective_of_isIso _
  have hE : Function.Bijective (e.hom.app ⊤) := ConcreteCategory.bijective_of_isIso _
  have hRead : Function.Bijective read := hE.comp (hD.comp hU)
  have h₀ (w : J K v r.U) : read (z K v r.U w)=
      tilde.toOpen C ⊤ ((J K v r.U).toCotangent w) :=
    original_Coble_DVR_second_actual_local_conormal_section_read K v r w
  let _ : IsIso (tilde.toOpen C ⊤) := tilde.isIso_toOpen_top (R := Q) (M := C)
  have hT : Function.Bijective (tilde.toOpen C ⊤) := ConcreteCategory.bijective_of_isIso _
  constructor
  · intro h
    exact (Ideal.toCotangent_eq (J K v r.U)).mp
      (hT.injective ((h₀ x).symm.trans ((congrArg read h).trans (h₀ y))))
  · intro h
    exact hRead.injective ((h₀ x).trans
      ((congrArg (tilde.toOpen C ⊤) ((Ideal.toCotangent_eq (J K v r.U)).mpr h)).trans (h₀ y).symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
