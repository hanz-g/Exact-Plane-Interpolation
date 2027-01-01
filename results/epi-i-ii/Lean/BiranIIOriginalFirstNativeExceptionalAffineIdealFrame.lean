import BiranIIOriginalFirstNativeExceptionalIdealSheaf
import BiranIIOriginalFirstNativeExceptionalTwistingMultiplication
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! The genuine affine opens of the actual original native Rees Proj carry
the same exceptional ideal, with the same original structural coefficient
as a regular generator. No auxiliary Rees ring is introduced. -/
namespace BiranII.OriginalFirstNativeExceptionalAffineIdealFrame
open CategoryTheory AlgebraicGeometry HomogeneousLocalization reesAlgebra
open BiranII.OriginalFirstNativeExceptionalFrame
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalFirstNativeExceptionalTwistingMultiplication
open BiranII.OriginalFirstNativeReesPivotRegular
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem regular_along_iso
    {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R)
    (h : IsSMulRegular R a) : IsSMulRegular S (e a) := by
  intro x y hxy
  apply e.symm.injective
  apply h
  change a * e.symm x = a * e.symm y
  change e a * x = e a * y at hxy
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm hxy

variable {A : Type u} [CommRing A] (J : Ideal A) {a : A} (ha : a ∈ J)

abbrev firstNativeExceptionalPivotImmersion :
    Spec (CommRingCat.of (firstNativeExceptionalFrameRing J ha)) ⟶ Proj (grade J) :=
  Proj.awayι (grade J) (monomialDegreeOne ha) (monomialDegreeOne_mem_grade ha) Nat.one_pos

abbrev firstNativeExceptionalPivotAffineOpen : (Proj (grade J)).affineOpens :=
  ⟨(firstNativeExceptionalPivotImmersion J ha) ''ᵁ ⊤,
    (isAffineOpen_top _).image_of_isOpenImmersion (firstNativeExceptionalPivotImmersion J ha)⟩

theorem actual_first_native_exceptional_pivot_affine_open :
    (firstNativeExceptionalPivotAffineOpen J ha).val =
      Proj.basicOpen (grade J) (monomialDegreeOne ha) :=
  (firstNativeExceptionalPivotImmersion J ha).image_top_eq_opensRange.trans
    (Proj.opensRange_awayι (grade J) (monomialDegreeOne ha)
      (monomialDegreeOne_mem_grade ha) Nat.one_pos)

private theorem coefficient_appIso :
    let B := firstNativeExceptionalFrameRing J ha
    let c := firstNativeExceptionalFrameCoeff J ha
    let U := firstNativeExceptionalPivotAffineOpen J ha
    let j := firstNativeExceptionalPivotImmersion J ha
    (j.appIso ⊤).hom (firstNativeExceptionalTwistingCoefficient J U.val a) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (c a) := by
  intro B c U j
  let g : Proj (grade J) ⟶ Spec (CommRingCat.of A) := Proj.toSpecCoeff (grade J)
  let v : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom c
  have hj : j ≫ g = Spec.map v :=
    Proj.awayι_toSpecCoeff (grade J) (monomialDegreeOne_mem_grade ha) Nat.one_pos
  let W : (Spec (CommRingCat.of B)).Opens := ⊤
  let V : (Proj (grade J)).Opens := j ''ᵁ W
  have hG : V ≤ g ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top g).ge
  have hTop : W ≤ (Spec.map v) ⁻¹ᵁ ⊤ :=
    le_top.trans (Scheme.Hom.preimage_top (Spec.map v)).ge
  have h : g.appLE ⊤ V hG ≫ (j.appIso W).hom = (Spec.map v).appTop := by
    rw [Scheme.Hom.appIso_hom']
    refine (Scheme.Hom.appLE_comp_appLE j g ⊤ V W hG _).trans ?_
    exact (Scheme.Hom.congr_appLE _ hj ⊤ W _ hTop).trans (Scheme.Hom.appLE_eq_app _)
  change ((j.appIso W).hom) (g.appLE ⊤ V hG
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = _
  rw [← CommRingCat.comp_apply, h]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality v) a).symm

theorem actual_first_native_exceptional_affine_pivot_regular_generator :
    let U := firstNativeExceptionalPivotAffineOpen J ha
    let s := firstNativeExceptionalTwistingCoefficient J U.val a
    (firstNativeExceptionalIdealSheaf J).ideal U =
      Ideal.span ({s} : Set Γ(Proj (grade J), U.val)) ∧
    IsSMulRegular Γ(Proj (grade J), U.val) s := by
  intro U s
  let B := firstNativeExceptionalFrameRing J ha
  let c := firstNativeExceptionalFrameCoeff J ha
  let j := firstNativeExceptionalPivotImmersion J ha
  let P : (Spec (CommRingCat.of B)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let b : Γ(Spec (CommRingCat.of B), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of B)).inv (c a)
  let I : (Proj (grade J)).IdealSheafData := firstNativeExceptionalIdealSheaf J
  let e : Γ(Proj (grade J), U.val) ≃+* Γ(Spec (CommRingCat.of B), ⊤) :=
    (j.appIso ⊤).commRingCatIsoToRingEquiv
  have hs : e s = b := coefficient_appIso J ha
  have hs' : e.symm b = s := (congrArg e.symm hs).symm.trans (e.symm_apply_apply s)
  have hJ : (I.comap j).ideal P = Ideal.span ({b} : Set Γ(Spec (CommRingCat.of B), ⊤)) := by
    have h := actual_first_native_exceptional_ideal_on_affine_pivot J ha
    change I.comap j = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span ({b} : Set Γ(Spec (CommRingCat.of B), ⊤))) at h
    rw [h, ← Scheme.IdealSheafData.sections_eq_ideal,
      Scheme.IdealSheafData.sections_ofIdealTop_top]
  have hmap : (I.ideal U).comap e.symm.toRingHom =
      Ideal.span ({b} : Set Γ(Spec (CommRingCat.of B), ⊤)) :=
    (I.ideal_comap_of_isOpenImmersion j P).symm.trans hJ
  have hcancel : ((I.ideal U).comap e.symm.toRingHom).map e.symm.toRingHom = I.ideal U :=
    Ideal.map_comap_of_surjective e.symm.toRingHom e.symm.surjective (I.ideal U)
  have hspan : (Ideal.span ({b} : Set Γ(Spec (CommRingCat.of B), ⊤))).map e.symm.toRingHom =
      Ideal.span ({e.symm b} : Set Γ(Proj (grade J), U.val)) := by
    simp only [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom]
  have hh := hcancel.symm.trans ((congrArg (Ideal.map e.symm.toRingHom) hmap).trans hspan)
  have hreg : IsSMulRegular B (c a) :=
    (actual_first_native_rees_pivot_regular_and_ratio_product J ha ha).1.isSMulRegular
  let eB : B ≃+* Γ(Spec (CommRingCat.of B), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of B)).symm.commRingCatIsoToRingEquiv
  have hreg' : IsSMulRegular Γ(Spec (CommRingCat.of B), ⊤) b := regular_along_iso eB (c a) hreg
  exact ⟨hs' ▸ hh, hs' ▸ regular_along_iso e.symm b hreg'⟩

end
end BiranII.OriginalFirstNativeExceptionalAffineIdealFrame
