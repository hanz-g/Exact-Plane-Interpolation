import EPIActualNativeRegularIdealPullbackAtlases
import BiranIIOriginalFirstNativeExceptionalIdealSheaf

/-! The regular principal atlas of the true native positive exceptional powers,
and transport through actual open embeddings. No domain assumption is needed:
the genuine pivot is regular on its homogeneous-localization chart. -/
namespace BiranII.NativeExceptionalRegularPrincipalAtlas
open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization reesAlgebra
open AlgebraicGeometry.Scheme.IdealSheafData
open BiranII.OriginalFirstNativeExceptionalIdealSheaf BiranII.OriginalFirstNativeReesPivotRegular
open BiranII.OriginalFirstNativeExceptionalFrame
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

private theorem regular_of_ring_equiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (c : A) (hc : IsRegular c) : IsRegular (e c) :=
  (Commute.isRegular_iff (fun x => mul_comm (e c) x)).mpr (by
    intro x y hxy
    apply e.symm.injective
    apply hc.left
    change e c * x = e c * y at hxy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm hxy)

theorem regular_principal_around_image_of_open_immersion
    {S X : Scheme.{u}} (j : S ⟶ X) [IsOpenImmersion j]
    (D : X.IdealSheafData) (U : S.affineOpens) (y : S) (hy : y ∈ U.val)
    (c : Γ(S,U.val)) (hc : IsRegular c) (hD : (D.comap j).ideal U = Ideal.span {c}) :
    ∃ V : X.affineOpens, j y ∈ V.val ∧
      ∃ a : Γ(X,V.val), IsRegular a ∧ D.ideal V = Ideal.span {a} := by
  let V : X.affineOpens := ⟨j ''ᵁ U.val,U.property.image_of_isOpenImmersion j⟩
  let E : Γ(X,V.val) ≅ Γ(S,U.val) := j.appIso U.val
  let a : Γ(X,V.val) := E.inv c
  have hC : (D.ideal V).comap E.inv.hom = Ideal.span {c} :=
    (ideal_comap_of_isOpenImmersion D j U).symm.trans hD
  have hs : Function.Surjective E.inv.hom := (ConcreteCategory.bijective_of_isIso E.inv).2
  refine ⟨V,⟨y,hy,rfl⟩,a,regular_of_ring_equiv E.symm.commRingCatIsoToRingEquiv c hc,?_⟩
  calc
    D.ideal V = ((D.ideal V).comap E.inv.hom).map E.inv.hom :=
      (Ideal.map_comap_of_surjective E.inv.hom hs (D.ideal V)).symm
    _ = (Ideal.span {c}).map E.inv.hom := congrArg (Ideal.map E.inv.hom) hC
    _ = Ideal.span {a} := by rw [Ideal.map_span, Set.image_singleton]

theorem native_exceptional_power_regular_principal_atlas
    {A : Type u} [CommRing A] (J : Ideal A) {ι : Type w}
    (x : ι → A) (hx : ∀ i, x i ∈ J) (hJ : Ideal.span (Set.range x) = J) (n : ℕ) :
    RegularPrincipalAroundEveryPoint (firstNativeExceptionalIdealSheaf J ^ n) := by
  intro y
  let a : ι → reesAlgebra J := fun i => monomialDegreeOne (hx i)
  have hc : (⨆ i, Proj.basicOpen (grade J) (a i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (grade J) a (irrelevant_eq_span_monomialDegreeOne hJ).le
  have hm : y ∈ ⨆ i, Proj.basicOpen (grade J) (a i) := hc.ge (Opens.mem_top y)
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hm
  let H : Type u := firstNativeExceptionalFrameRing J (hx i)
  let S := Spec (CommRingCat.of H)
  let U : S.affineOpens := ⟨⊤,isAffineOpen_top S⟩
  let j : S ⟶ Proj (grade J) :=
    Proj.awayι (grade J) (a i) (monomialDegreeOne_mem_grade (hx i)) Nat.one_pos
  have hRange : y ∈ j.opensRange := (Proj.opensRange_awayι (grade J) (a i)
    (monomialDegreeOne_mem_grade (hx i)) Nat.one_pos).symm ▸ hi
  obtain ⟨z,rfl⟩ := (show y ∈ Set.range j from hRange)
  let c : H := firstNativeExceptionalFrameCoeff J (hx i) (x i)
  let e := (Scheme.ΓSpecIso (CommRingCat.of H)).symm.commRingCatIsoToRingEquiv
  let d : Γ(S,⊤) := e c
  have hReg : IsLeftRegular c :=
    (actual_first_native_rees_pivot_regular_and_ratio_product J (hx i) (hx i)).1
  have hReg' : IsRegular d :=
    regular_of_ring_equiv e c ((Commute.isRegular_iff (fun x => mul_comm c x)).mpr hReg)
  have hD : ((firstNativeExceptionalIdealSheaf J ^ n).comap j).ideal U =
      Ideal.span ({d ^ n} : Set Γ(S,⊤)) := by
    rw [comap_pow, ideal_pow, actual_first_native_exceptional_ideal_on_affine_pivot J (hx i)]
    have hTop : (ofIdealTop (Ideal.span ({d} : Set Γ(S,⊤)))).ideal U =
        Ideal.span ({d} : Set Γ(S,⊤)) := by
      exact (Scheme.IdealSheafData.equivOfIsAffine (X := S)).apply_symm_apply _
    change (ofIdealTop (Ideal.span ({d} : Set Γ(S,⊤)))).ideal U ^ n = _
    rw [hTop, Ideal.span_singleton_pow]
  exact regular_principal_around_image_of_open_immersion j _
    U z (Opens.mem_top z) (d ^ n) (hReg'.pow n) hD

end
end BiranII.NativeExceptionalRegularPrincipalAtlas
