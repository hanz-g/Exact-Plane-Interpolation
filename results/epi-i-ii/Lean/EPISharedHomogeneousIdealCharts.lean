import EPI.SeamHypersurfaceResult
import EPI.SeamFiberEquationProduct
import EPIProjPoweredDenominatorSection
import EPIProjNegativeHomogeneousPrincipalRange
import EPISchemeNativeSameIdealFromCofinalImage
import BiranIIAffineSubopenPrincipalRegular
import TauCeti.RingTheory.MvPolynomial.Dehomogenization

/-! On every standard chart of projective n-space, a nonzero homogeneous
equation generates its ideal by a regular element. The resulting isomorphism
with the negative twist respects the inclusion into the structure sheaf. -/
namespace EPI.Incidence.Coble.FirstNormalCharts
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial HomogeneousLocalization TopologicalSpace
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open AlgebraicGeometry.Scheme.IdealSheafData EPI.ProjNegativeHomogeneousMultiplication
open scoped AlgebraicGeometry
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]
variable (n : ℕ)
private abbrev G := graded K n
private abbrev P := space K n
private abbrev S := SpecOf (MvPolynomial (Fin n) K)
variable {n}
private abbrev j (i : Fin (n + 1)) : S K n ⟶ P K n := inclusion K i
private abbrev U (i : Fin (n + 1)) : (P K n).affineOpens :=
  ⟨j K i ''ᵁ ⊤,(isAffineOpen_top (S K n)).image_of_isOpenImmersion (j K i)⟩
private theorem U_eq (i : Fin (n + 1)) : (U K i).val = Proj.basicOpen (G K n) (X i) :=
  (j K i).image_top_eq_opensRange.trans (inclusion_range K i)
variable {d : ℕ} {F : MvPolynomial (Fin (n + 1)) K}
private theorem grade_mem (hF : F.IsHomogeneous d) : F ∈ G K n d := (mem_homogeneousSubmodule _ _).mpr hF
private def fraction (hF : F.IsHomogeneous d) (i : Fin (n + 1)) : LocalizationAt K i :=
  Away.mk (G K n) (lin K i) d F
    (by simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using grade_mem K hF)
private abbrev chartCoeff (hF : F.IsHomogeneous d) (i : Fin (n + 1)) : Γ(P K n,(U K i).val) :=
  (P K n).presheaf.map (homOfLE (U_eq K i).le).op
    (Proj.awayToSection (G K n) (X i) (fraction K hF i))

private theorem fraction_read (hF : F.IsHomogeneous d) (i : Fin (n + 1)) :
    affineRead K i (fraction K hF i) = Hypersurface.equation F i := by
  have h := MvPolynomial.IsHomogeneous.aeval_awayXRatio hF i
  change aeval (TauCeti.MvPolynomial.awayXRatio (R := K) i) F = fraction K hF i at h
  rw [← h]
  exact DFunLike.congr_fun (read_comp K i) F

private theorem native_chart_appIso_eq_appLE
    {T X : Scheme.{u}} (k : T ⟶ X) [IsOpenImmersion k]
    (D : X.Opens) (e : k ''ᵁ (⊤ : T.Opens) = D)
    (hT : ⊤ ≤ k ⁻¹ᵁ D) (z : Γ(X,D)) :
    (k.appIso ⊤).hom (X.presheaf.map (homOfLE e.le).op z) =
      k.appLE D ⊤ hT z := by
  let v : k ''ᵁ (⊤ : T.Opens) ⟶ D := homOfLE e.le
  let h₀ := (Scheme.Hom.preimage_image_eq k (⊤ : T.Opens)).ge
  have H : X.presheaf.map v.op ≫ (k.appIso ⊤).hom = k.appLE D ⊤ hT :=
    (congrArg (fun p => X.presheaf.map v.op ≫ p) (k.appIso_hom' ⊤)).trans
      (k.map_appLE h₀ v.op)
  exact ConcreteCategory.congr_hom H z

private theorem original_chart_fraction_appLE (i : Fin (n + 1))
    (hT : ⊤ ≤ j K i ⁻¹ᵁ Proj.basicOpen (G K n) (X i))
    (a : LocalizationAt K i) :
    (j K i).appLE (Proj.basicOpen (G K n) (X i)) ⊤ hT
      (Proj.awayToSection (G K n) (X i) a) =
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))).inv.hom
          (affineRead K i a) := by
  let f : CommRingCat.of (LocalizationAt K i) ⟶
      CommRingCat.of (MvPolynomial (Fin n) K) := CommRingCat.ofHom (affineRead K i)
  let e := Scheme.ΓSpecIso (CommRingCat.of (LocalizationAt K i))
  let c := Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))
  have hc :
      (j K i).appLE (Proj.basicOpen (G K n) (X i)) ⊤ hT
        (Proj.awayToSection (G K n) (X i) a) =
          (e.inv ≫ (Spec.map f).appTop).hom a :=
    Proj.comp_awayι_appLE_awayToSection (𝒜 := G K n) (lin K i) Nat.one_pos
      (Spec.map f) hT a
  have hn : e.inv ≫ (Spec.map f).appTop = f ≫ c.inv :=
    (Scheme.ΓSpecIso_inv_naturality f).symm
  exact hc.trans (congrArg (fun r : CommRingCat.of (LocalizationAt K i) ⟶
    Γ(S K n,⊤) => r.hom a) hn)

theorem chart_coefficient (hF : F.IsHomogeneous d) (i : Fin (n + 1)) :
    ((j K i).appIso ⊤).hom (chartCoeff K hF i) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))).inv
        (Hypersurface.equation F i) := by
  let k := j K i
  let D := Proj.basicOpen (G K n) (X i)
  let v : (U K i).val ⟶ D := homOfLE (U_eq K i).le
  let h₀ := (Scheme.Hom.preimage_image_eq k (⊤ : (S K n).Opens)).ge
  let hT : ⊤ ≤ k ⁻¹ᵁ D :=
    h₀.trans ((TopologicalSpace.Opens.map k.base).map v).le
  let a := fraction K hF i
  let z := Proj.awayToSection (G K n) (X i) a
  let c := Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))
  have h₁ : (k.appIso ⊤).hom (chartCoeff K hF i) = k.appLE D ⊤ hT z :=
    native_chart_appIso_eq_appLE k D (U_eq K i) hT z
  have h₂ : k.appLE D ⊤ hT z = c.inv.hom (affineRead K i a) :=
    original_chart_fraction_appLE K i hT a
  have h₃ : c.inv.hom (affineRead K i a) = c.inv.hom (Hypersurface.equation F i) :=
    congrArg c.inv.hom (fraction_read K hF i)
  exact h₁.trans (h₂.trans h₃)

theorem chart_principal_regular
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) (i : Fin (n + 1)) :
    (Hypersurface.ideal hF).ideal (U K i) =
      Ideal.span (Set.singleton (chartCoeff K hF i)) ∧
      IsSMulRegular Γ(P K n,(U K i).val) (chartCoeff K hF i) := by
  let I := Hypersurface.ideal hF
  let W := U K i
  let k := j K i
  let O : (S K n).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let _ : IsOpenImmersion k := ProjCoordinates.open_inclusion K i
  let E : Γ(P K n,W.val) ≅ Γ(S K n,O.val) := k.appIso O.val
  let C := Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) K))
  let c := chartCoeff K hF i
  let g : Γ(S K n,O.val) := C.inv (Hypersurface.equation F i)
  have hJ : I.comap k = ofIdealTop (Ideal.span (Set.singleton g)) := by
    rw [show I.comap k = Hypersurface.localIdeal F i from Hypersurface.restrict hF i]
    simp only [Hypersurface.localIdeal,Hypersurface.principal,BlowCenter.sheaf,
      Ideal.map_span,Set.image_singleton,g,C]; rfl
  have hO : (I.comap k).ideal O = Ideal.span (Set.singleton g) := by
    calc
      _ = (I.comap k).sections (⊤ : (S K n).Opens) := ((I.comap k).sections_eq_ideal O).symm
      _ = _ := by rw [hJ,sections_ofIdealTop_top]
  have hW : (I.comap k).ideal O = (I.ideal W).comap E.inv.hom :=
    I.ideal_comap_of_isOpenImmersion k O
  have hSurj : Function.Surjective E.inv.hom := (ConcreteCategory.bijective_of_isIso E.inv).2
  have hc : E.hom c = g := chart_coefficient K hF i
  have hInv : E.inv.hom g = c := (congrArg E.inv.hom hc).symm.trans (E.hom_inv_id_apply c)
  refine ⟨?_,?_⟩
  · calc
      I.ideal W = ((I.ideal W).comap E.inv.hom).map E.inv.hom :=
        (Ideal.map_comap_of_surjective E.inv.hom hSurj _).symm
      _ = (Ideal.span (Set.singleton g)).map E.inv.hom :=
        congrArg (Ideal.map E.inv.hom) (hW.symm.trans hO)
      _ = Ideal.span (Set.singleton c) :=
        (Ideal.map_span E.inv.hom (Set.singleton g)).trans
          (congrArg Ideal.span ((Set.image_singleton (f := ⇑(E.inv.hom)) (a := g)).trans
            (congrArg Set.singleton hInv)))
  · let e := E.commRingCatIsoToRingEquiv.trans C.commRingCatIsoToRingEquiv
    have he : e c = Hypersurface.equation F i := by
      change C.hom (E.hom c) = _
      rw [hc,Iso.inv_hom_id_apply]
    have hd : Hypersurface.equation F i ≠ 0 := by
      change TauCeti.dehomogenize i F ≠ 0
      exact TauCeti.dehomogenize_ne_zero_of_isHomogeneous i hF hne
    intro x y h
    apply e.injective
    have hxy := congrArg e h
    change e (c*x) = e (c*y) at hxy
    exact (isRegular_iff_ne_zero.mpr hd).left (by simpa only [map_mul,he] using hxy)

private theorem range_on_actual_chart (hF : F.IsHomogeneous d) (hne : F ≠ 0) (i : Fin (n + 1))
    (V : (P K n).affineOpens) (hV : V.val ≤ Proj.basicOpen (G K n) (X i)) :
    let m := negativeHomogeneousMultiplication (G K n) F (grade_mem K hF)
    Function.Injective (m.app V.val) ∧
      Set.range (m.app V.val) =
        ((Hypersurface.ideal hF).sections V.val : Set Γ(P K n,V.val)) := by
  let I := Hypersurface.ideal hF
  let hU : V.val ≤ (U K i).val := hV.trans (U_eq K i).ge
  let c := chartCoeff K hF i
  let r := (P K n).presheaf.map (homOfLE hU).op
  let a := r c
  have hD : V.val ≤ Proj.basicOpen (G K n) ((X i : MvPolynomial (Fin (n + 1)) K)^d) :=
    fun x hx hn => hV hx (x.isPrime.mem_of_pow_mem d hn)
  have hp : (X i : MvPolynomial (Fin (n + 1)) K)^d ∈ G K n d := by
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded d (lin K i)
  let c' := negativeHomogeneousActualChartCoeff (G K n) hp hD F (grade_mem K hF)
  have hCoeff : c' = a := by
    have h₁ : (homOfLE hV).op =
        (homOfLE (U_eq K i).le).op ≫ (homOfLE hU).op := Subsingleton.elim _ _
    have h₂ := (congrArg (P K n).presheaf.map h₁).trans
      ((P K n).presheaf.map_comp (homOfLE (U_eq K i).le).op (homOfLE hU).op)
    exact (actual_powered_denominator_section (G K n) (lin K i) hp (grade_mem K hF)
      V.val hD hV).trans (ConcreteCategory.congr_hom h₂
        (Proj.awayToSection (G K n) (X i) (fraction K hF i)))
  obtain ⟨hI,hc⟩ := chart_principal_regular K hF hne i
  obtain ⟨hId,Ireg⟩ := BiranII.AffineSubopenPrincipalRegular.affine_subopen_principal_regular
    I (show V ≤ U K i from hU) c hI hc
  have hReg : IsRegular a := ⟨Ireg,fun x y h => Ireg
    (show a*x = a*y from (mul_comm a x).trans (h.trans (mul_comm y a)))⟩
  have hReg' : IsRegular c' := hCoeff.symm ▸ hReg
  have hs : (I.sections V.val : Set Γ(P K n,V.val)) =
      (Ideal.span (Set.singleton a) : Set Γ(P K n,V.val)) :=
    congrArg (fun J : Ideal Γ(P K n,V.val) => (J : Set Γ(P K n,V.val)))
      ((I.sections_eq_ideal V).trans hId)
  exact ⟨negativeHomogeneousMultiplication_inj_on_actual_chart (G K n) hp hD F
      (grade_mem K hF) hReg',
    (negativeHomogeneousMultiplication_range_on_actual_chart (G K n) hp hD F
      (grade_mem K hF)).trans ((congrArg
      (fun z : Γ(P K n,V.val) => (Ideal.span (Set.singleton z) : Set Γ(P K n,V.val)))
      hCoeff).trans hs.symm)⟩

theorem ideal_is_negative_twist
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    ∃ e : Proj.twistingSheaf (G K n) (-(d : ℤ)) ≅ (Hypersurface.ideal hF).sheaf,
      e.hom ≫ (Hypersurface.ideal hF).sheafι =
        negativeHomogeneousMultiplication (G K n) F (grade_mem K hF) := by
  refine EPI.NativeSameIdealFromCofinalImage.native_same_ideal_iso_of_cofinal_range
    (Hypersurface.ideal hF)
    (negativeHomogeneousMultiplication (G K n) F (grade_mem K hF)) ?_
  intro T x
  have cover : (⨆ i : Fin (n + 1), Proj.basicOpen (G K n) (X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top (G K n) X (irrelevant_eq_span_X (Fin (n + 1)) K).le
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cover.ge (Opens.mem_top x.val))
  let Q := T ⊓ Proj.basicOpen (G K n) (X i)
  have hx : x.val ∈ Q := ⟨x.property,hi⟩
  obtain ⟨V,hAff,hxV,hSub⟩ := exists_isAffineOpen_mem_and_subset hx
  let W : (P K n).affineOpens := ⟨V,hAff⟩
  obtain ⟨hm,hR⟩ := range_on_actual_chart K hF hne i W (hSub.trans inf_le_right)
  exact ⟨V,homOfLE (hSub.trans inf_le_left),hxV,hm,hR⟩

end
end EPI.Incidence.Coble.FirstNormalCharts
