import EPIActualRegularPrincipalClosedAffine

/-! A genuine closed flag E→S→Y has cofinal actual affine weighted
pairs whenever the old ideal is regularly principal, the second
ideal is principal, its image on S is regularly principal, and that
image agrees with the true E ideal near E. The result chooses actual
affine opens of Y, not auxiliary regular local rings. -/
noncomputable section
namespace EPI.ActualClosedFlagWeightedPair
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.IdealSheafData
open EPI.ActualNativeRegularIdealPullback EPI.ActualRegularPrincipalPullback
open EPI.ActualRegularPrincipalClosedAffine
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

abbrev PrincipalAffineAroundEveryPoint {Y : Scheme.{u}} (J : Y.IdealSheafData) : Prop :=
  ∀ x : Y, ∃ A : Y.affineOpens, x ∈ A.val ∧
    ∃ u : Γ(Y,A.val), J.ideal A = Ideal.span (Set.singleton u)

theorem principal_affine_atlas_comap_of_regular_principal
    {Y F : Scheme.{u}} (f : Y ⟶ F) (J : F.IdealSheafData)
    (hJ : RegularPrincipalAroundEveryPoint J) :
    PrincipalAffineAroundEveryPoint (J.comap f) := by
  intro x
  obtain ⟨A,hA,a,_,ha⟩ := hJ (f x)
  have hx : x ∈ f ⁻¹ᵁ A.val := (Scheme.Hom.mem_preimage f).mpr hA
  obtain ⟨U,hUa,hU,hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  let U' : Y.affineOpens := ⟨U,hUa⟩
  let u := f.appLE A.val U'.val hUV a
  exact ⟨U',hU,u,actual_principal_ideal_comap_on_smaller_affine f J A U' hUV a ha⟩

def actual_closed_affine_preimage {Y S : Scheme.{u}} (j : S ⟶ Y)
    [IsClosedImmersion j] (A : Y.affineOpens) : S.affineOpens :=
  ⟨j ⁻¹ᵁ A.val,A.property.preimage j⟩

private theorem image_of_actual_principal_generator {Y S : Scheme.{u}}
    (j : S ⟶ Y) [IsClosedImmersion j] (J : Y.IdealSheafData)
    (A : Y.affineOpens) (u : Γ(Y,A.val)) (hu : J.ideal A = Ideal.span (Set.singleton u)) :
    (J.comap j).ideal (actual_closed_affine_preimage j A) =
      Ideal.span (Set.singleton (j.app A.val u)) := by
  let B := actual_closed_affine_preimage j A
  have h := actual_principal_ideal_comap_on_smaller_affine j J A B le_rfl u hu
  have h' : j.appLE A.val B.val le_rfl u = j.app A.val u :=
    ConcreteCategory.congr_hom (j.app_eq_appLE (U := A.val)).symm u
  exact h.trans (congrArg (fun z => Ideal.span (Set.singleton z)) h')

theorem exists_actual_closed_flag_cofinal_weighted_pair
    {Y S E : Scheme.{u}} (j : S ⟶ Y) [IsClosedImmersion j]
    (p : E ⟶ S) [IsClosedImmersion p] (J : Y.IdealSheafData)
    (hV : RegularPrincipalAroundEveryPoint j.ker)
    (hU : PrincipalAffineAroundEveryPoint J)
    (hImage : RegularPrincipalAroundEveryPoint (J.comap j))
    (hOwn : ∀ x : E, ∃ B : S.affineOpens, p x ∈ B.val ∧
      (J.comap j).ideal B = p.ker.ideal B)
    (T : Y.Opens) (x : E) (hx : j (p x) ∈ T) :
    ∃ (A : Y.affineOpens) (_ : A.val ≤ T), j (p x) ∈ A.val ∧
      ∃ u v : Γ(Y,A.val),
        J.ideal A = Ideal.span (Set.singleton u) ∧
        j.ker.ideal A = Ideal.span (Set.singleton v) ∧ IsRegular v ∧
        IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton v)) u) ∧
        (J.comap j).ideal (actual_closed_affine_preimage j A) =
          p.ker.ideal (actual_closed_affine_preimage j A) := by
  obtain ⟨A₀,hA₀,u₀,hu₀⟩ := hU (j (p x))
  obtain ⟨B₀,hB₀,v₀,hv₀,hj₀⟩ := hV (j (p x))
  obtain ⟨C₀,hC₀,hown⟩ := hOwn x
  obtain ⟨P,hP,hPre⟩ := (Scheme.Hom.isClosedEmbedding j).isInducing.isOpen_iff.mp C₀.val.isOpen
  let W : Y.Opens := ⟨P,hP⟩
  have hW : j ⁻¹ᵁ W = C₀.val := Opens.ext hPre
  have hxW : j (p x) ∈ W := (Scheme.Hom.mem_preimage j).mp (hW.symm ▸ hC₀)
  let Q := ((T ⊓ A₀.val) ⊓ B₀.val) ⊓ W
  have hxQ : j (p x) ∈ Q := ⟨⟨⟨hx,hA₀⟩,hB₀⟩,hxW⟩
  obtain ⟨A,hAa,hA,hAQ⟩ := exists_isAffineOpen_mem_and_subset hxQ
  let A' : Y.affineOpens := ⟨A,hAa⟩
  let ha : A ≤ A₀.val := hAQ.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  let hb : A ≤ B₀.val := hAQ.trans (inf_le_left.trans inf_le_right)
  let hc : A ≤ W := hAQ.trans inf_le_right
  let d := Y.presheaf.map (homOfLE ha).op
  let e := Y.presheaf.map (homOfLE hb).op
  let u := d u₀
  let v := e v₀
  have hu : J.ideal A' = Ideal.span (Set.singleton u) :=
    (J.map_ideal ha).symm.trans ((congrArg (Ideal.map d.hom) hu₀).trans
      ((Ideal.map_span d.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  have hv : j.ker.ideal A' = Ideal.span (Set.singleton v) :=
    (j.ker.map_ideal hb).symm.trans ((congrArg (Ideal.map e.hom) hj₀).trans
      ((Ideal.map_span e.hom _).trans (congrArg Ideal.span Set.image_singleton)))
  obtain ⟨b,hbReg,hbI⟩ := regularPrincipal_affine_shrink j.ker B₀ A' hb v₀ hv₀.left hj₀
  have hvReg : IsRegular v := regular_of_regular_mem_principal hbReg
    ((congrArg (fun L : Ideal Γ(Y,A) => b ∈ L) hv).mp hbI)
  let B := actual_closed_affine_preimage j A'
  have hB : B.val ≤ C₀.val := by
    rw [← hW]
    exact fun y hy => hc hy
  let g := S.presheaf.map (homOfLE hB).op
  have hOwnB : (J.comap j).ideal B = p.ker.ideal B :=
    ((J.comap j).map_ideal hB).symm.trans
      ((congrArg (Ideal.map g.hom) hown).trans (p.ker.map_ideal hB))
  have hImg : (J.comap j).ideal B = Ideal.span (Set.singleton (j.app A u)) :=
    image_of_actual_principal_generator j J A' u hu
  have huImg : IsRegular (j.app A u) :=
    affine_generator_regular_of_regular_principal_atlas (J.comap j) hImage B _ hImg
  let E₀ := Ideal.quotEquivOfEq hv.symm
  let E₁ := actual_closed_affine_quotient_equiv j A'
  let E₂ := E₀.trans E₁
  have hRead : E₂ (Ideal.Quotient.mk (Ideal.span (Set.singleton v)) u) = j.app A u :=
    (congrArg E₁ (Ideal.quotEquivOfEq_mk hv.symm u)).trans
      (actual_closed_affine_quotient_equiv_apply_mk j A' u)
  have huReg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton v)) u) := by
    intro a b h
    apply E₂.injective
    apply huImg.left
    have hh := congrArg E₂ h
    simpa only [map_mul,hRead] using hh
  exact ⟨A',hAQ.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)),hA,
    u,v,hu,hv,hvReg,huReg,hOwnB⟩

end EPI.ActualClosedFlagWeightedPair
