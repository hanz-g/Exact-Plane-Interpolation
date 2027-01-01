import EPIPaperICobleSecondNativeExceptionalIdealPowerSheaf

/-! The actual image of the restricted exceptional-power inclusion on
every open of its native affine chart. This is the input to the
canonical restriction of the actual module; not pullback of an image
ideal along a closed immersion. -/
noncomputable section

namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory Opposite BiranII
open scoped AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (I : Ideal A) (t : actualReesIndex I)

instance nativeAmbientChart_isOpenImmersion : IsOpenImmersion (ambientNativeChartArrow I t) := by
  change IsOpenImmersion (Proj.awayι (reesAlgebra.grade I) (actualReesMonomial I t)
    (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.zero_lt_one)
  infer_instance

/-- A regular function on an actual image open is in this exceptional
power exactly when its canonical readback is in the inverse ideal. -/
theorem nativeExceptionalPower_chart_sections_mem_iff (n : ℕ)
    (V : (Spec (CommRingCat.of (actualReesChart I t))).Opens)
    (s : Γ(Proj (reesAlgebra.grade I), ambientNativeChartArrow I t ''ᵁ V)) :
    ((ambientNativeChartArrow I t).appIso V).hom s ∈
      ((nativeExceptionalIdealSheaf I ^ n).comap (ambientNativeChartArrow I t)).sections V ↔
        s ∈ (nativeExceptionalIdealSheaf I ^ n).sections (ambientNativeChartArrow I t ''ᵁ V) := by
  let X := Spec (CommRingCat.of (actualReesChart I t))
  let Y := Proj (reesAlgebra.grade I)
  let j : X ⟶ Y := ambientNativeChartArrow I t
  let _ : IsOpenImmersion j := nativeAmbientChart_isOpenImmersion I t
  let J := nativeExceptionalIdealSheaf I ^ n
  let D := J.comap j
  have ha (W : X.affineOpens) (r : Γ(Y, j ''ᵁ W.val)) :
      (j.appIso W.val).hom r ∈ D.ideal W ↔
        r ∈ J.ideal ⟨j ''ᵁ W.val, W.property.image_of_isOpenImmersion j⟩ := by
    let Wb : Y.affineOpens := ⟨j ''ᵁ W.val, W.property.image_of_isOpenImmersion j⟩
    let L : Ideal Γ(Y, j ''ᵁ W.val) := J.ideal Wb
    have hD : D.ideal W = L.comap (j.appIso W.val).inv.hom :=
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J j W
    have hi : ((j.appIso W.val).inv ((j.appIso W.val).hom r) ∈ L) ↔ r ∈ L :=
      Iff.of_eq (congrArg (fun y : Γ(Y, j ''ᵁ W.val) => y ∈ L)
        ((j.appIso W.val).hom_inv_id_apply r))
    exact (Iff.of_eq (congrArg (fun K : Ideal Γ(X,W.val) =>
      (j.appIso W.val).hom r ∈ K) hD)).trans hi
  have hnat (W : X.Opens) (i : W ⟶ V) :
      X.presheaf.map i.op ((j.appIso V).hom s) =
        (j.appIso W).hom (Y.presheaf.map (j.opensFunctor.map i).op s) :=
    (ConcreteCategory.congr_hom (j.appIso_hom_naturality i.op) s).symm
  change (j.appIso V).hom s ∈ D.sections V ↔ s ∈ J.sections (j ''ᵁ V)
  constructor
  · intro hs
    apply J.mem_sections_of_forall_exists
    intro y hy
    change y ∈ j '' (V : Set X) at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hx
    let i : W ⟶ V := homOfLE hWV
    let Wa : X.affineOpens := ⟨W, hW⟩
    let Wb : Y.affineOpens := ⟨j ''ᵁ W, hW.image_of_isOpenImmersion j⟩
    refine ⟨Wb.val, j.opensFunctor.map i, ⟨x, hxW, rfl⟩, ?_⟩
    have h : (j.appIso W).hom (Y.presheaf.map (j.opensFunctor.map i).op s) ∈ D.ideal Wa :=
      (hnat W i) ▸ D.map_mem_ideal hs Wa i
    have h' : Y.presheaf.map (j.opensFunctor.map i).op s ∈ J.ideal Wb :=
      (ha Wa _).mp h
    exact (J.sections_eq_ideal Wb).symm ▸ h'
  · intro hs
    apply Scheme.IdealSheafData.mem_sections_of_forall_affineOpens
    intro W i
    let Wb : Y.affineOpens := ⟨j ''ᵁ W.val, W.property.image_of_isOpenImmersion j⟩
    have h : Y.presheaf.map (j.opensFunctor.map i).op s ∈ J.ideal Wb :=
      J.map_mem_ideal hs Wb (j.opensFunctor.map i)
    exact (hnat W.val i).symm ▸ (ha W _).mpr h

end EPIPaperI.CobleSecondBlowupChart
