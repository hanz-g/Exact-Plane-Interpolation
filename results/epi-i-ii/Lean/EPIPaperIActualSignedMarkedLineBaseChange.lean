import EPIPaperIActualSignedMarkedLineGlobalSections
import EPIPaperICommonLiftMarkedFibre
import EPIChangeOfCartierTwist

/-! Signed insertion commutes with the actual marked coefficient
specialization. The next line isomorphism is characterized by cancelling
the same original exceptional ideal, using the actual Cartier twist
pullback comparison. This does not require an arbitrary isomorphism
between the signed classes. -/
namespace EPI.Incidence.Coble.Hartogs
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter BlowBase
open TwoWeights.Lift (MarkedFibre)
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

theorem actual_includeIdeal_line_naturality {X : Scheme.{u}} {P Q : X.Modules}
    (I : X.IdealSheafData) (g : P ⟶ Q) :
    includeIdeal P I ≫ g = (g ▷ I.sheaf) ≫ includeIdeal Q I := by
  let U : X.Modules := 𝟙_ X.Modules
  let f : I.sheaf ⟶ U := I.sheafι
  have h : (P ◁ f) ≫ (g ▷ U) = (g ▷ I.sheaf) ≫ (Q ◁ f) :=
    whisker_exchange g f
  have h' := congrArg (fun φ : P ⊗ I.sheaf ⟶ Q ⊗ U => φ ≫ (ρ_ Q).hom) h
  simp only [includeIdeal, Category.assoc]
  rw [← rightUnitor_naturality g]
  simpa only [Category.assoc] using h'

variable {R : Type u} [CommRing R] {K : Type u} [Field K]
variable {b : Ten → R × R} {v : Ten → K × K}

theorem actual_signed_marked_append_change (S : MarkedFibre v b)
    (L : InvertibleSheaf (Surface (coordinates b)))
    (N : InvertibleSheaf (Surface (coordinates v)))
    (e : N.obj ≅ (Scheme.Modules.pullback S.g).obj L.obj) (j : Ten) :
    ∃ u : (actualAppendFixedLine (separate S.distinct) N j).obj ≅
        (Scheme.Modules.pullback S.g).obj (actualAppendFixedLine S.sep L j).obj,
      actualAppendFixedLineInsertion (separate S.distinct) N j ≫ u.hom =
        e.hom ≫ (Scheme.Modules.pullback S.g).map (actualAppendFixedLineInsertion S.sep L j) := by
  let X := Surface (coordinates v)
  let Y := Surface (coordinates b)
  let F : Y.Modules ⥤ X.Modules := Scheme.Modules.pullback S.g
  let I := ExceptionalWeight.point (coordinates b) j
  let J := ExceptionalWeight.point (coordinates v) j
  let P := (actualAppendFixedLine (separate S.distinct) N j).obj
  let Q := (actualAppendFixedLine S.sep L j).obj
  let cP : P ⊗ J.sheaf ≅ N.obj := actualFixedLineCancellation (separate S.distinct) N j
  let cQ : Q ⊗ I.sheaf ≅ L.obj := actualFixedLineCancellation S.sep L j
  have hI : I.IsEffectiveCartier := (ExceptionalWeight.one_component S.sep j).isEffectiveCartier
  have hJ : J.IsEffectiveCartier :=
    (ExceptionalWeight.one_component (separate S.distinct) j).isEffectiveCartier
  have hIJ : I.comap S.g = J :=
    ExceptionalWeight.point_change S.σ S.g S.plane.symm S.centres j
  obtain ⟨w,hw₀⟩ := twist_iso S.g (H:=I) (C:=J) (M:=Q) (N:=F.obj Q)
    (Iso.refl _) hIJ hI hJ
  have hw : w.hom ≫ F.map (includeIdeal Q I) = includeIdeal (F.obj Q) J := by
    simpa only [Iso.refl_hom, Category.comp_id] using hw₀
  let G : X.Modules ⥤ X.Modules := tensorRight J.sheaf
  let _ : G.IsEquivalence := by
    change (tensorRight (actualFixedExceptionalBundle (separate S.distinct) j).obj).IsEquivalence
    rw [← InvertibleSheaf.tensorRightDualEquivalence_inverse
      (actualFixedExceptionalBundle (separate S.distinct) j)]
    infer_instance
  let k : G.obj P ≅ G.obj (F.obj Q) := cP ≪≫ e ≪≫ (F.mapIso cQ).symm ≪≫ w.symm
  let u : P ≅ F.obj Q := G.preimageIso k
  have hu : G.map u.hom = k.hom := G.map_preimage k.hom
  have hk : k.hom = cP.hom ≫ e.hom ≫ F.map cQ.inv ≫ w.inv := by
    simp only [k,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_inv]
  refine ⟨u,?_⟩
  change (cP.inv ≫ includeIdeal P J) ≫ u.hom =
    e.hom ≫ F.map (cQ.inv ≫ includeIdeal Q I)
  rw [Category.assoc, actual_includeIdeal_line_naturality J u.hom]
  change cP.inv ≫ G.map u.hom ≫ includeIdeal (F.obj Q) J = _
  rw [hu,hk,← hw]
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Functor.map_comp]

theorem actual_signed_marked_list_change (S : MarkedFibre v b) (l : List Ten)
    (L : InvertibleSheaf (Surface (coordinates b)))
    (N : InvertibleSheaf (Surface (coordinates v)))
    (e : N.obj ≅ (Scheme.Modules.pullback S.g).obj L.obj) :
    ∃ u : (actualFixedLineList (separate S.distinct) l N).obj ≅
        (Scheme.Modules.pullback S.g).obj (actualFixedLineList S.sep l L).obj,
      actualFixedLineListInsertion (separate S.distinct) l N ≫ u.hom =
        e.hom ≫ (Scheme.Modules.pullback S.g).map (actualFixedLineListInsertion S.sep l L) := by
  induction l generalizing L N with
  | nil =>
    refine ⟨e,?_⟩
    let F : (Surface (coordinates b)).Modules ⥤ (Surface (coordinates v)).Modules :=
      Scheme.Modules.pullback S.g
    have hId : F.map (𝟙 L.obj) = 𝟙 (F.obj L.obj) := F.map_id L.obj
    change (𝟙 N.obj) ≫ e.hom = e.hom ≫ F.map (𝟙 L.obj)
    rw [Category.id_comp,hId,Category.comp_id]
  | cons j l ih =>
    obtain ⟨v',hv'⟩ := actual_signed_marked_append_change S L N e j
    let L' := actualAppendFixedLine S.sep L j
    let N' := actualAppendFixedLine (separate S.distinct) N j
    obtain ⟨u,hu⟩ := ih L' N' v'
    refine ⟨u,?_⟩
    let f : N.obj ⟶ N'.obj := actualAppendFixedLineInsertion (separate S.distinct) N j
    let g : N'.obj ⟶ (actualFixedLineList (separate S.distinct) l N').obj :=
      actualFixedLineListInsertion (separate S.distinct) l N'
    let f' : L.obj ⟶ L'.obj := actualAppendFixedLineInsertion S.sep L j
    let g' : L'.obj ⟶ (actualFixedLineList S.sep l L').obj := actualFixedLineListInsertion S.sep l L'
    let F := Scheme.Modules.pullback S.g
    change f ≫ v'.hom = e.hom ≫ F.map f' at hv'
    change g ≫ u.hom = v'.hom ≫ F.map g' at hu
    change (f ≫ g) ≫ u.hom = e.hom ≫ F.map (f' ≫ g')
    rw [Category.assoc,hu,← Category.assoc,hv',Category.assoc,← Functor.map_comp]

theorem actual_signed_marked_line_change (S : MarkedFibre v b) (a : Div) :
    ∃ u : (actualSignedMarkedLine (separate S.distinct) a).obj ≅
        (Scheme.Modules.pullback S.g).obj (actualSignedMarkedLine S.sep a).obj,
      actualSignedMarkedLineInsertion (separate S.distinct) a ≫ u.hom =
        (S.line a).hom ≫ (Scheme.Modules.pullback S.g).map (actualSignedMarkedLineInsertion S.sep a) :=
  actual_signed_marked_list_change S (actualNegativeRoster a)
    (markedLine S.sep a) (markedLine (separate S.distinct) a) (S.line a)

attribute [local instance] Hartogs.over

theorem actual_signed_marked_line_change_on_sections (S : MarkedFibre v b) (a : Div) :
    ∃ u : (actualSignedMarkedLine (separate S.distinct) a).obj ≅
        (Scheme.Modules.pullback S.g).obj (actualSignedMarkedLine S.sep a).obj,
      ∀ s : Γ(strict b a,⊤),
        u.hom.app ⊤ ((actualSignedMarkedLineInsertion (separate S.distinct) a).app ⊤
          ((S.line a).inv.app ⊤ (pullTop S.g (strict b a) s))) =
        pullTop S.g (actualSignedMarkedLine S.sep a).obj ((actualSignedMarkedLineInsertion S.sep a).app ⊤ s) := by
  obtain ⟨u,hu⟩ := actual_signed_marked_line_change S a
  refine ⟨u,fun s => ?_⟩
  let y : Γ((Scheme.Modules.pullback S.g).obj (strict b a),⊤) := pullTop S.g (strict b a) s
  let x : Γ(strict v a,⊤) := (S.line a).inv.app ⊤ y
  have h := congrArg (fun f : strict v a ⟶
    (Scheme.Modules.pullback S.g).obj (actualSignedMarkedLine S.sep a).obj => f.app ⊤ x) hu
  have hxy : (S.line a).hom.app ⊤ x = y :=
    congrArg (fun f : (Scheme.Modules.pullback S.g).obj (strict b a) ⟶
      (Scheme.Modules.pullback S.g).obj (strict b a) => f.app ⊤ y)
      (S.line a).inv_hom_id
  let f : (Scheme.Modules.pullback S.g).obj (strict b a) ⟶
      (Scheme.Modules.pullback S.g).obj (actualSignedMarkedLine S.sep a).obj :=
    (Scheme.Modules.pullback S.g).map (actualSignedMarkedLineInsertion S.sep a)
  have h₁ : u.hom.app ⊤ ((actualSignedMarkedLineInsertion (separate S.distinct) a).app ⊤ x) =
      f.app ⊤ ((S.line a).hom.app ⊤ x) := h
  have h₂ : f.app ⊤ ((S.line a).hom.app ⊤ x) = f.app ⊤ y :=
    congrArg (f.app ⊤) hxy
  have h₃ : f.app ⊤ y =
      pullTop S.g (actualSignedMarkedLine S.sep a).obj
        ((actualSignedMarkedLineInsertion S.sep a).app ⊤ s) :=
    S.g.pullbackSections_naturality _ _ (actualSignedMarkedLineInsertion S.sep a) s
  exact Eq.trans h₁ (Eq.trans h₂ h₃)

theorem actual_signed_marked_line_change_inverse_sections (S : MarkedFibre v b) (a : Div) :
    ∃ u : (actualSignedMarkedLine (separate S.distinct) a).obj ≅
        (Scheme.Modules.pullback S.g).obj (actualSignedMarkedLine S.sep a).obj,
      ∀ s : Γ((actualSignedMarkedLine S.sep a).obj,⊤),
        (actualSignedMarkedInsertionEquiv (separate S.distinct) a).symm
          (u.inv.app ⊤ (pullTop S.g (actualSignedMarkedLine S.sep a).obj s)) =
        (S.line a).inv.app ⊤ (pullTop S.g (strict b a)
          ((actualSignedMarkedInsertionEquiv S.sep a).symm s)) := by
  obtain ⟨u,hu⟩ := actual_signed_marked_line_change_on_sections S a
  refine ⟨u,fun s => ?_⟩
  let t := (actualSignedMarkedInsertionEquiv S.sep a).symm s
  have h := hu t
  have ht : (actualSignedMarkedLineInsertion S.sep a).app ⊤ t = s :=
    (actualSignedMarkedInsertionEquiv S.sep a).apply_symm_apply s
  rw [ht] at h
  apply (actualSignedMarkedInsertionEquiv (separate S.distinct) a).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (ConcreteCategory.bijective_of_isIso (u.hom.app ⊤)).injective
  let y : Γ((Scheme.Modules.pullback S.g).obj (actualSignedMarkedLine S.sep a).obj,⊤) :=
    pullTop S.g (actualSignedMarkedLine S.sep a).obj s
  have hxy : u.hom.app ⊤ (u.inv.app ⊤ y) = y :=
    congrArg (fun f : (Scheme.Modules.pullback S.g).obj (actualSignedMarkedLine S.sep a).obj ⟶
      (Scheme.Modules.pullback S.g).obj (actualSignedMarkedLine S.sep a).obj => f.app ⊤ y)
      u.inv_hom_id
  exact hxy.trans h.symm

end
end EPI.Incidence.Coble.Hartogs
