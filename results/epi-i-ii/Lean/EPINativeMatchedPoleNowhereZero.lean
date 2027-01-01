import EPINativeAlongProjectedFibre
import EPINativeIdealLiftSquare
import EPINativeSpatialPointLineExtension
import EPINativeClosedBundleSectionKernel
import EPIChangeOfCartierTwist
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.AlgebraicGeometry.ResidueField

/-! The same matched pole-pair gives an actual section x of the literal
pole.along b with projected spatial jet zero. At R₁ its first spatial
restriction vanishes and its second does not. Dividing by the actual
point ideal, not an abstract coordinate, gives a section whose actual
residue pullbacks are nonzero at every point. No independently chosen
extension or motion. -/
namespace EPI.NativeMatchedPoleNowhereZero
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (exact_sections sections_injective)
open scoped AlgebraicGeometry
universe u

theorem actual_native_matched_pole_nowhere_zero
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    (q₀ q : Spec (.of k) ⟶ X)
    (hq₀ : q₀ ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hq : q ≫ (X ↘ Spec (.of k)) = 𝟙 _)
    (hn : q (IsLocalRing.closedPoint k) ≠ q₀ (IsLocalRing.closedPoint k))
    (M : InvertibleSheaf X) (D : X.IdealSheafData)
    (hE : (q₀.ker^3).IsEffectiveCartier)
    (eA : hE.toInvertibleSheaf.dual.obj ⊗ (q₀.ker^3).sheaf ≅ (𝟙_ X.Modules))
    (w : (eA.inv ≫ (hE.toInvertibleSheaf.dual.obj ◁ (q₀.ker^3).sheafι ≫
      (ρ_ hE.toInvertibleSheaf.dual.obj).hom)) ≫
      (pullbackPushforwardAdjunction (q₀.ker^3).subschemeι).unit.app
        hE.toInvertibleSheaf.dual.obj = 0)
    (hS : (ShortComplex.mk
      (eA.inv ≫ (hE.toInvertibleSheaf.dual.obj ◁ (q₀.ker^3).sheafι ≫
        (ρ_ hE.toInvertibleSheaf.dual.obj).hom))
      ((pullbackPushforwardAdjunction (q₀.ker^3).subschemeι).unit.app
        hE.toInvertibleSheaf.dual.obj) w).ShortExact)
    (θ : (Scheme.Modules.pullback (q₀.ker^3).subschemeι).obj M.obj ≅
      (Scheme.Modules.pullback (q₀.ker^3).subschemeι).obj hE.toInvertibleSheaf.dual.obj)
    (l : Γ(hE.toInvertibleSheaf.dual.obj,⊤)) (y : Γ(M.obj ⊗ D.sheaf,⊤))
    (hL₁ : (q.ker^1).subschemeι.pullbackSectionsLE hE.toInvertibleSheaf.dual.obj
      ⊤ ⊤ (q.ker^1).subschemeι.preimage_top.ge l = 0)
    (hL₂ : (q.ker^2).subschemeι.pullbackSectionsLE hE.toInvertibleSheaf.dual.obj
      ⊤ ⊤ (q.ker^2).subschemeι.preimage_top.ge l ≠ 0)
    (hM₁ : let i : M.obj ⊗ D.sheaf ⟶ M.obj :=
        M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
      (q.ker^1).subschemeι.pullbackSectionsLE M.obj ⊤ ⊤
        (q.ker^1).subschemeι.preimage_top.ge (i.app ⊤ y) = 0)
    (hCover : let i : M.obj ⊗ D.sheaf ⟶ M.obj :=
        M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
      ∀ z : X, z ∉ hE.toInvertibleSheaf.dual.obj.nonvanishingLocus l →
        z ≠ q (IsLocalRing.closedPoint k) → z ∈ M.obj.nonvanishingLocus (i.app ⊤ y))
    (hθ : let e := (q₀.ker^3).subschemeι
      let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
      θ.hom.app ⊤ (e.pullbackSectionsLE M.obj ⊤ ⊤ e.preimage_top.ge (i.app ⊤ y)) =
        e.pullbackSectionsLE hE.toInvertibleSheaf.dual.obj ⊤ ⊤ e.preimage_top.ge l) :
    let E := q₀.ker^3
    let e := E.subschemeι
    let L := hE.toInvertibleSheaf.dual
    let Q : X.Modules := (pushforward e).obj ((Scheme.Modules.pullback e).obj L.obj)
    let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
      ⟨L.obj,eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom),
        (pullbackPushforwardAdjunction e).unit.app L.obj,w,hS⟩
    let b : M.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app M.obj ≫
      (pushforward e).map θ.hom
    let R := pole.along b
    let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
    let j := q.ker.subschemeι
    let j₂ := (q.ker^2).subschemeι
    let W : X.Modules := R.E ⊗ q.ker.sheaf
    let inc : W ⟶ R.E := R.E ◁ q.ker.sheafι ≫ (ρ_ R.E).hom
    ∃ x : Γ(R.E,⊤),
      ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
        (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0 ∧
      (Scheme.Modules.Hom.app (X := X) (CategoryTheory.Limits.pullback.fst pole.p b) ⊤) x = l ∧
      (Scheme.Modules.Hom.app (X := X) R.p ⊤) x = i.app ⊤ y ∧
      j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x = 0 ∧
      j₂.pullbackSectionsLE R.E ⊤ ⊤ j₂.preimage_top.ge x ≠ 0 ∧
      ∃! v : Γ(W,⊤), (Scheme.Modules.Hom.app (X := X) inc ⊤) v = x ∧
        ∀ z : X, (X.fromSpecResidueField z).pullbackSections W ⊤ v ≠ 0 := by
  let f := X ↘ Spec (.of k)
  let : IsSeparated f := inferInstanceAs (IsSeparated (X ↘ Spec (.of k)))
  let : IsClosedImmersion q₀ := q₀.isClosedImmersion_of_comp_eq_id hq₀
  let : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id hq
  let E := q₀.ker^3
  let e := E.subschemeι
  let L := hE.toInvertibleSheaf.dual
  let Q : X.Modules := (pushforward e).obj ((Scheme.Modules.pullback e).obj L.obj)
  let uL : L.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app L.obj
  let a : (𝟙_ X.Modules) ⟶ L.obj := eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom)
  let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q := ⟨L.obj,a,uL,w,hS⟩
  let uM : M.obj ⟶ (pushforward e).obj ((Scheme.Modules.pullback e).obj M.obj) :=
    (pullbackPushforwardAdjunction e).unit.app M.obj
  let b : M.obj ⟶ Q := uM ≫ (pushforward e).map θ.hom
  let R := pole.along b
  let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  let m := i.app ⊤ y
  let fst : R.E ⟶ L.obj := CategoryTheory.Limits.pullback.fst pole.p b
  have hMRead : e.pullbackSectionsLE M.obj ⊤ ⊤ e.preimage_top.ge m = uM.app ⊤ m := by
    rw [e.pullbackSectionsLE_top,Scheme.Hom.pullbackSections_apply]
  have hLRead : e.pullbackSectionsLE L.obj ⊤ ⊤ e.preimage_top.ge l = uL.app ⊤ l := by
    rw [e.pullbackSectionsLE_top,Scheme.Hom.pullbackSections_apply]
  have hB : b.app ⊤ m = θ.hom.app ⊤ (uM.app ⊤ m) := by
    change (uM ≫ (pushforward e).map θ.hom).app ⊤ m = _
    have h := ConcreteCategory.congr_hom
      (Scheme.Modules.Hom.comp_app (X := X) (U := ⊤) (φ := uM)
        (ψ := (pushforward e).map θ.hom)) m
    exact h
  have hMatch : (Scheme.Modules.Hom.app (X := X) pole.p ⊤) l = b.app ⊤ (i.app ⊤ y) := by
    change uL.app ⊤ l = b.app ⊤ m
    exact hLRead.symm.trans (hθ.symm.trans
      ((congrArg (fun s : Γ((Scheme.Modules.pullback e).obj M.obj,⊤) =>
        θ.hom.app ⊤ s) hMRead).trans hB.symm))
  obtain ⟨x,⟨hxJet,hxL,hxM⟩,_⟩ :=
    ((EPI.NativeAlongProjectedFibre.actual_native_along_projected_fibre k pole M b D).2 l y).mp hMatch
  let J := q.ker
  let H := q.ker^2
  let j := J.subschemeι
  let j₂ := H.subschemeι
  let z := q (IsLocalRing.closedPoint k)
  let F := Scheme.Modules.pullback j
  have hL₁' : j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge l = 0 := by
    exact (congrArg (fun I : X.IdealSheafData =>
      I.subschemeι.pullbackSectionsLE L.obj ⊤ ⊤ I.subschemeι.preimage_top.ge l = 0)
      (pow_one q.ker)).mp hL₁
  have hM₁' : j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge m = 0 := by
    exact (congrArg (fun I : X.IdealSheafData =>
      I.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤ I.subschemeι.preimage_top.ge m = 0)
      (pow_one q.ker)).mp hM₁
  have supportPoint (v : Spec (.of k) ⟶ X) [IsClosedImmersion v]
      (n : ℕ) (hn : n ≠ 0) :
      ((v.ker^n).support : Set X) = {v (IsLocalRing.closedPoint k)} := by
    have hRange : Set.range v = ({v (IsLocalRing.closedPoint k)} : Set X) :=
      Set.range_eq_singleton (fun t => congrArg v (Subsingleton.elim t (IsLocalRing.closedPoint k)))
    have hClosed : IsClosed ({v (IsLocalRing.closedPoint k)} : Set X) :=
      hRange ▸ v.isClosedEmbedding.isClosed_range
    rw [support_pow _ n hn,Scheme.Hom.support_ker,hRange,hClosed.closure_eq]
  have hES : (E.support : Set X) = {q₀ (IsLocalRing.closedPoint k)} := supportPoint q₀ 3 (by decide)
  have hJS : (J.support : Set X) = {z} := by simpa only [pow_one] using supportPoint q 1 (by decide)
  have hSup : E ⊔ J = ⊤ := by
    rw [sup_eq_top_iff_disjoint_support,disjoint_iff]
    apply bot_unique
    intro t ht
    have h₁ : t ∈ (E.support : Set X) := ht.1
    have h₂ : t ∈ (J.support : Set X) := ht.2
    rw [hES,Set.mem_singleton_iff] at h₁
    rw [hJS,Set.mem_singleton_iff] at h₂
    exact (hn (h₂.symm.trans h₁)).elim
  have hJbot : J.comap j = ⊥ := (J.le_ker_iff_comap_eq_bot j).mp J.ker_subschemeι.ge
  have hEJ : E.comap j = ⊤ := by
    have h := congrArg (fun I : X.IdealSheafData => I.comap j) hSup
    simpa only [comap_sup,hJbot,sup_bot_eq,comap_top] using h
  let C : J.subscheme.IdealSheafData := ⊤
  let N : J.subscheme.Modules := F.obj L.obj
  let aE : L.obj ⊗ E.sheaf ⟶ L.obj := L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom
  obtain ⟨g,hg⟩ := EPI.Incidence.Coble.Hartogs.twist_iso j
    (H := E) (C := C) (N := N) (M := L.obj)
    (Iso.refl N) hEJ hE (isEffectiveCartier_top J.subscheme)
  let : IsIso (EPI.Incidence.Coble.Hartogs.includeIdeal N C) := by
    change IsIso (N ◁ C.sheafι ≫ (ρ_ N).hom)
    let : IsIso C.sheafι := inferInstanceAs (IsIso (⊤ : J.subscheme.IdealSheafData).sheafι)
    let : IsIso (N ◁ C.sheafι) := by
      let eTop : C.sheaf ≅ (𝟙_ J.subscheme.Modules) := asIso C.sheafι
      let G : J.subscheme.Modules ⥤ J.subscheme.Modules := tensorLeft N
      let eN : N ⊗ C.sheaf ≅ N ⊗ (𝟙_ J.subscheme.Modules) := G.mapIso eTop
      exact eN.isIso_hom
    infer_instance
  let : IsIso (g.hom ≫ F.map aE) := by
    change IsIso (g.hom ≫ (Scheme.Modules.pullback j).map
      (EPI.Incidence.Coble.Hartogs.includeIdeal L.obj E))
    rw [hg]
    infer_instance
  let : IsIso (F.map aE) := IsIso.of_isIso_comp_left g.hom (F.map aE)
  let : IsIso (F.map pole.i) := by
    change IsIso (F.map (eA.inv ≫ aE))
    rw [F.map_comp]
    infer_instance
  let S : ShortComplex X.Modules := R.sc
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₁ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit X
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X S.X₃ := M.property
  obtain ⟨⟨spl⟩,_,_⟩ :=
    EPI.NativeSpatialPointLineExtension.actual_native_spatial_point_power_line_extension_split
      k q 1 (by decide) S R.short
  let : F.PreservesZeroMorphisms := inferInstanceAs ((Scheme.Modules.pullback j).PreservesZeroMorphisms)
  have hShort : (S.map F).ShortExact := by
    exact (congrArg (fun I : X.IdealSheafData =>
      (S.map (Scheme.Modules.pullback I.subschemeι)).ShortExact)
      (pow_one q.ker)).mp spl.shortExact
  have hExact : Function.Exact ⇑((F.map R.i).app ⊤) ⇑((F.map R.p).app ⊤) :=
    exact_sections hShort
  let xj := j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x
  have hM : (F.map R.p).app ⊤ xj = 0 :=
    (j.pullbackSectionsLE_naturality R.E ⊤ ⊤ j.preimage_top.ge R.p x).trans
      ((congrArg (fun t : Γ(M.obj,⊤) =>
        j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge t) hxM).trans hM₁')
  obtain ⟨c,hc⟩ := (hExact xj).mp hM
  have hL' : (F.map fst).app ⊤ xj = 0 :=
    (j.pullbackSectionsLE_naturality R.E ⊤ ⊤ j.preimage_top.ge fst x).trans
      ((congrArg (fun t : Γ(L.obj,⊤) =>
        j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge t) hxL).trans hL₁')
  have hComp : F.map R.i ≫ F.map fst = F.map pole.i :=
    (F.map_comp R.i fst).symm.trans (congrArg F.map (pole.into_fst b))
  have hComp' : (F.map fst).app ⊤ ((F.map R.i).app ⊤ c) = (F.map pole.i).app ⊤ c := by
    have h := congrArg (fun u : F.obj S.X₁ ⟶ F.obj L.obj =>
      Scheme.Modules.Hom.app (X := J.subscheme) u ⊤ c) hComp
    have hRead := ConcreteCategory.congr_hom
      (Scheme.Modules.Hom.comp_app (X := J.subscheme) (U := ⊤)
        (φ := F.map R.i) (ψ := F.map fst)) c
    exact hRead.symm.trans h
  have hCzero : (F.map pole.i).app ⊤ c = 0 :=
    hComp'.symm.trans ((congrArg (fun t : Γ(F.obj R.E,⊤) =>
      (F.map fst).app ⊤ t) hc).trans hL')
  have hc0 : c = 0 := (ConcreteCategory.bijective_of_isIso ((F.map pole.i).app ⊤)).injective
    (hCzero.trans (map_zero (ConcreteCategory.hom ((F.map pole.i).app ⊤))).symm)
  have hx1 : xj = 0 := hc.symm.trans
    ((congrArg (fun t : Γ(F.obj S.X₁,⊤) => (F.map R.i).app ⊤ t) hc0).trans
      (map_zero (ConcreteCategory.hom ((F.map R.i).app ⊤))))
  have hx2 : j₂.pullbackSectionsLE R.E ⊤ ⊤ j₂.preimage_top.ge x ≠ 0 := by
    intro h
    have hnat := j₂.pullbackSectionsLE_naturality R.E ⊤ ⊤ j₂.preimage_top.ge fst x
    have hL' := hnat.trans (congrArg (fun t : Γ(L.obj,⊤) =>
      j₂.pullbackSectionsLE L.obj ⊤ ⊤ j₂.preimage_top.ge t) hxL)
    exact hL₂ (hL'.symm.trans ((congrArg
      (fun t : Γ((Scheme.Modules.pullback j₂).obj R.E,⊤) =>
        ((Scheme.Modules.pullback j₂).map fst).app ⊤ t) h).trans
          (map_zero (ConcreteCategory.hom (((Scheme.Modules.pullback j₂).map fst).app ⊤)))))
  have hJ : J.IsEffectiveCartier :=
    (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (s := q) (f := f) (hs := hq)).isEffectiveCartier
  have hU : Scheme.Modules.isFiniteLocallyFree X (SheafOfModules.unit X.ringCatSheaf) :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_unit
  let M₀ := (InvertibleSheaf.toFiniteLocallyFree X).obj M
  have hV : Scheme.Modules.isFiniteLocallyFree X R.E :=
    (Scheme.Modules.isFiniteLocallyFree X).prop_X₂_of_shortExact R.short hU M₀.property
  let V : FiniteLocallyFreeSheaf X := ⟨R.E,hV⟩
  let : R.E.IsLocallyFree := hV.1
  let : R.E.IsFiniteType := by
    let G : _root_.SheafOfModules X.ringCatSheaf := R.E
    let : G.IsFinitePresentation := hV.2
    exact inferInstanceAs G.IsFiniteType
  let W : X.Modules := R.E ⊗ J.sheaf
  let inc : W ⟶ R.E := R.E ◁ J.sheafι ≫ (ρ_ R.E).hom
  obtain ⟨v,hv,hvUnique⟩ :=
    (EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel J V x).mp hx1
  have hv1 : j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge v ≠ 0 := by
    exact fun h => hx2 (EPI.NativeProjectedClosedJet.idealLift_square J H
      (by simp only [J,H,pow_two]) hJ R.E hV x v hv h)
  have hAway (u : X) (hne : u ≠ z) :
      (X.fromSpecResidueField u).pullbackSections W ⊤ v ≠ 0 := by
    let g := X.fromSpecResidueField u
    let Z := Spec (X.residueField u)
    let htop : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ (⊤ : X.Opens) :=
      g.preimage_top.ge
    intro hz
    have hz' : g.pullbackSectionsLE W ⊤ ⊤ htop v = 0 := by
      rw [g.pullbackSectionsLE_top]
      exact hz
    have hx' : g.pullbackSectionsLE R.E ⊤ ⊤ htop x = 0 := by
      have hnat := g.pullbackSectionsLE_naturality W ⊤ ⊤ htop inc v
      exact ((congrArg (fun a : Γ(R.E,⊤) =>
        g.pullbackSectionsLE R.E ⊤ ⊤ htop a) hv).symm.trans hnat.symm).trans
          ((congrArg (fun a : Γ((Scheme.Modules.pullback g).obj W,⊤) =>
            ((Scheme.Modules.pullback g).map inc).app ⊤ a) hz').trans
            (map_zero (ConcreteCategory.hom (((Scheme.Modules.pullback g).map inc).app ⊤))))
    have hL'' : g.pullbackSectionsLE L.obj ⊤ ⊤ htop l = 0 := by
      have hnat := g.pullbackSectionsLE_naturality R.E ⊤ ⊤ htop fst x
      exact ((congrArg (fun a : Γ(L.obj,⊤) =>
        g.pullbackSectionsLE L.obj ⊤ ⊤ htop a) hxL).symm.trans hnat.symm).trans
          ((congrArg (fun a : Γ((Scheme.Modules.pullback g).obj R.E,⊤) =>
            ((Scheme.Modules.pullback g).map fst).app ⊤ a) hx').trans
            (map_zero (ConcreteCategory.hom (((Scheme.Modules.pullback g).map fst).app ⊤))))
    have hM'' : g.pullbackSectionsLE M.obj ⊤ ⊤ htop m = 0 := by
      have hnat := g.pullbackSectionsLE_naturality R.E ⊤ ⊤ htop R.p x
      exact ((congrArg (fun a : Γ(M.obj,⊤) =>
        g.pullbackSectionsLE M.obj ⊤ ⊤ htop a) hxM).symm.trans hnat.symm).trans
          ((congrArg (fun a : Γ((Scheme.Modules.pullback g).obj R.E,⊤) =>
            ((Scheme.Modules.pullback g).map R.p).app ⊤ a) hx').trans
            (map_zero (ConcreteCategory.hom (((Scheme.Modules.pullback g).map R.p).app ⊤))))
    have hOff : u ∉ L.obj.nonvanishingLocus l := fun hu =>
      ((Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero
        (M := L.obj) (x := u) l (Opens.mem_top u)).mp hu) hL''
    exact ((Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero
      (M := M.obj) (x := u) m (Opens.mem_top u)).mp (hCover u hOff hne)) hM''
  have hAt : (X.fromSpecResidueField z).pullbackSections W ⊤ v ≠ 0 := by
    intro hz
    let g := X.fromSpecResidueField z
    let d : Spec (.of k) ⟶ Spec (X.residueField z) :=
      Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo q))
    have hd : d ≫ g = q := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k X q
    have hNat := g.pullbackSections_comp_of_eq W d hd v
    let eQ := ((Scheme.Modules.pullbackCongr hd).symm.app W) ≪≫
      ((Scheme.Modules.pullbackComp d g).symm.app W)
    have hz' : d.pullbackSections ((Scheme.Modules.pullback g).obj W) ⊤
        (g.pullbackSections W ⊤ v) = 0 :=
      (congrArg (d.pullbackSections ((Scheme.Modules.pullback g).obj W) ⊤) hz).trans
        (map_zero _)
    have hEq : eQ.hom.app ⊤ (q.pullbackSections W ⊤ v) = 0 := by
      refine (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app (X := Spec (.of k))
        (U := ⊤) (φ := (Scheme.Modules.pullbackCongr hd).inv.app W)
        (ψ := (Scheme.Modules.pullbackComp d g).inv.app W)) _).trans ?_
      exact hNat.trans hz'
    have hq0 : q.pullbackSections W ⊤ v = 0 :=
      (ConcreteCategory.bijective_of_isIso (eQ.hom.app ⊤)).injective
        (hEq.trans (map_zero (ConcreteCategory.hom (eQ.hom.app ⊤))).symm)
    let a₀ : Spec (.of k) ⟶ J.subscheme := q.toImage
    have ha : a₀ ≫ j = q := q.toImage_imageι
    let : IsIso a₀ := inferInstanceAs (IsIso q.toImage)
    have hRange : (⊤ : J.subscheme.Opens) ≤ a₀.opensRange := by
      simp only [Scheme.Hom.opensRange_of_isIso,le_rfl]
    have hinj : Function.Injective (a₀.pullbackSections (F.obj W) ⊤) :=
      (a₀.bijective_pullbackSections_of_le_opensRange (F.obj W) ⊤ hRange).injective
    have hnat := j.pullbackSections_comp_of_eq W a₀ ha v
    have hzero : a₀.pullbackSections (F.obj W) ⊤ (j.pullbackSections W ⊤ v) = 0 := by
      rw [← hnat,hq0]
      exact (congrArg (fun a => ((Scheme.Modules.pullbackComp a₀ j).inv.app W).app ⊤ a)
        (_root_.map_zero (((Scheme.Modules.pullbackCongr ha).inv.app W).app ⊤).hom)).trans
        (_root_.map_zero (((Scheme.Modules.pullbackComp a₀ j).inv.app W).app ⊤).hom)
    have hzero' : j.pullbackSections W ⊤ v = 0 :=
      hinj (hzero.trans (map_zero _).symm)
    exact hv1 (by rw [j.pullbackSectionsLE_top]; exact hzero')
  refine ⟨x,hxJet,hxL,hxM,hx1,hx2,v,⟨hv,?_⟩,?_⟩
  · intro u
    by_cases h : u = z
    · exact h.symm ▸ hAt
    · exact hAway u h
  · intro u hu
    exact hvUnique u hu.1

end
end EPI.NativeMatchedPoleNowhereZero
