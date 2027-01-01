import EPINativeCartierPoleBoundary
import EPINativeDisjointCartierJet
import EPIExtensionRow
/-! The actual pole row for a specified full thick restriction isomorphism θ.
The prior existential proof chose θ arbitrarily on the affine fat point;
this stronger form preserves the actual θ chosen to match global generators.
The native obstruction remains onto for this choice. -/

namespace EPI.NativeAuxiliaryPolePresentationForIso
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyδ cohomologyδBaseLinear
  cohomologyδBaseLinear_apply cohomologyδ_naturality coe_cohomologyMapBaseLinear cohomologyMap)
open scoped AlgebraicGeometry
universe u

theorem actual_native_genus_two_auxiliary_pole_presentation_for_iso
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (M : InvertibleSheaf X) (hm : M.eulerDegree k = 9)
    (q : Spec (.of k) ⟶ X)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hE : (q.ker^3).IsEffectiveCartier)
    (hd : hD.toInvertibleSheaf.eulerDegree k = -3)
    (he : hE.toInvertibleSheaf.eulerDegree k = -3)
    (hDisj : D.comap (q.ker^3 : X.IdealSheafData).subschemeι = ⊤)
    (θ : (Scheme.Modules.pullback (q.ker^3).subschemeι).obj M.obj ≅
      (Scheme.Modules.pullback (q.ker^3).subschemeι).obj hE.toInvertibleSheaf.dual.obj) :
    let E := q.ker^3
    let j := E.subschemeι
    let F := Scheme.Modules.pullback j
    let L := hE.toInvertibleSheaf.dual
    let Q : X.Modules := (pushforward j).obj (F.obj L.obj)
    let uL : L.obj ⟶ Q := (pullbackPushforwardAdjunction j).unit.app L.obj
    let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
    ∃ (eA : L.obj ⊗ E.sheaf ≅ (𝟙_ X.Modules))
      (w : (eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom)) ≫ uL = 0)
      (hS : (ShortComplex.mk (eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom)) uL w).ShortExact),
      let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
        ⟨L.obj, eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom), uL, w, hS⟩
      let b : M.obj ⟶ Q := (pullbackPushforwardAdjunction j).unit.app M.obj ≫
        (pushforward j).map θ.hom
      let R := pole.along b
      Function.Surjective (fun y : Γ(M.obj ⊗ D.sheaf,⊤) => b.app ⊤ (i.app ⊤ y)) ∧
      Function.Surjective
        ((cohomologyδBaseLinear k X R.short 0 1 rfl).comp
          ((cohomologyMapBaseLinear k X i 0).comp
            (cohomologyZeroBaseLinearEquiv k X (M.obj ⊗ D.sheaf)).symm.toLinearMap)) := by
  let E := q.ker^3
  let j := E.subschemeι
  let F := Scheme.Modules.pullback j
  let L := hE.toInvertibleSheaf.dual
  let Q : X.Modules := (pushforward j).obj (F.obj L.obj)
  let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  obtain ⟨eA,w,hS,_,_,hδ⟩ :=
    EPI.NativeCartierPoleBoundary.actual_native_genus_two_cartier_pole_boundary k hg E hE he
  let uL : L.obj ⟶ Q := (pullbackPushforwardAdjunction j).unit.app L.obj
  let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
    ⟨L.obj, eA.inv ≫ (L.obj ◁ E.sheafι ≫ (ρ_ L.obj).hom), uL, w, hS⟩
  have hPole : Function.Surjective (cohomologyδ pole.short 0 1 rfl) := hδ
  obtain ⟨_,_,hEval⟩ :=
    EPI.NativeDisjointCartierJet.actual_native_genus_two_disjoint_cartier_jet k hg M hm D E
      hD hE hd he hDisj
  let uM : M.obj ⟶ (pushforward j).obj (F.obj M.obj) :=
    (pullbackPushforwardAdjunction j).unit.app M.obj
  let b : M.obj ⟶ Q := uM ≫ (pushforward j).map θ.hom
  have hPush : Function.Surjective (((pushforward j).map θ.hom).app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (((pushforward j).map θ.hom).app ⊤)).surjective
  have hUnit : Function.Surjective (fun y : Γ(M.obj ⊗ D.sheaf,⊤) => uM.app ⊤ (i.app ⊤ y)) := by
    intro z
    obtain ⟨y,hy⟩ := hEval z
    refine ⟨y,?_⟩
    change j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge (i.app ⊤ y) = z at hy
    rw [j.pullbackSectionsLE_top,Scheme.Hom.pullbackSections_apply] at hy
    exact hy
  have hBEval : Function.Surjective (fun y : Γ(M.obj ⊗ D.sheaf,⊤) => b.app ⊤ (i.app ⊤ y)) := by
    intro z
    obtain ⟨v,hv⟩ := hPush z
    obtain ⟨y,hy⟩ := hUnit v
    refine ⟨y,?_⟩
    change (uM ≫ (pushforward j).map θ.hom).app ⊤ (i.app ⊤ y) = z
    rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
    change uM.app ⊤ (i.app ⊤ y) = v at hy
    exact (congrArg (fun u : Γ((pushforward j).obj (F.obj M.obj),⊤) =>
      ((pushforward j).map θ.hom).app ⊤ u) hy).trans hv
  let R := pole.along b
  let φ : R.sc ⟶ pole.sc :=
    ShortComplex.homMk (𝟙 _) (Limits.pullback.fst pole.p b) b
      ((Category.id_comp pole.i).trans (pole.into_fst b).symm) Limits.pullback.condition
  let eW := cohomologyZeroBaseLinearEquiv k X (M.obj ⊗ D.sheaf)
  let eM := cohomologyZeroBaseLinearEquiv k X M.obj
  let eQ := cohomologyZeroBaseLinearEquiv k X Q
  let i₀ := cohomologyMapBaseLinear k X i 0
  let b₀ := cohomologyMapBaseLinear k X b 0
  have hRead (y : Γ(M.obj ⊗ D.sheaf,⊤)) :
      eQ (b₀ (i₀ (eW.symm y))) = b.app ⊤ (i.app ⊤ y) := by
    have h₁ : eM (i₀ (eW.symm y)) = i.app ⊤ y := by
      have h := cohomologyZeroBaseLinearEquiv_naturality k X i (eW.symm y)
      change eM (i₀ (eW.symm y)) = i.app ⊤ (eW (eW.symm y)) at h
      exact h.trans (congrArg (fun z : Γ(M.obj ⊗ D.sheaf,⊤) => i.app ⊤ z)
        (eW.apply_symm_apply y))
    have h₂ : eQ (b₀ (i₀ (eW.symm y))) = b.app ⊤ (eM (i₀ (eW.symm y))) :=
      cohomologyZeroBaseLinearEquiv_naturality k X b (i₀ (eW.symm y))
    exact h₂.trans (congrArg (fun x : Γ(M.obj,⊤) => b.app ⊤ x) h₁)
  refine ⟨eA,w,hS,hBEval,?_⟩
  intro x
  obtain ⟨z,hz⟩ := hPole x
  obtain ⟨y,hy⟩ := hBEval (eQ z)
  have hB₀ : b₀ (i₀ (eW.symm y)) = z :=
    eQ.injective ((hRead y).trans hy)
  have hB₀' : cohomologyMap b 0 (i₀ (eW.symm y)) = z :=
    (congrFun (coe_cohomologyMapBaseLinear k X b 0) (i₀ (eW.symm y))).symm.trans hB₀
  have hNat := cohomologyδ_naturality R.short pole.short φ 0 1 rfl (i₀ (eW.symm y))
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let u₁ : Cohomology U 1 := cohomologyδ R.short 0 1 rfl (i₀ (eW.symm y))
  change cohomologyMap (𝟙 U) 1 u₁ =
    cohomologyδ pole.short 0 1 rfl (cohomologyMap b 0 (i₀ (eW.symm y))) at hNat
  have hId : cohomologyMap (𝟙 U) 1 u₁ = u₁ :=
    congrArg (fun f : Cohomology U 1 →+ Cohomology U 1 => f u₁) (cohomologyMap_id U 1)
  have hNat' : cohomologyδ R.short 0 1 rfl (i₀ (eW.symm y)) =
    cohomologyδ pole.short 0 1 rfl (cohomologyMap b 0 (i₀ (eW.symm y))) :=
    hId.symm.trans hNat
  refine ⟨y,?_⟩
  change cohomologyδBaseLinear k X R.short 0 1 rfl (i₀ (eW.symm y)) = x
  exact (cohomologyδBaseLinear_apply k X R.short 0 1 rfl (i₀ (eW.symm y))).trans
    (hNat'.trans ((congrArg (cohomologyδ pole.short 0 1 rfl) hB₀').trans hz))

end
end EPI.NativeAuxiliaryPolePresentationForIso
