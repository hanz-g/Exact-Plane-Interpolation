import EPINativeAlongProjectedFibre
import EPIChangeOfCartierTwist
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
/-! The actual pole-pullback row projected kernel injects into the actual
second moving-point fibre when the two intrinsic line-pencil restrictions
are injective and both original spatial ideals are disjoint from that point.
The conclusion is a native section-kernel assertion, not an assumed rank. -/
namespace EPI.NativePoleAlongDoubleJetInjective
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

private theorem pulledIdealLine_isIso {X Y : Scheme.{u}} (j : Y ⟶ X)
    (A : X.Modules) (I : X.IdealSheafData)
    (hI : I.IsEffectiveCartier) (hTop : I.comap j = ⊤) :
    IsIso ((Scheme.Modules.pullback j).map (A ◁ I.sheafι ≫ (ρ_ A).hom)) := by
  let F := Scheme.Modules.pullback j
  let N : Y.Modules := F.obj A
  let K : Y.IdealSheafData := ⊤
  obtain ⟨g,hg⟩ := EPI.Incidence.Coble.Hartogs.twist_iso j
    (H := I) (C := K) (N := N) (M := A)
    (Iso.refl N) hTop hI (isEffectiveCartier_top Y)
  let : IsIso (EPI.Incidence.Coble.Hartogs.includeIdeal N K) := by
    change IsIso (N ◁ K.sheafι ≫ (ρ_ N).hom)
    let : IsIso K.sheafι := inferInstanceAs (IsIso (⊤ : Y.IdealSheafData).sheafι)
    let : IsIso (N ◁ K.sheafι) := by
      let eTop : K.sheaf ≅ (𝟙_ Y.Modules) := asIso K.sheafι
      let G : Y.Modules ⥤ Y.Modules := tensorLeft N
      let eN : N ⊗ K.sheaf ≅ N ⊗ (𝟙_ Y.Modules) := G.mapIso eTop
      exact eN.isIso_hom
    infer_instance
  let : IsIso (g.hom ≫ F.map (A ◁ I.sheafι ≫ (ρ_ A).hom)) := by
    change IsIso (g.hom ≫ (Scheme.Modules.pullback j).map
      (EPI.Incidence.Coble.Hartogs.includeIdeal A I))
    rw [hg]
    infer_instance
  exact IsIso.of_isIso_comp_left g.hom (F.map (A ◁ I.sheafι ≫ (ρ_ A).hom))

theorem actual_native_pole_along_projected_kernel_double_jet_injective
    (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
    (D E : X.IdealSheafData) (hD : D.IsEffectiveCartier) (hE : E.IsEffectiveCartier)
    (hDE : D.comap E.subschemeι = ⊤)
    (M L : InvertibleSheaf X)
    (a : (𝟙_ X.Modules) ⟶ L.obj)
    (w : a ≫ (pullbackPushforwardAdjunction E.subschemeι).unit.app L.obj = 0)
    (hS : (ShortComplex.mk a ((pullbackPushforwardAdjunction E.subschemeι).unit.app L.obj) w).ShortExact)
    (θ : (Scheme.Modules.pullback E.subschemeι).obj M.obj ≅
      (Scheme.Modules.pullback E.subschemeι).obj L.obj)
    (j : Y ⟶ X) (hDJ : D.comap j = ⊤) (hEJ : E.comap j = ⊤)
    (hL : Function.Injective (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge))
    (hK : Function.Injective (j.pullbackSectionsLE ((M.obj ⊗ D.sheaf) ⊗ E.sheaf)
      ⊤ ⊤ j.preimage_top.ge)) :
    let e := E.subschemeι
    let Q : X.Modules := (pushforward e).obj ((Scheme.Modules.pullback e).obj L.obj)
    let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
      ⟨L.obj,a,(pullbackPushforwardAdjunction e).unit.app L.obj,w,hS⟩
    let b : M.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app M.obj ≫
      (pushforward e).map θ.hom
    let R := pole.along b
    ∀ x : Γ(R.E,⊤),
      ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
        (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x) = 0 →
      j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x = 0 → x = 0 := by
  let e := E.subschemeι
  let F := Scheme.Modules.pullback e
  let Q : X.Modules := (pushforward e).obj (F.obj L.obj)
  let uL : L.obj ⟶ Q := (pullbackPushforwardAdjunction e).unit.app L.obj
  let pole : EPI.ExtRow (SheafOfModules.unit X.ringCatSheaf) Q :=
    ⟨L.obj,a,uL,w,hS⟩
  let uM : M.obj ⟶ (pushforward e).obj (F.obj M.obj) :=
    (pullbackPushforwardAdjunction e).unit.app M.obj
  let b : M.obj ⟶ Q := uM ≫ (pushforward e).map θ.hom
  let R := pole.along b
  let f : R.E ⟶ L.obj := Limits.pullback.fst pole.p b
  let W := M.obj ⊗ D.sheaf
  let i : W ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  let K := W ⊗ E.sheaf
  let t : K ⟶ W := W ◁ E.sheafι ≫ (ρ_ W).hom
  let jet (x : Γ(R.E,⊤)) : Γ((Scheme.Modules.pullback D.subschemeι).obj M.obj,⊤) :=
    ((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤
      (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge x)
  have hFibre := EPI.NativeAlongProjectedFibre.actual_native_along_projected_fibre k pole M b D
  have pullZero {U V : X.Modules} (m : U ⟶ V) (x : Γ(U,⊤))
      (hx : j.pullbackSectionsLE U ⊤ ⊤ j.preimage_top.ge x = 0) :
      j.pullbackSectionsLE V ⊤ ⊤ j.preimage_top.ge (m.app ⊤ x) = 0 := by
    calc
      _ = ((Scheme.Modules.pullback j).map m).app ⊤
          (j.pullbackSectionsLE U ⊤ ⊤ j.preimage_top.ge x) :=
        (j.pullbackSectionsLE_naturality U ⊤ ⊤ j.preimage_top.ge m x).symm
      _ = 0 :=
        (congrArg (((Scheme.Modules.pullback j).map m).app ⊤) hx).trans
          (map_zero (ConcreteCategory.hom (((Scheme.Modules.pullback j).map m).app ⊤)))
  have pullZeroBack {Z : Scheme.{u}} (g : Z ⟶ X) {U V : X.Modules} (m : U ⟶ V)
      (hI : IsIso ((Scheme.Modules.pullback g).map m)) (x : Γ(U,⊤))
      (hx : g.pullbackSectionsLE V ⊤ ⊤ g.preimage_top.ge (m.app ⊤ x) = 0) :
      g.pullbackSectionsLE U ⊤ ⊤ g.preimage_top.ge x = 0 := by
    let : IsIso ((Scheme.Modules.pullback g).map m) := hI
    let v := ((Scheme.Modules.pullback g).map m).app ⊤
    have hz : v (g.pullbackSectionsLE U ⊤ ⊤ g.preimage_top.ge x) = 0 :=
      (g.pullbackSectionsLE_naturality U ⊤ ⊤ g.preimage_top.ge m x).trans hx
    exact (ConcreteCategory.bijective_of_isIso v).injective (hz.trans (map_zero (ConcreteCategory.hom v)).symm)
  change ∀ x : Γ(R.E,⊤), jet x = 0 →
    j.pullbackSectionsLE R.E ⊤ ⊤ j.preimage_top.ge x = 0 → x = 0
  intro x hx hxJ
  have hℓ : Scheme.Modules.Hom.app (X := X) (M := R.E) (N := L.obj) f ⊤ x = 0 :=
    hL ((pullZero f x hxJ).trans (map_zero (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge)).symm)
  obtain ⟨y,hy,_⟩ := (hFibre.1 x).mp hx
  have hComp : f ≫ uL = R.p ≫ b := Limits.pullback.condition
  have hbY : b.app ⊤ (i.app ⊤ y) = 0 := by
    have h := congrArg (fun m : R.E ⟶ Q =>
      Scheme.Modules.Hom.app (X := X) (M := R.E) (N := Q) m ⊤ x) hComp
    have h' : uL.app ⊤ (Scheme.Modules.Hom.app (X := X) (M := R.E) (N := L.obj) f ⊤ x) =
      b.app ⊤ (Scheme.Modules.Hom.app (X := X) (M := R.E) (N := M.obj) R.p ⊤ x) := by
      have hLComp := ConcreteCategory.congr_hom
        (Scheme.Modules.Hom.comp_app (X := X) (U := ⊤) (φ := f) (ψ := uL)) x
      have hRComp := ConcreteCategory.congr_hom
        (Scheme.Modules.Hom.comp_app (X := X) (U := ⊤) (φ := R.p) (ψ := b)) x
      exact hLComp.symm.trans (h.trans hRComp)
    have hZero : uL.app ⊤ (Scheme.Modules.Hom.app (X := X) (M := R.E) (N := L.obj) f ⊤ x) = 0 :=
      (congrArg (fun l : Γ(L.obj,⊤) => uL.app ⊤ l) hℓ).trans
        (map_zero (ConcreteCategory.hom (uL.app ⊤)))
    exact (congrArg (fun m : Γ(M.obj,⊤) => b.app ⊤ m) hy).trans (h'.symm.trans hZero)
  let m : (pushforward e).obj (F.obj M.obj) ⟶ Q := (pushforward e).map θ.hom
  let : IsIso m := inferInstanceAs (IsIso ((pushforward e).map θ.hom))
  have hMY : m.app ⊤ (uM.app ⊤ (i.app ⊤ y)) = 0 := by
    rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app]
    exact hbY
  have huY : uM.app ⊤ (i.app ⊤ y) = 0 :=
    (ConcreteCategory.bijective_of_isIso (m.app ⊤)).injective
      (hMY.trans (map_zero (ConcreteCategory.hom (m.app ⊤))).symm)
  have hEvalE : e.pullbackSectionsLE M.obj ⊤ ⊤ e.preimage_top.ge (i.app ⊤ y) = 0 := by
    rw [e.pullbackSectionsLE_top,Scheme.Hom.pullbackSections_apply]
    exact huY
  have hiE : IsIso (F.map i) := pulledIdealLine_isIso e M.obj D hD hDE
  have hyE : e.pullbackSectionsLE W ⊤ ⊤ e.preimage_top.ge y = 0 :=
    pullZeroBack e i hiE y hEvalE
  let W₀ := M.tensorProduct hD.toInvertibleSheaf
  let eW : W₀.obj ≅ W := InvertibleSheaf.tensorProductObjIso M hD.toInvertibleSheaf
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X W :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).prop_of_iso eW inferInstance
  let WL : InvertibleSheaf X := ⟨W,inferInstance⟩
  let WF : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj WL
  obtain ⟨z,hz,_⟩ :=
    (EPI.NativeClosedBundleSectionKernel.actual_native_closed_bundle_section_kernel E WF y).mp hyE
  have hzY : t.app ⊤ z = y := hz
  have hMYJ : j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge (i.app ⊤ y) = 0 := by
    rw [hy]
    exact pullZero R.p x hxJ
  have hI₂ : IsIso ((Scheme.Modules.pullback j).map i) :=
    pulledIdealLine_isIso j M.obj D hD hDJ
  have hyJ : j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge y = 0 :=
    pullZeroBack j i hI₂ y hMYJ
  have hWYJ : j.pullbackSectionsLE W ⊤ ⊤ j.preimage_top.ge (t.app ⊤ z) = 0 := by
    rw [hzY]
    exact hyJ
  have hI₃ : IsIso ((Scheme.Modules.pullback j).map t) :=
    pulledIdealLine_isIso j W E hE hEJ
  have hzJ : j.pullbackSectionsLE K ⊤ ⊤ j.preimage_top.ge z = 0 :=
    pullZeroBack j t hI₃ z hWYJ
  have hz0 : z = 0 :=
    hK (hzJ.trans (map_zero (j.pullbackSectionsLE K ⊤ ⊤ j.preimage_top.ge)).symm)
  have hy0 : y = 0 := hzY.symm.trans ((congrArg (fun z : Γ(K,⊤) => t.app ⊤ z) hz0).trans
    (map_zero (ConcreteCategory.hom (t.app ⊤))))
  have hP0 : Scheme.Modules.Hom.app (X := X) (M := R.E) (N := M.obj) R.p ⊤ x = 0 :=
    hy.symm.trans ((congrArg (fun y : Γ(W,⊤) => i.app ⊤ y) hy0).trans
      (map_zero (ConcreteCategory.hom (i.app ⊤))))
  have hCompat : Scheme.Modules.Hom.app (X := X) (M := pole.E) (N := Q) pole.p ⊤ (0 : Γ(pole.E,⊤)) = b.app ⊤ (i.app ⊤ (0 : Γ(W,⊤))) :=
    (map_zero (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := X) (M := pole.E) (N := Q) pole.p ⊤))).trans
      ((congrArg (b.app ⊤) (map_zero (ConcreteCategory.hom (i.app ⊤)))).trans
        (map_zero (ConcreteCategory.hom (b.app ⊤)))).symm
  obtain ⟨x₀,_,hu⟩ := (hFibre.2 0 0).mp hCompat
  have hx₀ : x = x₀ := hu x ⟨hx,hℓ,hP0.trans (map_zero (ConcreteCategory.hom (i.app ⊤))).symm⟩
  have hj0 : jet 0 = 0 :=
    (congrArg (((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤)
      (map_zero (D.subschemeι.pullbackSectionsLE R.E ⊤ ⊤ D.subschemeι.preimage_top.ge))).trans
        (map_zero (ConcreteCategory.hom (((Scheme.Modules.pullback D.subschemeι).map R.p).app ⊤)))
  have h00 : (0 : Γ(R.E,⊤)) = x₀ :=
    hu 0 ⟨hj0,map_zero (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := X) (M := R.E) (N := L.obj) f ⊤)),
      (map_zero (ConcreteCategory.hom (Scheme.Modules.Hom.app (X := X) (M := R.E) (N := M.obj) R.p ⊤))).trans
        (map_zero (ConcreteCategory.hom (i.app ⊤))).symm⟩
  exact hx₀.trans h00.symm

end
end EPI.NativePoleAlongDoubleJetInjective
