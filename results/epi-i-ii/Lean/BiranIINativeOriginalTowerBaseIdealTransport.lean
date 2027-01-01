import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Actual finite-field descent bridge for original Prop 2.1: the base
ideal of a finite family defined by coefficients on the intermediate
native fibre pulls back as the whole scheme-theoretic ideal on the
chosen larger native fibre. The comparison uses the actual Cartesian
square and actual pullback of the same line, not a new equation model. -/
namespace BiranII.NativeOriginalTowerBaseIdealTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct BigOperators
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_original_tower_base_ideal_transport
    (E K : Type u) [Field E] [Field K] [Algebra E K]
    {X Y Z : Scheme.{u}} [Y.Over (Spec (CommRingCat.of E))]
    [Z.Over (Spec (CommRingCat.of K))]
    [IsProper (Y ↘ Spec (CommRingCat.of E))]
    (f : Y ⟶ X) (g : Z ⟶ Y) (a : Z ⟶ X) (ha : g ≫ f = a)
    (H : IsPullback g (Z ↘ Spec (CommRingCat.of K))
      (Y ↘ Spec (CommRingCat.of E)) (Spec.map (CommRingCat.ofHom (algebraMap E K))))
    (L : InvertibleSheaf X) (d m : ℕ)
    (b : Fin d → Γ(L.obj,⊤)) (c : Fin m → Fin d → E) :
    let L₁ := (InvertibleSheaf.pullback f).obj L
    let L₂ := (InvertibleSheaf.pullback a).obj L
    L₂.baseIdeal (fun i : Fin m => ∑ j : Fin d, algebraMap E K (c i j) •
      a.pullbackSectionsLE L.obj ⊤ ⊤ a.preimage_top.ge (b j)) =
      (L₁.baseIdeal (fun i : Fin m => ∑ j : Fin d, c i j •
        f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (b j))).comap g := by
  intro L₁ L₂
  let _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace
    (Y ↘ Spec (CommRingCat.of E))
  let _ : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated
    (Y ↘ Spec (CommRingCat.of E))
  let _ : L₁.obj.IsQuasicoherent := inferInstance
  let P := (Scheme.Modules.pullback g).obj L₁.obj
  let e : P ≅ L₂.obj :=
    (Scheme.Modules.pullbackComp g f).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr ha).app L.obj
  let Amap : Γ(P,⊤) →ₗ[K] Γ(L₂.obj,⊤) :=
    (globalSectionsLinearEquivSectionsBaseTop K L₂.obj).symm.toLinearMap.comp
      ((((sectionsBasePresheafFunctor K).map e.hom).app (op ⊤)).hom.comp
        (globalSectionsLinearEquivSectionsBaseTop K P).toLinearMap)
  have hA (y : Γ(P,⊤)) : Amap y = e.hom.app ⊤ y := by
    change (((sectionsBasePresheafFunctor K).map e.hom).app (op ⊤)).hom y =
      e.hom.app ⊤ y
    exact sectionsBasePresheafFunctor_map_app_hom_apply K e.hom (op ⊤) y
  let B := globalSectionsBaseChangeLinearEquiv H L₁.obj
    (bijective_cohomologyBaseChange_zero H L₁.obj)
  let b₁ (j : Fin d) : Γ(L₁.obj,⊤) :=
    f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge (b j)
  let b₂ (j : Fin d) : Γ(L₂.obj,⊤) :=
    a.pullbackSectionsLE L.obj ⊤ ⊤ a.preimage_top.ge (b j)
  let t (i : Fin m) : Γ(L₁.obj,⊤) := ∑ j, c i j • b₁ j
  let s (i : Fin m) : Γ(L₂.obj,⊤) := ∑ j, algebraMap E K (c i j) • b₂ j
  have hRead (j : Fin d) : Amap (B ((1 : K) ⊗ₜ[E] b₁ j)) = b₂ j := by
    rw [hA, globalSectionsBaseChangeLinearEquiv_one_tmul]
    change e.hom.app ⊤ (g.pullbackSections L₁.obj ⊤ (b₁ j)) = b₂ j
    have h₁ :
        ((Scheme.Modules.pullbackComp g f).hom.app L.obj).app ⊤
          (g.pullbackSectionsLE L₁.obj ⊤ ⊤ g.preimage_top.ge (b₁ j)) =
        (g ≫ f).pullbackSectionsLE L.obj ⊤ ⊤
          (g ≫ f).preimage_top.ge (b j) :=
      f.pullbackSectionsLE_comp_hom L.obj ⊤ g ⊤ f.preimage_top.ge
        g.preimage_top.ge (b j)
    have h₂ :
        ((Scheme.Modules.pullbackCongr ha).hom.app L.obj).app ⊤
          ((g ≫ f).pullbackSectionsLE L.obj ⊤ ⊤
            (g ≫ f).preimage_top.ge (b j)) = b₂ j :=
      (g ≫ f).pullbackSectionsLE_congr L.obj ⊤ ⊤
        (g ≫ f).preimage_top.ge ha (b j)
    rw [← g.pullbackSectionsLE_top L₁.obj]
    change ((Scheme.Modules.pullbackCongr ha).hom.app L.obj).app ⊤
      (((Scheme.Modules.pullbackComp g f).hom.app L.obj).app ⊤
        (g.pullbackSectionsLE L₁.obj ⊤ ⊤ g.preimage_top.ge (b₁ j))) = b₂ j
    exact (congrArg (((Scheme.Modules.pullbackCongr ha).hom.app L.obj).app ⊤) h₁).trans h₂
  have hScalar (q : E) (v : Γ(L₁.obj,⊤)) :
      (1 : K) ⊗ₜ[E] (q • v) =
        algebraMap E K q • ((1 : K) ⊗ₜ[E] v) := by
    have hq : q • (1 : K) = algebraMap E K q := by
      rw [Algebra.smul_def,mul_one]
    have hq' : (algebraMap E K q) • (1 : K) = algebraMap E K q := mul_one _
    calc
      _ = (q • (1 : K)) ⊗ₜ[E] v := TensorProduct.tmul_smul q 1 v
      _ = (algebraMap E K q) ⊗ₜ[E] v :=
        congrArg (fun x : K => x ⊗ₜ[E] v) hq
      _ = _ := by rw [TensorProduct.smul_tmul',hq']
  have hSection (i : Fin m) :
      e.hom.app ⊤ (g.pullbackSections L₁.obj ⊤ (t i)) = s i := by
    calc
      _ = Amap (B ((1 : K) ⊗ₜ[E] t i)) := by
        rw [hA,globalSectionsBaseChangeLinearEquiv_one_tmul]
      _ = ∑ j : Fin d, Amap (B ((1 : K) ⊗ₜ[E] (c i j • b₁ j))) := by
        rw [show t i = ∑ j, c i j • b₁ j from rfl,TensorProduct.tmul_sum,map_sum,map_sum]
      _ = s i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hScalar]
        calc
          _ = Amap (algebraMap E K (c i j) • B ((1 : K) ⊗ₜ[E] b₁ j)) :=
            congrArg (fun y : Γ(P,⊤) => Amap y)
              (B.toLinearMap.map_smul (algebraMap E K (c i j)) ((1 : K) ⊗ₜ[E] b₁ j))
          _ = algebraMap E K (c i j) • Amap (B ((1 : K) ⊗ₜ[E] b₁ j)) :=
            Amap.map_smul (algebraMap E K (c i j)) _
          _ = _ := congrArg (fun y : Γ(L₂.obj,⊤) => algebraMap E K (c i j) • y) (hRead j)
  change L₂.baseIdeal s = (L₁.baseIdeal t).comap g
  let L₃ := (InvertibleSheaf.pullback g).obj L₁
  calc
    _ = L₃.baseIdeal (fun i : Fin m => g.pullbackSections L₁.obj ⊤ (t i)) := by
      unfold InvertibleSheaf.baseIdeal
      refine iSup_congr fun i => ?_
      exact (congrArg L₂.zeroIdealSheaf (hSection i).symm).trans
        (L₃.zeroIdealSheaf_hom_app e (g.pullbackSections L₁.obj ⊤ (t i)))
    _ = _ := L₁.baseIdeal_pullbackSections g t

end
end BiranII.NativeOriginalTowerBaseIdealTransport
