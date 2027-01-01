import TauCeti.AlgebraicGeometry.Curves.HighDegree
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorSequence
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import EPIChangeOfCartierTwist
/-! Spatial Cartier restriction from M(-3P) to the disjoint 3Q on the same genus-two curve. The actual restriction of the inclusion is invertible and the composite evaluation is onto by the degree-three vanishing of M(-3P-3Q). -/

namespace EPI.NativeDisjointCartierJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open Scheme.IdealSheafData Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open scoped AlgebraicGeometry
universe u

theorem actual_native_genus_two_disjoint_cartier_jet
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [GeometricallyConnected (X ↘ Spec (.of k))]
    (hg : Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) = 2)
    (M : InvertibleSheaf X) (hm : M.eulerDegree k = 9)
    (D E : X.IdealSheafData)
    (hD : D.IsEffectiveCartier) (hE : E.IsEffectiveCartier)
    (hd : hD.toInvertibleSheaf.eulerDegree k = -3)
    (he : hE.toInvertibleSheaf.eulerDegree k = -3)
    (hDisj : D.comap E.subschemeι = ⊤) :
    let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
    IsIso ((Scheme.Modules.pullback E.subschemeι).map i) ∧
      Subsingleton (Cohomology ((M.obj ⊗ D.sheaf) ⊗ E.sheaf) 1) ∧
      Function.Surjective (fun y : Γ(M.obj ⊗ D.sheaf,⊤) =>
        E.subschemeι.pullbackSectionsLE M.obj ⊤ ⊤ E.subschemeι.preimage_top.ge (i.app ⊤ y)) := by
  let : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  let : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (X ↘ Spec (.of k)) :=
    TauCeti.AlgebraicGeometry.relativeDimensionLE_of_smoothOfRelativeDimension 1 (X ↘ Spec (.of k))
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper k (InvertibleSheaf.trivial X).obj 1
  let W := M.tensorProduct hD.toInvertibleSheaf
  let A := W.tensorProduct hE.toInvertibleSheaf
  have hW : W.eulerDegree k = 6 := by
    change (M.tensorProduct hD.toInvertibleSheaf).eulerDegree k = 6
    rw [InvertibleSheaf.eulerDegree_tensorProduct,hm,hd]
    norm_num
  have hA : A.eulerDegree k = 3 := by
    change (W.tensorProduct hE.toInvertibleSheaf).eulerDegree k = 3
    rw [InvertibleSheaf.eulerDegree_tensorProduct,hW,he]
    norm_num
  have hgt : 2 * (Module.finrank k (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      A.eulerDegree k := by rw [hg,hA]; norm_num
  have hVan : Subsingleton (Cohomology A.obj 1) :=
    InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree A hgt
  let eW : W.obj ≅ M.obj ⊗ D.sheaf := InvertibleSheaf.tensorProductObjIso M hD.toInvertibleSheaf
  let eA : A.obj ≅ W.obj ⊗ E.sheaf := InvertibleSheaf.tensorProductObjIso W hE.toInvertibleSheaf
  have hWvan : Subsingleton (Cohomology (W.obj ⊗ E.sheaf) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr eA 1).mp hVan
  let e : W.obj ⊗ E.sheaf ≅ (M.obj ⊗ D.sheaf) ⊗ E.sheaf :=
    whiskerRightIso eW E.sheaf
  have hTw : Subsingleton (Cohomology ((M.obj ⊗ D.sheaf) ⊗ E.sheaf) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr e 1).mp hWvan
  let T : FiniteLocallyFreeSheaf X := (InvertibleSheaf.toFiniteLocallyFree X).obj W
  have hEval : Function.Surjective
      (E.subschemeι.pullbackSectionsLE W.obj ⊤ ⊤ E.subschemeι.preimage_top.ge) :=
    E.surjective_pullbackSectionsLE_of_subsingleton_cohomology_one T hWvan
  let j := E.subschemeι
  let F := Scheme.Modules.pullback j
  let N : E.subscheme.Modules := F.obj M.obj
  let i : M.obj ⊗ D.sheaf ⟶ M.obj := M.obj ◁ D.sheafι ≫ (ρ_ M.obj).hom
  let topIdeal : E.subscheme.IdealSheafData := ⊤
  obtain ⟨g,hg⟩ := EPI.Incidence.Coble.Hartogs.twist_iso j
    (H := D) (C := topIdeal) (N := N) (M := M.obj)
    (Iso.refl N) hDisj hD (isEffectiveCartier_top E.subscheme)
  let : IsIso (EPI.Incidence.Coble.Hartogs.includeIdeal N topIdeal) := by
    change IsIso (N ◁ topIdeal.sheafι ≫ (ρ_ N).hom)
    let : IsIso topIdeal.sheafι := inferInstanceAs (IsIso (⊤ : E.subscheme.IdealSheafData).sheafι)
    let : IsIso (N ◁ topIdeal.sheafι) := by
      let eTop : topIdeal.sheaf ≅ (𝟙_ E.subscheme.Modules) := asIso topIdeal.sheafι
      let G : E.subscheme.Modules ⥤ E.subscheme.Modules := tensorLeft N
      let eN : N ⊗ topIdeal.sheaf ≅ N ⊗ (𝟙_ E.subscheme.Modules) := G.mapIso eTop
      exact eN.isIso_hom
    infer_instance
  let : IsIso (g.hom ≫ F.map i) := by
    change IsIso (g.hom ≫ (Scheme.Modules.pullback j).map
      (EPI.Incidence.Coble.Hartogs.includeIdeal M.obj D))
    rw [hg]
    infer_instance
  have hI : IsIso (F.map i) := IsIso.of_isIso_comp_left g.hom (F.map i)
  let : IsIso (F.map i) := hI
  let : IsIso (F.map (eW.hom ≫ i)) := by
    rw [F.map_comp]
    infer_instance
  have hMap : Function.Surjective ((F.map (eW.hom ≫ i)).app ⊤) :=
    (ConcreteCategory.bijective_of_isIso ((F.map (eW.hom ≫ i)).app ⊤)).surjective
  refine ⟨hI,hTw,?_⟩
  intro z
  obtain ⟨v,hv⟩ := hMap z
  obtain ⟨w,hw⟩ := hEval v
  refine ⟨eW.hom.app ⊤ w,?_⟩
  have hNat := j.pullbackSectionsLE_naturality W.obj ⊤ ⊤ j.preimage_top.ge (eW.hom ≫ i) w
  rw [hw,hv] at hNat
  change j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge
    (i.app ⊤ (eW.hom.app ⊤ w)) = z
  have hComp : (eW.hom ≫ i).app ⊤ w = i.app ⊤ (eW.hom.app ⊤ w) := by
    rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
  exact (congrArg (fun u : Γ(M.obj,⊤) =>
    j.pullbackSectionsLE M.obj ⊤ ⊤ j.preimage_top.ge u) hComp.symm).trans hNat.symm

end
end EPI.NativeDisjointCartierJet
