import BiranIINativeRankTwoProjectiveBundleCharts
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-! The actual split Hirzebruch bundle on each of the two original
polynomial affine opens has an actual basis. Trivialize O(h) by its
degree-one chart generator, and take the binary direct sum with the
actual trivial line. The Cartesian comparison is then over the
original polynomial chart itself, not an alternate affine cover. -/
namespace BiranII.NativeHirzebruchPolynomialChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open BiranII.NativeHirzebruchSmoothRuling BiranII.NativeRankTwoProjectiveBundleCharts
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_hirzebruch_standard_affine_basis
    (k : Type u) [Field k] (h : ℕ) (i : Fin 2) :
    let P := projectiveLine k
    let U := projectiveLine.awayι k i ''ᵁ ⊤
    let F := nativeHirzebruchBundle k h
    Nonempty (Module.Basis (Fin 2) Γ(P,U) ((Scheme.Modules.sectionsFunctor U).obj F.obj)) := by
  classical
  intro P U F
  let R := Γ(P,U)
  let H := Scheme.Modules.sectionsFunctor U
  let A := ((InvertibleSheaf.toFixedRankOne P).obj (InvertibleSheaf.trivial P))
  let B := ((InvertibleSheaf.toFixedRankOne P).obj (nativeHirzebruchTwist k h))
  let _ := Limits.preservesBinaryBiproducts_of_preservesBinaryProducts H
  let e : (H.obj F.obj) ≃ₗ[R] (H.obj A.obj.obj) × (H.obj B.obj.obj) :=
    ((H.mapIso (A.biprodObjIso B)) ≪≫ H.mapBiprod A.obj.obj B.obj.obj ≪≫
      ModuleCat.biprodIsoProd _ _).toLinearEquiv
  let e₀ : H.obj A.obj.obj ≃ₗ[R] R :=
    (H.mapIso (TauCeti.SheafOfModules.freePUnitIsoUnit P.ringCatSheaf)).toLinearEquiv
  have hU : U ≤ Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k))
      (projectiveLine.coord k i) := (projectiveLine.image_awayι_top k i).le
  let e₁ : H.obj B.obj.obj ≃ₗ[R] R :=
    (Proj.twistingSheaf.chartSectionsLinearEquiv (h : ℤ) (projectiveLine.coord k i)
      (projectiveLine.coord_mem k i) U hU).symm
  let eF : H.obj F.obj ≃ₗ[R] (Fin 2 → R) :=
    e.trans ((e₀.prodCongr e₁).trans (LinearEquiv.finTwoArrow R R).symm)
  exact ⟨Module.Basis.ofEquivFun eF⟩

theorem actual_native_hirzebruch_polynomial_chart
    (k : Type u) [Field k] (h : ℕ) (i : Fin 2) :
    ∃ j : projectiveLine (Polynomial k) ⟶ nativeHirzebruchSurface k h,
      IsPullback (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k))) j
        (projectiveLine.polynomialChartι k i) (nativeHirzebruchRuling k h) := by
  classical
  let P := projectiveLine k
  let X := nativeHirzebruchSurface k h
  let π : X ⟶ P := nativeHirzebruchRuling k h
  let F := nativeHirzebruchBundle k h
  let V : P.affineOpens := ⟨projectiveLine.awayι k i ''ᵁ ⊤,
    projectiveLine.isAffineOpen_image_awayι_top k i⟩
  let R : CommRingCat := Γ(projectiveLine k, projectiveLine.awayι k i ''ᵁ ⊤)
  let v : Spec R ⟶ P := (projectiveLine.isAffineOpen_image_awayι_top k i).fromSpec
  obtain ⟨b⟩ := actual_native_hirzebruch_standard_affine_basis k h i
  obtain ⟨j,H⟩ := actual_native_rank_two_projective_bundle_cartesian_chart F V b
  let q : projectiveLine R ⟶ Spec R :=
    TauCeti.SymmetricAlgebra.projToSpec R (Fin 2 → R)
  let u : R ⟶ CommRingCat.of (Polynomial k) :=
    ConcreteCategory.ofHom (C := CommRingCat) (X := R) (Y := CommRingCat.of (Polynomial k))
      (projectiveLine.chartSectionsEquiv k i).toRingHom
  let φ : Spec (.of (Polynomial k)) ⟶ Spec R := Spec.map u
  have hφ : φ ≫ v = projectiveLine.polynomialChartι k i :=
    projectiveLine.SpecMap_chartSectionsEquiv_fromSpec k i
  let j₀ : projectiveLine (Polynomial k) ⟶ projectiveLine R :=
    @projectiveLine.baseChangeProjection R _ (Polynomial k) _ (Spec.preimage φ).hom.toAlgebra
  have hBC : IsPullback j₀ (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k))) q φ :=
    (projectiveLine.isPullback_baseChangeProjection_of_spec R φ).flip
  have hJ : IsPullback q j v π := H
  refine ⟨j₀ ≫ j,?_⟩
  have hPaste : IsPullback (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k)))
      (j₀ ≫ j) (φ ≫ v) π := (hBC.paste_horiz hJ.flip).flip
  change IsPullback (projectiveLine (Polynomial k) ↘ Spec (.of (Polynomial k)))
    (j₀ ≫ j) (projectiveLine.polynomialChartι k i) π
  exact hφ ▸ hPaste

end
end BiranII.NativeHirzebruchPolynomialChart
