import EPIPaperICommonFastModelExceptionalLocus
import EPINativeBinaryClosedUnionHOne
import EPINativeProperPrincipalClosedLineLift

/-! I, §7.1. The disjoint four-point trace has degree four and all its values lift to the root in degree at least three. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}

section
/-! I, §7.1. The disjoint trace ideal on the root is Cartier of degree minus four. -/
variable [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))]

theorem four_point_ideal (q : Fin 4 → (Spec (.of K) ⟶ X))
    (hq : ∀ j, q j ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (sep : Pairwise (fun i j => (q i).ker ⊔ (q j).ker = ⊤)) (e : I = ⨅ j, (q j).ker) :
    ∃ c : I.IsEffectiveCartier, c.toInvertibleSheaf.eulerDegree K = -4 := by
  let f := X ↘ Spec (.of K)
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  let : RelativeDimensionLE 1 f := relativeDimensionLE_of_smoothOfRelativeDimension 1 f
  let : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 1
  have c (j : Fin 4) : (q j).ker.IsEffectiveCartier :=
    rational_cartier (K:=K) ⟨q j,hq j,rfl⟩
  have d (j : Fin 4) : (c j).toInvertibleSheaf.eulerDegree K = -1 := by
    let : IsClosedImmersion (q j) := (q j).isClosedImmersion_of_comp_eq_id (hq j)
    let : IsIso ((q j).ker.subschemeι ≫ f) := (q j).isIso_ker_subschemeι_comp (hq j)
    exact (c j).eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso K (q j).ker
  rw [e,← MarkLine.Points.product sep,Fin.prod_univ_four]
  have b := TauCeti.isEffectiveCartier_mul (c 0) (c 1)
  have t := TauCeti.isEffectiveCartier_mul b (c 2)
  refine ⟨TauCeti.isEffectiveCartier_mul t (c 3),?_⟩
  rw [← eulerDegree_mk,mk_toInvertibleSheaf_mul t (c 3),
    mk_toInvertibleSheaf_mul b (c 2),mk_toInvertibleSheaf_mul (c 0) (c 1)]
  simp only [eulerDegree_mul_of_smooth,eulerDegree_mk,d]
  norm_num
end

section
/-! I, §7.1. Surjectivity of restriction from vanishing passes to any closed parametrization of the same trace. -/
theorem unit_surjective (I : X.IdealSheafData) (L : InvertibleSheaf X)
    (h : Subsingleton (Cohomology (L.obj ⊗ I.sheaf) 1)) :
    Function.Surjective ((nativePushPullLineUnit I.subschemeι L.obj).app ⊤) := by
  let E := (InvertibleSheaf.toFiniteLocallyFree X).obj L
  let : IsIso (I.tensorPushforwardSubschemeHom L.obj) := I.isIso_tensorPushforwardSubschemeHom E
  let v : L.obj ⟶ L.obj ⊗ I.pushforwardSubscheme :=
    (ρ_ L.obj).inv ≫ L.obj ◁ I.toPushforwardSubscheme
  let p := I.tensorPushforwardSubschemeHom L.obj
  have hv : Function.Surjective (v.app ⊤) :=
    I.surjective_tensorRestriction_of_subsingleton_cohomology_one L.obj h
  have hp : Function.Surjective (p.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (p.app ⊤)).surjective
  have hu : v ≫ p = nativePushPullLineUnit I.subschemeι L.obj := by
    simpa only [v,p,Category.assoc] using I.tensorPushforwardSubschemeHom_unit L.obj
  rw [← hu]
  simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.coe_comp] using hp.comp hv

theorem compare_images (i : Y ⟶ X) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] (k : i.ker = j.ker) (M : X.Modules) :
    ∃ e : nativePushPullLine i M ≅ nativePushPullLine j M,
      nativePushPullLineUnit i M ≫ e.hom = nativePushPullLineUnit j M := by
  have := IsClosedImmersion.isIso_lift i j k
  let e := asIso (IsClosedImmersion.lift i j k.le)
  have t : e.hom ≫ i = j := IsClosedImmersion.lift_fac _ _ _
  rw [← t]
  exact ⟨_,nativeClosedLineIsoOfSourceIso_unit e i M⟩

theorem unit_change {i : Y ⟶ X} {j : Z ⟶ X} [IsClosedImmersion i] [IsClosedImmersion j]
    (k : i.ker = j.ker) (M : X.Modules)
    (h : Function.Surjective ((nativePushPullLineUnit i M).app ⊤)) :
    Function.Surjective ((nativePushPullLineUnit j M).app ⊤) := by
  obtain ⟨c,w⟩ := compare_images i j k M
  have hc : Function.Surjective (c.hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (c.hom.app ⊤)).surjective
  rw [← w]
  simpa only [Scheme.Modules.Hom.comp_app,ConcreteCategory.coe_comp] using hc.comp h
end

section
/-! I, §7.1. On the rational root, degree three already permits all four independent endpoint values. -/
variable [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [GeometricallyConnected (X ↘ Spec (.of K))]

theorem four_interpolation
    (z : Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) = 0)
    (q : Fin 4 → (Spec (.of K) ⟶ X)) (hq : ∀ j, q j ≫ (X ↘ Spec (.of K)) = 𝟙 _)
    (sep : Pairwise (fun i j => (q i).ker ⊔ (q j).ker = ⊤))
    (i : Y ⟶ X) [IsClosedImmersion i] (e : i.ker = ⨅ j, (q j).ker)
    (L : InvertibleSheaf X) (d : 3 ≤ L.eulerDegree K) :
    Subsingleton (Cohomology L.obj 1) ∧
    Function.Surjective ((nativePushPullLineUnit i L.obj).app ⊤) := by
  obtain ⟨c,k⟩ := four_point_ideal q hq sep e
  have t : 2 * (Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      L.eulerDegree K := by omega
  refine ⟨InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree
    L t,unit_change (i:=i.ker.subschemeι) (ker_subschemeι _) _
      (unit_surjective i.ker L ?_)⟩
  let N := InvertibleSheaf.tensorProduct L c.toInvertibleSheaf
  let f := X ↘ Spec (.of K)
  let : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  let : RelativeDimensionLE 1 f := relativeDimensionLE_of_smoothOfRelativeDimension 1 f
  let : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 0
  let : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 1
  have h : 2 * (Module.finrank K (Cohomology (InvertibleSheaf.trivial X).obj 1) : ℤ) - 2 <
      N.eulerDegree K := by
    rw [show N = InvertibleSheaf.tensorProduct L c.toInvertibleSheaf from rfl,
      InvertibleSheaf.eulerDegree_tensorProduct,k]
    omega
  exact cohomology_one_transfer (InvertibleSheaf.tensorProductObjIso L c.toInvertibleSheaf).symm
    (InvertibleSheaf.subsingleton_cohomology_one_of_smooth_of_two_mul_genus_sub_two_lt_eulerDegree N h)
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
