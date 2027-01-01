import EPIPaperICommonFastModelHorizontalOrders

/-! I, §7.2. A signed representation of a line on the normalization by four rational points. -/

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
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.2. One rational point on the normalization gives a Cartier pole of degree one. -/
open TwoWeights.Applications (degree_zero_on_line)
variable [X.Over (Spec (.of K))]
    (E : X ≅ projectiveLine K)
    (e : E.hom ≫ projectiveLine K ↘ Spec (.of K) = X ↘ Spec (.of K))

include E e in
theorem one_point {p : Spec (.of K) ⟶ X} (w : p ≫ X ↘ Spec (.of K) = 𝟙 _) :
    ∃ h : p.ker.IsEffectiveCartier, eulerDegree K (LineBundleClass.mk (withPole h)) = 1 := by
  let : E.hom.IsOver (Spec (.of K)) := (Scheme.Hom.isOver_iff _).mpr e
  have : IsProper (X ↘ Spec (.of K)) := by rw [← e];infer_instance
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) :=
    E.smoothOfRelativeDimension_one_of_projectiveLine
  have : IsIntegral X := IsIntegral.of_isIso E.inv
  have := relativeDimensionLE_of_smoothOfRelativeDimension 1 (X ↘ Spec (.of K))
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 0
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 1
  have := p.isClosedImmersion_of_comp_eq_id w
  have := p.isIso_ker_subschemeι_comp w
  have h : p.ker.IsEffectiveCartier := rational_cartier (K:=K) ⟨p,w,rfl⟩
  refine ⟨h,?_⟩
  change eulerDegree K (LineBundleClass.mk h.toInvertibleSheaf)⁻¹ = _
  rw [eulerDegree_inv_of_isIntegral,eulerDegree_mk,
    h.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso K _,neg_neg]
end

section
/-! I, §7.2. Every signed presentation of the same total degree represents the same line on the normalization. -/
open TwoWeights.Applications (degree_zero_on_line)
variable [X.Over (Spec (.of K))]
    (E : X ≅ projectiveLine K)
    (e : E.hom ≫ projectiveLine K ↘ Spec (.of K) = X ↘ Spec (.of K))

include E e in
theorem on_four_points (q : Fin 4 → (Spec (.of K) ⟶ X))
    (w : ∀ i, q i ≫ X ↘ Spec (.of K) = 𝟙 _) :
    ∃ h : ∀ i, (q i).ker.IsEffectiveCartier,
      ∀ (T : LineBundleClass X) (m : Fin 4 → ℤ), eulerDegree K T = ∑ i, m i →
      T = correction (fun i => LineBundleClass.mk (withPole (h i))) m := by
  choose h d using fun i => one_point E e (w i)
  let : E.hom.IsOver (Spec (.of K)) := (Scheme.Hom.isOver_iff _).mpr e
  have : IsProper (X ↘ Spec (.of K)) := by rw [← e];infer_instance
  have : SmoothOfRelativeDimension 1 (X ↘ Spec (.of K)) :=
    E.smoothOfRelativeDimension_one_of_projectiveLine
  have : IsIntegral X := IsIntegral.of_isIso E.inv
  have := relativeDimensionLE_of_smoothOfRelativeDimension 1 (X ↘ Spec (.of K))
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 0) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 0
  have : FiniteDimensional K (Cohomology (InvertibleSheaf.trivial X).obj 1) :=
    Scheme.Modules.finite_cohomology_of_isProper K (InvertibleSheaf.trivial X).obj 1
  refine ⟨h,fun T m v => ?_⟩
  apply mul_inv_eq_one.mp
  apply degree_zero_on_line E e
  rw [eulerDegree_mul_of_smooth,eulerDegree_inv_of_isIntegral,v,correction]
  simp only [Fin.prod_univ_four,Fin.sum_univ_four,eulerDegree_mul_of_smooth,
    eulerDegree_zpow_of_isIntegral,d,mul_one,add_neg_cancel]
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
