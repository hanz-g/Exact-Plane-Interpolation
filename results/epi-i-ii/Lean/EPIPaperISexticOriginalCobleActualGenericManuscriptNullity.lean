import EPIPaperISexticOriginalCobleActualExtendingOppositePolynomial
import EPIPaperISexticOriginalCobleManuscriptColumnsLinear

/-! The actual original residue lattice injects into the literal
(13.2)-(13.3) matrix kernel, once the geometric *paired* matching
equations hold on actual extending morphisms. No condition on every
W section, no substitution of the whole abstract weighted space. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.CobleWeightedPolynomialSubspace EPI.ProductTwistCoefficientBox
open scoped AlgebraicGeometry Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K (v K) t
private abbrev B (d : ℕ) := originalCobleDVRSecondExtendingTarget K (v K) d (d/6)
private abbrev AW := pullback (originalCobleDVRSecondCentralToGlobal K (v K)) ⋙
  pullback (originalCobleDVRSecondGlobalWToCentral K (v K))
private abbrev H (d t : ℕ) := A K t ⟶ B K d
private abbrev HW (d t : ℕ) := (AW K).obj (A K t) ⟶ (AW K).obj (B K d)
private abbrev j := (originalCobleDVRSecondGenericOpen K (v K)).ι
private abbrev G (d t : ℕ) := (A K t).restrict (j K) ⟶ (B K d).restrict (j K)

theorem original_coble_actual_generic_rank_le_manuscript_nullity
    (d t h p w : ℕ) (u₀ : ℤ) (φ : ActualE0BranchIndex → K)
    (degree : (h : ℤ)=6*(d : ℤ)+20*(t : ℤ)-38*((d/6 : ℕ) : ℤ))
    (ht : (t : ℤ)=2*(h : ℤ)-u₀) (hN : p+20*t=d/6+20*h)
    (hNum : (h : ℤ)+2*(p : ℤ)-20*u₀=6*(w : ℤ))
    (hPair : ∀ m : H K d t,
      (originalCobleActualExtendingOppositePolynomial K d t h p u₀ degree ht hN m).val ∈
        (originalCobleOppositePairRowsLinear K h p t w u₀ φ).ker) :
    letI := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
    FiniteDimensional (FractionRing (PowerSeries K)) (G K d t) ∧
      Module.finrank (FractionRing (PowerSeries K)) (G K d t) ≤
        Module.finrank K (LinearMap.ker (originalCobleManuscriptSystemLinear K h p t w u₀ φ)) := by
  let _ := originalCobleExtensionHomModule K (v K) d t
  let _ := originalCobleExtensionWHomModule K (v K) d t
  let _ := originalCobleExtendingGenericFractionModule K (v K) d (d/6) t
  let r := originalCobleActualGlobalWProductChartReadback K d t h degree
  have hW := originalCoble_extending_actual_W_finite_and_dimension_bound_of_chart_readback
    K (v K) d t h r
  let T := originalCobleExtensionHomTauLinear K (v K) d t
  let q := originalCobleExtensionHomWQuotientLinear K (v K) d t
  let f := r.at00.comp q
  let S := OriginalCobleOldWeightedPolynomialSpace K h (d/6) t
  have hf (x : H K d t ⧸ T.range) : f x ∈ S := by
    obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective T.range x
    change r.at00 (q (Submodule.Quotient.mk m)) ∈ S
    rw [originalCobleExtensionHomWQuotientLinear_on_representative]
    exact (originalCobleActualExtendingPolynomial K d t h degree m).property
  let f₀ : (H K d t ⧸ T.range) →ₗ[K] S := f.codRestrict S hf
  have hF : Function.Injective f₀ := by
    intro x y he
    exact (r.at00_injective.comp (originalCobleExtensionHomWQuotientLinear_injective K (v K) d t))
      (congrArg Subtype.val he)
  let g := originalCobleActualInverseWeightedSpaceLinear K h (d/6) p t u₀ ht hN
  have hG : Function.Injective g :=
    original_Coble_actual_opposite_inverse_polynomial_linear_injective K h (d/6) p t u₀
      (original_Coble_actual_inverse_lands_in_opposite_constraint_space K h (d/6) p t u₀ ht hN)
  let c := originalCobleManuscriptColumnsLinear K h p w u₀
  let e := c.comp (g.comp f₀)
  have hE : Function.Injective e :=
    (original_Coble_manuscript_columns_injective K h p w u₀ hNum).comp (hG.comp hF)
  let L := (originalCobleManuscriptSystemLinear K h p t w u₀ φ).ker
  have he (x : H K d t ⧸ T.range) : e x ∈ L := by
    apply original_Coble_manuscript_system_zero_of_actual_degree_and_matching
    · intro k
      rw [show originalCobleManuscriptPolynomialLinear K h p w u₀ (e x) =
        (g (f₀ x)).val from original_Coble_manuscript_columns_reconstruct K h p w u₀ hNum (g (f₀ x))]
      exact ((mem_coefficientBox_iff_degree_bounds K h p (g (f₀ x)).val).mp
        (g (f₀ x)).property.1).2 k
    · rw [show originalCobleManuscriptPolynomialLinear K h p w u₀ (e x) =
        (g (f₀ x)).val from original_Coble_manuscript_columns_reconstruct K h p w u₀ hNum (g (f₀ x))]
      obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective T.range x
      have hm : f₀ (Submodule.Quotient.mk m) = originalCobleActualExtendingPolynomial K d t h degree m := by
        apply Subtype.ext
        change r.at00 (q (Submodule.Quotient.mk m)) =
          (originalCobleActualExtendingPolynomial K d t h degree m).val
        rw [originalCobleExtensionHomWQuotientLinear_on_representative,
          original_Coble_actual_extending_poly_readback]
        rfl
      rw [hm]
      exact hPair m
  let a := e.codRestrict L he
  have ha : Function.Injective a := fun x y hh => hE (congrArg Subtype.val hh)
  let _ : FiniteDimensional K L := inferInstance
  obtain ⟨hGen,hEq,_⟩ := originalCoble_extending_Hom_generic_finrank_le_actual_W
    K (v K) d t hW.1
  exact ⟨hGen,hEq.le.trans (LinearMap.finrank_le_finrank_of_injective (f := a) ha)⟩

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
