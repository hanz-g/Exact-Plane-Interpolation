import EPIPaperIOriginalBinaryPolynomialTwistingGlobalSurjectivity
import EPIPaperIOriginalBinaryQuadraticTwistedReadback
import EPIPaperISexticOriginalVeroneseGradedCodimension
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Paper I, Lemma 2.4: the actual original binary Proj H⁰(O(2)) has three dimensions over the
coefficient field. A nonzero scalar-valued obstruction has a two-dimensional kernel, and if it
annihilates the actual twisted normal quotient image, a literal homogeneous quadratic cannot
lift. The actual geometric obstruction and its nonvanishing are still upstream hypotheses. -/
namespace EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open AlgebraicGeometry.Scheme.Modules
open EPIPaperI.OriginalBinaryHomTwistedSections
open EPIPaperI.OriginalBinaryQuadraticTwistedReadback (actualTwistedQuotient qSection)
open EPIPaperI.OriginalBinaryPolynomialTwisting
  (globalToTwistingSheaf_surjective original_binary_missing_literal_quadratic)
open EPIPaperISexticProj (literalSourceGrade_finrank)
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

theorem original_binary_global_twisting_section_injective (d : ℕ) :
    Function.Injective (Proj.toTwistingSheaf (G K) (rfl : (d : ℤ) = d) ⊤) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro F hF
  let U : (J K).Opens := Proj.basicOpen (G K) (MvPolynomial.X (0 : Fin 2))
  have hX : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ∈ G K 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K 0)
  have e := congrArg ((Proj.twistingSheaf (G K) (d : ℤ)).presheaf.map
      (homOfLE (le_top (a := U))).op) hF
  rw [Proj.res_toTwistingSheaf, map_zero, Proj.toTwistingSheaf_eq_const,
    Proj.twistingSheaf.const_eq_zero_iff
      (HomogeneousIdeal.mem_irrelevant_of_mem (G K) Nat.zero_lt_one hX)] at e
  obtain ⟨a,ha⟩ := e
  exact Subtype.ext (((MvPolynomial.isRegular_X (n := (0 : Fin 2)) (R := K)).pow a
    ).left.mul_left_eq_zero_iff.mp ha)

def actualOriginalBinaryHomogeneousGroundSections (d : ℕ) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    G K d ≃ₗ[K] Γ(L K (d : ℤ),⊤) := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let e := AddEquiv.ofBijective (Proj.toTwistingSheaf (G K) (rfl : (d : ℤ) = d) ⊤)
    ⟨original_binary_global_twisting_section_injective K d,globalToTwistingSheaf_surjective K d⟩
  refine {toEquiv := e.toEquiv, map_add' := e.map_add, map_smul' := ?_}
  intro c F
  change Proj.toTwistingSheaf (G K) (rfl : (d : ℤ) = d) ⊤ (c • F) =
    c • Proj.toTwistingSheaf (G K) (rfl : (d : ℤ) = d) ⊤ F
  rw [base_smul_globalSections]
  exact (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf (G K) rfl c F).symm

theorem actualOriginalBinaryHomogeneousGroundSections_apply {d : ℕ} (F : G K d) :
    actualOriginalBinaryHomogeneousGroundSections K d F =
      Proj.toTwistingSheaf (G K) (rfl : (d : ℤ) = d) ⊤ F := rfl

theorem original_binary_global_twisting_finite_finrank (d : ℕ) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    Module.Finite K Γ(L K (d : ℤ),⊤) ∧ Module.finrank K Γ(L K (d : ℤ),⊤) = d+1 := by
  intro X overX
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  let _ : Module.Finite K ↥(G K d) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K d)
  let e := actualOriginalBinaryHomogeneousGroundSections K d
  exact ⟨Module.Finite.equiv e,e.finrank_eq.symm.trans (literalSourceGrade_finrank K d)⟩

theorem original_binary_quadratic_obstruction_hyperplane :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∀ (δ : Γ(L K 2,⊤) →ₗ[K] K), δ ≠ 0 →
      Module.finrank K Γ(L K 2,⊤) = 3 ∧ Module.finrank K δ.ker = 2 ∧
      ∃ (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2), δ (qSection K Q hQ) ≠ 0 := by
  intro X overX δ hδ
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  classical
  obtain ⟨hFinite,hDim⟩ := original_binary_global_twisting_finite_finrank K 2
  let _ : Module.Finite K Γ(L K 2,⊤) := hFinite
  have hnon : ∃ x : Γ(L K 2,⊤), δ x ≠ 0 := by
    by_contra! h
    exact hδ (LinearMap.ext fun x => h x)
  obtain ⟨x,hx⟩ := hnon
  have hs : Function.Surjective δ := by
    intro y
    refine ⟨(y / δ x) • x,?_⟩
    exact (δ.map_smul (y / δ x) x).trans (div_mul_cancel₀ y hx)
  have hr : Module.finrank K δ.range = 1 := by
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self]
  have hDim' : Module.finrank K Γ(L K 2,⊤) = 3 := hDim
  have hk₀ : Module.finrank K δ.range + Module.finrank K δ.ker =
      Module.finrank K Γ(L K 2,⊤) := δ.finrank_range_add_finrank_ker
  have hk : 1 + Module.finrank K δ.ker = 3 :=
    (congrArg (fun n : ℕ => n + Module.finrank K δ.ker) hr).symm.trans (hk₀.trans hDim')
  obtain ⟨Q,hQ⟩ := globalToTwistingSheaf_surjective K 2 x
  refine ⟨hDim',by omega,Q.1,Q.2,?_⟩
  intro hz
  exact hx ((congrArg (fun s : Γ(L K 2,⊤) => δ s) hQ).symm.trans hz)

theorem original_binary_obstruction_missing_twisted_quotient
    (N : (J K).Modules) (p : N ⟶ O K) :
    let X := J K
    let _ : X.Over (Spec (CommRingCat.of K)) := ⟨Proj.toSpecCoeff (R := K) (G K)⟩
    ∀ (δ : Γ(L K 2,⊤) →ₗ[K] K), δ ≠ 0 →
      (∀ s : Γ(T K N (L K 2),⊤), δ ((actualTwistedQuotient K p).app ⊤ s) = 0) →
      ∃ (Q : MvPolynomial (Fin 2) K) (hQ : Q ∈ G K 2),
        ¬ ∃ s : Γ(T K N (L K 2),⊤), (actualTwistedQuotient K p).app ⊤ s = qSection K Q hQ := by
  intro X overX δ hδ hAnn
  let _ : X.Over (Spec (CommRingCat.of K)) := overX
  have hNot : ¬ Function.Surjective (fun s : Γ(T K N (L K 2),⊤) =>
      (actualTwistedQuotient K p).app ⊤ s) := by
    intro hs
    apply hδ
    ext x
    obtain ⟨s,hsx⟩ := hs x
    exact (congrArg (fun z : Γ(L K 2,⊤) => δ z) hsx).symm.trans (hAnn s)
  exact original_binary_missing_literal_quadratic K
    (fun s : Γ(T K N (L K 2),⊤) => (actualTwistedQuotient K p).app ⊤ s) hNot

end
end EPIPaperI.OriginalBinaryQuadraticObstructionHyperplane
