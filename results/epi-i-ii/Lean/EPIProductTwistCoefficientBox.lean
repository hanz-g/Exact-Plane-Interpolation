import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Lean.Elab.Tactic.Omega

/-! The exact vector space of polynomials with a rectangular support,
and its use as a finite-dimensional target for actual chart readback. -/
noncomputable section
open scoped Polynomial BigOperators

namespace EPI.ProductTwistCoefficientBox
universe u v
variable (K : Type u) [Field K]

private def doubleCoeff (i j : ℕ) : (K[X])[X] →ₗ[K] K where
  toFun p := (p.coeff j).coeff i
  map_add' p f := by
    change ((p + f).coeff j).coeff i = (p.coeff j).coeff i + (f.coeff j).coeff i
    rw [Polynomial.coeff_add, Polynomial.coeff_add]
  map_smul' c p := by
    change ((c • p).coeff j).coeff i = c • (p.coeff j).coeff i
    exact (congrArg (fun a : K[X] => a.coeff i)
      (AddMonoidAlgebra.coeff_smul_apply c p j)).trans
        (AddMonoidAlgebra.coeff_smul_apply c (p.coeff j) i)

def coefficientBox (h q : ℕ) : Submodule K (K[X])[X] where
  carrier := {p | ∀ i j : ℕ, h < i ∨ q < j → doubleCoeff K i j p = 0}
  zero_mem' := fun i j _ => (doubleCoeff K i j).map_zero
  add_mem' := fun hp hp' i j hout =>
    ((doubleCoeff K i j).map_add _ _).trans
      (by rw [hp i j hout, hp' i j hout, zero_add])
  smul_mem' := fun c _ hp i j hout =>
    ((doubleCoeff K i j).map_smul c _).trans
      (by rw [hp i j hout, smul_zero])

theorem mem_coefficientBox_iff {h q : ℕ} (p : (K[X])[X]) :
    p ∈ coefficientBox K h q ↔ ∀ i j : ℕ, h < i ∨ q < j → (p.coeff j).coeff i = 0 :=
  Iff.rfl

abbrev Grid (h q : ℕ) := Fin (h+1) × Fin (q+1)

private def gridCoefficients (h q : ℕ) : coefficientBox K h q →ₗ[K] (Grid h q → K) where
  toFun p w := doubleCoeff K w.1 w.2 p.val
  map_add' p r := by
    funext w
    exact (doubleCoeff K w.1 w.2).map_add p.val r.val
  map_smul' c p := by
    funext w
    exact (doubleCoeff K w.1 w.2).map_smul c p.val

private theorem gridCoefficients_injective (h q : ℕ) :
    Function.Injective (gridCoefficients K h q) := by
  intro p f he
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  by_cases hi : i < h+1
  · by_cases hj : j < q+1
    · exact congrFun he (⟨i,hi⟩,⟨j,hj⟩)
    · exact (p.property i j (Or.inr (by omega))).trans
        (f.property i j (Or.inr (by omega))).symm
  · exact (p.property i j (Or.inl (by omega))).trans
      (f.property i j (Or.inl (by omega))).symm

private def boxMonomial (i j : ℕ) (a : K) : (K[X])[X] :=
  Polynomial.monomial j (Polynomial.monomial i a)

private theorem boxMonomial_hit (i j : ℕ) (a : K) :
    doubleCoeff K i j (boxMonomial K i j a) = a := by
  change ((Polynomial.monomial j (Polynomial.monomial i a)).coeff j).coeff i = a
  rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, Polynomial.coeff_monomial, Finsupp.single_eq_same]

private theorem boxMonomial_miss (i j i' j' : ℕ) (a : K)
    (h : i ≠ i' ∨ j ≠ j') :
    doubleCoeff K i j (boxMonomial K i' j' a) = 0 := by
  change ((Polynomial.monomial j' (Polynomial.monomial i' a)).coeff j).coeff i = 0
  by_cases hj : j = j'
  · have hi := h.resolve_right (fun hne => hne hj)
    rw [hj, Polynomial.coeff_monomial, Finsupp.single_eq_same, Polynomial.coeff_monomial,
      Finsupp.single_eq_of_ne hi]
  · rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hj, Polynomial.coeff_zero]

private def reconstruct (h q : ℕ) (a : Grid h q → K) : (K[X])[X] :=
  ∑ w, boxMonomial K w.1 w.2 (a w)

private theorem reconstruct_mem (h q : ℕ) (a : Grid h q → K) :
    reconstruct K h q a ∈ coefficientBox K h q := by
  change ∀ i j : ℕ, h < i ∨ q < j → doubleCoeff K i j (reconstruct K h q a) = 0
  intro i j h'
  rw [reconstruct, map_sum]
  apply Finset.sum_eq_zero
  intro w _
  apply boxMonomial_miss
  rcases h' with hi | hj
  · have h₀ := w.1.isLt
    exact Or.inl (by omega)
  · have h₀ := w.2.isLt
    exact Or.inr (by omega)

private theorem gridCoefficients_surjective (h q : ℕ) :
    Function.Surjective (gridCoefficients K h q) := by
  intro a
  refine ⟨⟨reconstruct K h q a, reconstruct_mem K h q a⟩, ?_⟩
  funext w
  change doubleCoeff K w.1 w.2 (reconstruct K h q a) = a w
  rw [reconstruct, map_sum, Finset.sum_eq_single w]
  · exact boxMonomial_hit K w.1 w.2 (a w)
  · intro b _ hb
    apply boxMonomial_miss
    by_cases hi : (w.1 : ℕ) = (b.1 : ℕ)
    · right
      intro hj
      exact hb (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))
    · exact Or.inl hi
  · intro hn
    exact (hn (Finset.mem_univ w)).elim

/-- The equivalence is the actual double coefficient assignment. -/
def coefficientBoxLinearEquiv (h q : ℕ) :
    coefficientBox K h q ≃ₗ[K] (Grid h q → K) :=
  LinearEquiv.ofBijective (gridCoefficients K h q)
    ⟨gridCoefficients_injective K h q, gridCoefficients_surjective K h q⟩

theorem coefficientBoxLinearEquiv_apply (h q : ℕ) (p : coefficientBox K h q) (w : Grid h q) :
    coefficientBoxLinearEquiv K h q p w = (p.val.coeff w.2).coeff w.1 := rfl

theorem coefficientBox_finrank (h q : ℕ) :
    Module.finrank K (coefficientBox K h q) = (h+1)*(q+1) := by
  rw [(coefficientBoxLinearEquiv K h q).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Genuine sections can use this once their same chart readback is
linear and injective and the two geometric transitions are proved. -/
theorem finite_dim_and_finrank_le_of_injective_chart
    {M : Type v} [AddCommGroup M] [Module K M]
    (h q : ℕ) (c : M →ₗ[K] (K[X])[X]) (hc : Function.Injective c)
    (hb : ∀ s : M, ∀ i j : ℕ, h < i ∨ q < j → ((c s).coeff j).coeff i = 0) :
    FiniteDimensional K M ∧ Module.finrank K M ≤ (h+1)*(q+1) := by
  let c' := c.codRestrict (coefficientBox K h q) (fun s => (mem_coefficientBox_iff K (c s)).mpr (hb s))
  let f := (coefficientBoxLinearEquiv K h q).toLinearMap.comp c'
  have hf : Function.Injective f := (coefficientBoxLinearEquiv K h q).injective.comp
    (fun _ _ he => hc (congrArg (fun p : coefficientBox K h q => p.val) he))
  refine ⟨FiniteDimensional.of_injective f hf, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  change Module.finrank K M ≤ Module.finrank K ((Fin (h+1) × Fin (q+1)) → K) at hle
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] using hle

end EPI.ProductTwistCoefficientBox
