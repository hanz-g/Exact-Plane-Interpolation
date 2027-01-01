import V04PointJetMarkedRank
import V04PointJetParameterSaturation

namespace PlanarI.V04.PointJet
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {σ F : Type*} [Field F]

/-- Distinct affine points give distinct evaluation ideals. -/
theorem pointIdeal_ne_of_ne {a b : σ → F} (h : a ≠ b) :
    pointIdeal a ≠ pointIdeal b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  intro he
  have hs : pointParameter a i ∈ pointIdeal b := he ▸ pointParameter_mem a i
  change MvPolynomial.eval b (X i - C (a i)) = 0 at hs
  rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hs
  exact hi hs.symm

/-- The single fat-point ideal downstairs, with prescribed powers at the
distinct affine marks. No independence assumption on the jets is used. -/
def markedFatPointIdeal {ι : Type*} [Fintype ι] (a : ι → σ → F) (n : ι → ℕ) :
    Ideal (MvPolynomial σ F) :=
  ∏ t, pointIdeal (a t) ^ n t

theorem mem_markedFatPointIdeal_iff {ι : Type*} [Fintype ι]
    (a : ι → σ → F) (ha : Function.Injective a) (n : ι → ℕ) (p : MvPolynomial σ F) :
    p ∈ markedFatPointIdeal a n ↔ ∀ t, p ∈ pointIdeal (a t) ^ n t := by
  classical
  have hp : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => IsCoprime (pointIdeal (a i) ^ n i) (pointIdeal (a j) ^ n j)) := by
    intro i _ j _ hij
    exact (Ideal.isCoprime_of_isMaximal (pointIdeal_ne_of_ne (ha.ne hij))).pow
  unfold markedFatPointIdeal
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := fun t => pointIdeal (a t) ^ n t) hp]
  simp only [Finset.mem_univ, iInf_pos, Ideal.mem_iInf]

namespace Triangular
/-- An independent interface connecting the signed-clipped ten-point jet map
to the single actual downstairs ideal of those marked fat points. -/
theorem markedJets_ker_iff_fatPointIdeal (a : Fin 10 → Fin 2 → F)
    (ha : Function.Injective a) (d : ℕ) (c : Fin 10 → ℤ) (v : Index (d+1) → F) :
    v ∈ LinearMap.ker (markedJets a d c) ↔
      polynomialOfVector (d+1) v ∈ markedFatPointIdeal a (fun t => (c t).toNat) :=
  (markedJets_ker_iff a d c v).trans
    (mem_markedFatPointIdeal_iff a ha _ (polynomialOfVector (d+1) v)).symm
end Triangular

end
end PlanarI.V04.PointJet
