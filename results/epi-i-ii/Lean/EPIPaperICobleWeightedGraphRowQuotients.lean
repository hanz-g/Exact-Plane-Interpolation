import EPIPaperICobleWeightedPolynomialSubspace
import EPIProductTwistCoefficientBoxDegree
import EPIPaperICobleWCanonicalGraphRowExpansion
import EPIPaperICobleWBranchGraphRowMarkedDivisibility
import Mathlib.RingTheory.Polynomial.Basic

/-! A weighted polynomial's j-th literal graph row is divisible by
the marked product to power t−2j. Its unique quotient lies in
degreeLT(h+2(q−j)+1−N(t−2j)), including the genuine zero space when
the divisor degree exceeds the row degree bound. -/
noncomputable section
namespace EPI.CobleWeightedPolynomialSubspace
open EPIPaperI.CobleWBranchSeries EPI.ProductTwistCoefficientBox
open scoped Polynomial BigOperators
set_option autoImplicit false
universe u w
variable (K : Type u) [Field K] {I : Type w} [Fintype I]

def markedGraphPolynomial (a : I → K) : K[X] :=
  ∏ i : I, (Polynomial.X-Polynomial.C (a i))

theorem markedGraphPolynomial_ne_zero (a : I → K) : markedGraphPolynomial K a ≠ 0 := by
  unfold markedGraphPolynomial
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (a i))

theorem markedGraphPolynomial_natDegree (a : I → K) :
    (markedGraphPolynomial K a).natDegree = Fintype.card I := by
  unfold markedGraphPolynomial
  rw [Polynomial.natDegree_prod (s := Finset.univ) (f := fun i : I =>
    Polynomial.X - Polynomial.C (a i)) (fun i _ => Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.natDegree_X_sub_C,Finset.sum_const,nsmul_eq_mul,mul_one,Fintype.card,Nat.cast_id]

abbrev graphRowQuotientDimension (h q t n : ℕ) (j : Fin (q+1)) : ℕ :=
  h+2*(q-j.val)+1-n*(t-2*j.val)

theorem exists_weighted_graph_row_quotient
    (a : I → K) (ha : Function.Injective a) (h q t : ℕ)
    (f : weightedPolynomialSubspace K a h q t) (j : Fin (q+1)) :
    ∃ b : Polynomial.degreeLT K (graphRowQuotientDimension h q t (Fintype.card I) j),
      originalCanonicalGraphRows K q f.val j =
        (markedGraphPolynomial K a)^(t-2*j.val)*b.val := by
  obtain ⟨hf,hCoe⟩ := (mem_coefficientBox_iff_degree_bounds K h q f.val).mp f.property.1
  let rows := originalCanonicalGraphRows K q f.val
  have hr : originalGraphExpandedPolynomial K q rows = f.val :=
    original_graph_canonical_rows_reconstruct K q f.val hf
  have hOrder (i : I) :
      (branchParameter K)^t ∣ branchSeriesMap K (a i) (originalGraphExpandedPolynomial K q rows) := by
    rw [hr]
    exact f.property.2 i
  obtain ⟨b,hb⟩ := branchGraphRows_divisible_by_marked_product K a ha q t rows hOrder j
  have hb' : rows j = markedGraphPolynomial K a ^ (t-2*j.val)*b := hb
  have hDeg := original_graph_canonical_row_degree_bound K h q f.val hf hCoe j
  have hMem : b ∈ Polynomial.degreeLT K (graphRowQuotientDimension h q t (Fintype.card I) j) := by
    apply Polynomial.mem_degreeLT.mpr
    by_cases hb₀ : b=0
    · rw [hb₀,Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · change (rows j).natDegree ≤ h+2*(q-j.val) at hDeg
      rw [hb',Polynomial.natDegree_mul (pow_ne_zero _ (markedGraphPolynomial_ne_zero K a)) hb₀,
        Polynomial.natDegree_pow,markedGraphPolynomial_natDegree] at hDeg
      apply (Polynomial.natDegree_lt_iff_degree_lt hb₀).mp
      dsimp [graphRowQuotientDimension]
      have hh : Fintype.card I*(t-2*j.val)+b.natDegree ≤ h+2*(q-j.val) := by
        simpa only [Nat.mul_comm] using hDeg
      omega
  exact ⟨⟨b,hMem⟩,hb'⟩

end EPI.CobleWeightedPolynomialSubspace
