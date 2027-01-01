import BiranIIJetAction

/-! Recover the binary pullback for all four matrix entries, including
    singular matrices, from the Hasse expansion at the second column. -/
namespace BiranII
open Module LinearMap Polynomial
noncomputable section
variable {K : Type*} [Field K] {k : ℕ}

def changeColumns (p w : K × K) : (K × K) →ₗ[K] (K × K) :=
  ((LinearMap.snd K K K).smulRight p) + ((LinearMap.fst K K K).smulRight w)

def binaryColumns (p w : K × K) (k : ℕ) : Layer K k →ₗ[K] Layer K k :=
  LinearMap.pi fun i : Fin (k+1) => (valueMap K i.val w).comp (hasseLayer p k i.val)

theorem binary_chart (p w : K × K) (c : Layer K k) :
    polynomialChart K (k+1) (binaryColumns p w k c) = restrictLine p w c := by
  ext j
  by_cases h : j < k+1
  · exact (polynomialChart_coeff (binaryColumns p w k c) ⟨j,h⟩).trans (hasseLayer_line p w c j).symm
  have d : polynomialChart K (k+1) (binaryColumns p w k c) ∈ degreeLT K (k+1) :=
    ((degreeLTEquiv K (k+1)).symm (binaryColumns p w k c)).property
  rw [coeff_eq_zero_of_degree_lt ((mem_degreeLT.mp d).trans_le (Nat.cast_le.mpr (le_of_not_gt h))),
    hasseLayer_line,high_jet _ (show k < j by omega)]
  exact (valueMap K j w).map_zero.symm

theorem top_hasse (p : K × K) (c : Layer K k) : hasseLayer p k k c = c := by
  funext j
  change (∑ i, c i • deltaJet p i.val i.rev.val k) j = _
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [deltaJet,digit]
  · intro i _ ne
    simp only [Pi.smul_apply,smul_eq_mul,deltaJet]
    by_cases e : i.val < j.val
    · rw [digit_vanish _ e,zero_mul,mul_zero]
    · have a := rev_total i
      have b := rev_total j
      have f : i.val ≠ j.val := fun q => ne (Fin.ext q)
      rw [digit_vanish _ (show i.rev.val < j.rev.val by omega),mul_zero,mul_zero]
  · simp

end
end BiranII
