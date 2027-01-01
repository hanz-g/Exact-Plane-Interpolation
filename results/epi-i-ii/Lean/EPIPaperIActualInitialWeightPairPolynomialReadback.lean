import EPIPaperIActualInitialWeightProductCoefficients
import EPIPaperIActualInitialWeightIdealRemainderShift

/-! Concrete local polynomial presentation of the original weighted
quotient, using the already strict Veronese/remainder equalities and the
official quasi-regular coefficient criterion. No actual global chart
existence or marking identification is presumed here. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open MvPolynomial RingTheory.Sequence Module
set_option autoImplicit false
universe u
variable {R : Type u} [CommRing R]

/-- The two actual thickened-center coordinates, in the fixed order
x,t^ν. All subsequent evaluation statements use this pair. -/
def initialWeightPair (x t : R) (ν : ℕ) : Fin 2 → R :=
  fun i ↦ ([x,t^ν] : List R)[i]

private theorem pairOfList (x y : R) :
    Ideal.ofList [x,y] = Ideal.span ({x,y} : Set R) := by
  have h : {z : R | z ∈ ([x,y] : List R)} = ({x,y} : Set R) := by
    ext z
    simp
  exact congrArg Ideal.span h

private theorem pairSpan (x t : R) (ν : ℕ) :
    Ideal.span (Set.range (initialWeightPair x t ν)) =
      Ideal.span ({x,t^ν} : Set R) :=
  (Ideal.ofList_eq_span_range_getElem [x,t^ν]).symm.trans (pairOfList x (t^ν))

private theorem pairRegularPower (x t : R) (ν : ℕ)
    (hreg : IsWeaklyRegular R [x,t]) : IsWeaklyRegular R [x,t^ν] := by
  obtain ⟨hx,ht⟩ := (isWeaklyRegular_cons_iff R x [t]).mp hreg
  refine (isWeaklyRegular_cons_iff R x [t^ν]).mpr ⟨hx,?_⟩
  rw [isWeaklyRegular_singleton_iff] at ht ⊢
  exact ht.pow ν

private theorem pairOfList_le (x t : R) (ν : ℕ) (hν : 0 < ν) :
    Ideal.ofList [x,t^ν] ≤ Ideal.span ({x,t} : Set R) := by
  rw [pairOfList]
  apply Ideal.span_le.mpr
  intro z hz
  rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with hz | hz
  · rw [hz]
    exact Ideal.subset_span (by simp)
  · rw [hz]
    exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) ν hν

/-- Every actual homogeneous polynomial in the two thickened-center
coordinates gives a section of the original weighted level. -/
theorem initialWeightPair_homogeneous_eval_mem (x t : R) (ν m r : ℕ)
    (F : MvPolynomial (Fin 2) R) (hF : F.IsHomogeneous m) :
    t^r * F.eval (initialWeightPair x t ν) ∈ initialWeightIdeal x t ν (ν*m+r) := by
  have h : F.eval (initialWeightPair x t ν) ∈
      (Ideal.span (Set.range (initialWeightPair x t ν)))^m :=
    (Ideal.mem_span_pow_iff_exists_isHomogeneous (initialWeightPair x t ν) _).mpr
      ⟨F,hF,rfl⟩
  rw [pairSpan,← initialWeightIdeal_block_power_eq x t ν m] at h
  have ht : t^r ∈ initialWeightIdeal x t ν r := by
    simpa only [pow_zero,one_mul] using monomial_mem_initialWeightIdeal x t ν r 0 r (by simp)
  have h' := initialWeightIdeal_mul_le x t ν r (ν*m) (Ideal.mul_mem_mul ht h)
  simpa only [Nat.add_comm r (ν*m)] using h'

/-- The original weighted quotient admits every actual numerator
representative as a homogeneous polynomial in the same pair, after
the factor t^r is restored. -/
theorem initialWeightPair_homogeneous_eval_lift (x t : R) (ν m r : ℕ)
    (hr : r < ν) (b : R) (hb : b ∈ initialWeightIdeal x t ν (ν*m+r)) :
    ∃ F : MvPolynomial (Fin 2) R, F.IsHomogeneous m ∧
      b-t^r * F.eval (initialWeightPair x t ν) ∈ initialWeightIdeal x t ν (ν*m+r+1) := by
  obtain ⟨a,ha,hb'⟩ := initialWeightIdeal_remainder_shift_lift x t ν m r hr b hb
  rw [initialWeightIdeal_block_power_eq x t ν m,← pairSpan x t ν] at ha
  obtain ⟨F,hF,hFa⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous
    (initialWeightPair x t ν) a).mp ha
  exact ⟨F,hF,hFa.symm ▸ hb'⟩

/-- Two original weighted homogeneous representatives agree in the
actual weight quotient precisely when their coefficient reductions in
the actual curve ring R/(x,t) coincide. The same t^r, x and t^ν occur. -/
theorem initialWeightPair_homogeneous_eval_same_iff (x t : R) (ν m r : ℕ)
    (hr : r < ν) (hreg : IsWeaklyRegular R [x,t])
    (F G : MvPolynomial (Fin 2) R) (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m) :
    t^r*(F.eval (initialWeightPair x t ν)-G.eval (initialWeightPair x t ν)) ∈
      initialWeightIdeal x t ν (ν*m+r+1) ↔
      F.map (Ideal.Quotient.mk (Ideal.span ({x,t} : Set R))) =
        G.map (Ideal.Quotient.mk (Ideal.span ({x,t} : Set R))) := by
  rw [initialWeightIdeal_remainder_shift_mem_iff x t ν m r hr hreg,
    initialWeightIdeal_block_next_eq x t ν m ((Nat.zero_le r).trans_lt hr)]
  rw [← pairOfList x (t^ν)]
  exact initialWeight_product_eval_same_iff (pairRegularPower x t ν hreg)
    (Ideal.span ({x,t} : Set R)) (pairOfList_le x t ν ((Nat.zero_le r).trans_lt hr)) m F G hF hG

end EPIPaperI.ActualInitialWeightIdeals
