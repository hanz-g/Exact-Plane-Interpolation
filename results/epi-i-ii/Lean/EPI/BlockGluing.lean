import EPI.Blocks

/-! From just the tests at unions of blocks to the actual gluing bounds. -/
namespace EPI.Blocks
open BiranII Module LinearMap EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false

section Inner
variable {K α : Type*} [Field K] [Fintype α] {n : α → ℕ} {q : α → K × K} {k : ℕ}

theorem no_excess (hc : critical (jetLength n) k) (up : planeExact n q (k+1)) :
    bubbleExcess n q k = 0 := by
  rw [bubbleExcess,previous_sites,range_eq_top.mpr (space_onto n q _ hc.2.le up),
    finrank_top,target_dimension,Nat.sub_self]

theorem from_tests [CharZero K] (hc : critical (jetLength n) k)
    (h : CriticalPrime n k) :
    ∃ q : α → K × K, Function.Injective q ∧
      planeDim n q k = 0 ∧ bubbleExcess n q k = 0 := by
  obtain ⟨_,⟨q,hq⟩,he⟩ := critical_principal (K := K) hc h
  obtain ⟨inj,all⟩ := he q hq
  exact ⟨q,inj,(all k).trans (Nat.sub_eq_zero_of_le hc.1),no_excess hc (all (k+1))⟩
end Inner

variable {K A V U ι τ : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι] [DecidableEq ι] [DecidableEq τ] {J : ι → Type*} [∀ i, Fintype (J i)]
  (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A) (T : Frame K A)
  (u : ι → U) (k : ι → ℕ) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → K × K)
  (b : ι → τ)

/-- The signed inner cost. The first subtraction can be negative. -/
def cost (i : ι) : ℤ :=
  ((jetLength (n i) : ℤ) - tri (k i)) + planeDim (n i) (p i) (k i) -
    bubbleExcess (n i) (p i) (k i)

omit [Fintype ι] in
theorem faces_supermod (ht : ∀ z, cotangentSpan T (ev z)) :
    supermod (outerFace ev C u k) := by
  rw [← traced_faces ev C T u k ht]
  exact outer_supermod _

theorem budget_iff (ht : ∀ z, cotangentSpan T (ev z))
    (hc : ∀ i j, b i = b j → cost k n p i = cost k n p j)
    (hh : ∀ I J, blockCount b I = blockCount b J → outerFace ev C u k I = outerFace ev C u k J)
    (B : ℤ) :
    replacementBudget ev C u n p k B ↔
      ∀ s : Finset τ, defectValue ev C u k n p (lift b s) ≤ B := by
  rw [budget_formula]
  exact all_iff_lift b hc hh (faces_supermod ev C T u k ht) B

theorem frames_iff (ht : ∀ z, cotangentSpan T (ev z))
    (hc : ∀ i j, b i = b j → cost k n p i = cost k n p j)
    (hh : ∀ I J, blockCount b I = blockCount b J → outerFace ev C u k I = outerFace ev C u k J)
    (B : ℤ) :
    maximumAt (defectValue ev C u k n p) B ↔
      maximumAt (fun s => defectValue ev C u k n p (lift b s)) B :=
  max_iff_lift b hc hh (faces_supermod ev C T u k ht) B

/-- The same union-of-blocks maximum controls a general actual tuple and
computes the matching dimension on an open set of independent frames. -/
theorem defect_chart_blocks [IsDomain A] [Nonempty U]
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z)) (hp : ∀ i, Function.Injective (p i))
    (hc : ∀ i j, b i = b j → cost k n p i = cost k n p j)
    (hh : ∀ I J, blockCount b I = blockCount b J → outerFace ev C u k I = outerFace ev C u k J)
    (χ : ℤ) (e : χ ≤ finrank K V) :
    ∃ B : ℤ, maximumAt (fun s => defectValue ev C u k n p (lift b s)) B ∧
      generalFrames (fun g => centreCount ev C T u k n p g = B) ∧
      principalOn (chartEval ev) (fun y : (Σ i, J i) → U =>
        Function.Injective y ∧ max (χ - ∑ i, (jetLength (n i) : ℤ)) 0 ≤
          (finrank K (fatAtMany ev C (allOrders n) y) : ℤ) ∧
          (finrank K (fatAtMany ev C (allOrders n) y) : ℤ) ≤ B) := by
  obtain ⟨B,mx,openSet⟩ := defect_chart ev C T u k n p sep ht hp χ e
  obtain ⟨P,hP,he⟩ := actual_general ev C T u k n p ht
  exact ⟨B,(frames_iff ev C T u k n p b ht hc hh B).mp mx,
    ⟨P,hP,fun g hg => unique_max_value (he g hg) mx⟩,openSet⟩

/-- In the critical case the inner points are outputs, not hypotheses.
The outer chart need only be checked at unions of whole blocks. -/
theorem exact_of_block_tests [IsDomain A] [Nonempty U]
    (sep : ∀ a, (∀ z, ev z a = 0) → a = 0)
    (ht : ∀ z, cotangentSpan T (ev z))
    (hk : ∀ i, critical (jetLength (n i)) (k i))
    (hinner : ∀ i, CriticalPrime (n i) (k i))
    (hc : ∀ i j, b i = b j →
      (jetLength (n i) : ℤ) - tri (k i) = (jetLength (n j) : ℤ) - tri (k j))
    (hh : ∀ I J, blockCount b I = blockCount b J → outerFace ev C u k I = outerFace ev C u k J)
    (χ : ℤ) (e : χ ≤ finrank K V)
    (ho : ∀ s : Finset τ, outerFace ev C u k (lift b s) ≤
      max (χ - ∑ i, (jetLength (n i) : ℤ)) 0 +
        ∑ i ∈ Finset.univ \ lift b s, ((jetLength (n i) : ℤ) - tri (k i))) :
    (∃ q : ∀ i, J i → K × K, (∀ i, Function.Injective (q i)) ∧
      generalFrames (fun g => centreCount ev C T u k n q g =
        max (χ - ∑ i, (jetLength (n i) : ℤ)) 0)) ∧
    principalOn (chartEval ev) (fun y : (Σ i, J i) → U =>
      Function.Injective y ∧ (finrank K (fatAtMany ev C (allOrders n) y) : ℤ) =
        max (χ - ∑ i, (jetLength (n i) : ℤ)) 0) := by
  choose q inj lo up using fun i => from_tests (K := K) (hk i) (hinner i)
  have hcost : ∀ i j, b i = b j → cost k n q i = cost k n q j := by
    intro i j hij
    simp only [cost,lo,up,Nat.cast_zero,add_zero,sub_zero]
    exact hc i j hij
  obtain ⟨B,mx,frames,P,⟨x,hx⟩,openSet⟩ :=
    defect_chart_blocks ev C T u k n q b sep ht inj hcost hh χ e
  obtain ⟨s,hs⟩ := mx.2
  have test := ho s
  simp only [defectValue,defects,corner,lo,up,Nat.cast_zero,Finset.sum_const_zero,
    add_zero] at hs
  have bounds := openSet x hx
  have equality : B = max (χ - ∑ i, (jetLength (n i) : ℤ)) 0 := by omega
  refine ⟨⟨q,inj,by rw [← equality];exact frames⟩,P,⟨x,hx⟩,fun y hy => ?_⟩
  exact ⟨(openSet y hy).1,le_antisymm
    ((openSet y hy).2.2.trans_eq equality) (openSet y hy).2.1⟩

end
end EPI.Blocks
