import BiranIINativeMatrixMovedTraceInvariants
import BiranIINativeTopJetTraceSelection

/-! Actual matching minimum on the true nonempty matrix big cell.
The original chosen motion is realized by literal matrix coordinates.
Every big-cell tuple has the same fixed marked inner defects, so the
already proved universal corner lower bound applies to its true
matching sections. This does not introduce an abstract family
transversality premise. -/
namespace BiranII.NativeMatrixMovedMatchingMinimum
open BiranII BiranII.NativeTopJetTraceMotion BiranII.NativeTopJetTraceSelection
open BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedTraceInvariants
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {J : ι → Type w}
variable [∀ i, Fintype (J i)]
variable {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable (d : ι → ℕ) (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k)
variable (r : ∀ i, V →ₗ[k] Layer k (d i))

def matrixMovedSeamDim (q : MotionVariable ι → k) : ℕ :=
  finrank k (multiSeam r
    (fun i => topJetTrace (n i) (fun a => matrixMovedPoint q i (p i a)) (d i)))

def fixedTraceBeta (i : ι) : ℕ :=
  finrank k (ker (topJetTrace (n i) (p i) (d i)))

def fixedTraceCodim (i : ι) : ℕ :=
  codim (range (topJetTrace (n i) (p i) (d i)))

omit [DecidableEq ι] in
theorem actual_matrix_moved_seam_dim_big_cell
    (q : MotionVariable ι → k) (hq : originalMotionBigCell q) :
    matrixMovedSeamDim d n p r q =
      (∑ i, fixedTraceBeta d n p i) +
      finrank k (accepted r
        (fun i => range (topJetTrace (n i) (fun a => matrixMovedPoint q i (p i a)) (d i)))
        Finset.univ) := by
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  have hb : (∑ i, finrank k
      (ker (topJetTrace (n i) (fun a => matrixMovedPoint q i (p i a)) (d i)))) =
      ∑ i, fixedTraceBeta d n p i :=
    Finset.sum_congr rfl (fun i _ => (actual_matrix_moved_trace_invariants (n i) (p i) (d i) q hq i).1)
  unfold matrixMovedSeamDim
  rw [multi_dim,hb]

theorem actual_original_matrix_matching_minimum_on_big_cell :
    ∃ q : MotionVariable ι → k, originalMotionBigCell q ∧
      bestCorner (outerCount r) (fun i => (fixedTraceCodim d n p i : ℤ))
        Finset.univ ∅ ((matrixMovedSeamDim d n p r q : ℤ) - ∑ i, (fixedTraceBeta d n p i : ℤ)) ∧
      ∀ q' : MotionVariable ι → k, originalMotionBigCell q' →
        matrixMovedSeamDim d n p r q ≤ matrixMovedSeamDim d n p r q' := by
  classical
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  let D := actualMovedTopJetTraceImages n p d
  let c := fixedTraceCodim d n p
  have hSel (i : ι) : selects D c i := actual_top_jet_trace_selectability n p d i
  obtain ⟨W,hW,hBest⟩ := independent_restrictions r D c hSel
  have hMotion (i : ι) : ∃ a b t : k, ∃ ht : t ≠ 0,
      W i = range (topJetTrace (n i) (movedJetMarks (p i) a b t ht) (d i)) :=
    (hW i).1
  choose a b t ht hMotion using hMotion
  let q := originalMotionMatrix a b t
  have hq : originalMotionBigCell q := actual_original_motion_matrix_big_cell a b t ht
  have hRange (i : ι) :
      range (topJetTrace (n i) (fun a' => matrixMovedPoint q i (p i a')) (d i)) = W i := by
    have hp : (fun a' => matrixMovedPoint q i (p i a')) =
        movedJetMarks (p i) (a i) (b i) (t i) (ht i) := by
      funext a'
      exact actual_original_motion_matrix_point_readback a b t ht i (p i a')
    rw [hp]
    exact (hMotion i).symm
  have hDim : matrixMovedSeamDim d n p r q =
      (∑ i, fixedTraceBeta d n p i) + finrank k (accepted r W Finset.univ) := by
    rw [actual_matrix_moved_seam_dim_big_cell d n p r q hq,funext hRange]
  have hDimZ : (matrixMovedSeamDim d n p r q : ℤ) =
      (∑ i, (fixedTraceBeta d n p i : ℤ)) + finrank k (accepted r W Finset.univ) := by
    exact_mod_cast hDim
  refine ⟨q,hq,?_,?_⟩
  · have hh : (matrixMovedSeamDim d n p r q : ℤ)-∑ i, (fixedTraceBeta d n p i : ℤ) =
        finrank k (accepted r W Finset.univ) := by omega
    rw [hh]
    exact hBest
  · intro q' hq'
    let W' (i : ι) := range (topJetTrace (n i) (fun a' => matrixMovedPoint q' i (p i a')) (d i))
    have hDim' : matrixMovedSeamDim d n p r q' =
        (∑ i, fixedTraceBeta d n p i) + finrank k (accepted r W' Finset.univ) :=
      actual_matrix_moved_seam_dim_big_cell d n p r q' hq'
    have hc' (i : ι) : codim (W' i) = c i :=
      (actual_matrix_moved_trace_invariants (n i) (p i) (d i) q' hq' i).2
    obtain ⟨A,hA,hEq⟩ := hBest.2
    have hLB := every_position r W' Finset.univ ∅ A hA
    have hZero : zerosOn r (∅ : Finset ι) = (⊤ : Submodule k V) :=
      common_empty (fun i => ker (r i))
    simp only [hc',Finset.empty_union] at hLB
    unfold restrictedCount at hLB
    rw [hZero,inf_top_eq] at hLB
    simp only [Finset.empty_union] at hEq
    omega

end
end BiranII.NativeMatrixMovedMatchingMinimum
