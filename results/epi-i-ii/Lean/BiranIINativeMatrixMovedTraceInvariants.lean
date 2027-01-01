import BiranIINativeActualPointMotionBigCell
import BiranIINativeActualZoomedJetMotion
import BiranIINativeMatrixMovedJetRows
import BiranIIRestriction

/-! The true nonempty matrix big cell has precisely the fixed
original inner trace defects. The actual original binary motion
provides one matrix point in that cell, and every point of the
cell has the same kernel dimension and trace codimension on
the same marked inner plane. -/
namespace BiranII.NativeMatrixMovedTraceInvariants
open BiranII BiranII.NativeTopJetTraceMotion BiranII.NativeActualPointMotionBigCell
open BiranII.NativeActualZoomedJetMotion BiranII.NativeMatrixMovedJetRows
open Module LinearMap
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k] {ι : Type v}

def originalMotionBigCell (q : MotionVariable ι → k) : Prop :=
  ∀ i, q (i,1,0) ≠ 0 ∧
    q (i,0,0)*q (i,1,1)-q (i,0,1)*q (i,1,0) ≠ 0

def originalMotionMatrix (a b t : ι → k) : MotionVariable ι → k :=
  fun q => if q.2.1 = 0 then
    if q.2.2 = 0 then a q.1*(t q.1)⁻¹ else
      t q.1 - a q.1*b q.1*(t q.1)⁻¹
    else if q.2.2 = 0 then (t q.1)⁻¹ else -b q.1*(t q.1)⁻¹

theorem actual_original_motion_matrix_point_readback
    (a b t : ι → k) (ht : ∀ i, t i ≠ 0) (i : ι) (p : k × k) :
    matrixMovedPoint (originalMotionMatrix a b t) i p =
      (pointMotion (a i) (b i) (t i) (ht i)).symm p := by
  rw [actual_pointMotion_inverse_coordinate_readback]
  apply Prod.ext
  · simp [matrixMovedPoint,originalMotionMatrix]
    ring
  · simp [matrixMovedPoint,originalMotionMatrix]
    ring

theorem actual_original_motion_matrix_big_cell
    (a b t : ι → k) (ht : ∀ i, t i ≠ 0) :
    originalMotionBigCell (originalMotionMatrix a b t) := by
  intro i
  refine ⟨?_,?_⟩
  · simpa [originalMotionMatrix] using inv_ne_zero (ht i)
  · have he :
      originalMotionMatrix a b t (i,0,0)*originalMotionMatrix a b t (i,1,1)-
        originalMotionMatrix a b t (i,0,1)*originalMotionMatrix a b t (i,1,0) = -(1 : k) := by
      simp [originalMotionMatrix]
      field_simp [ht i]; ring
    rw [he]
    exact neg_ne_zero.mpr one_ne_zero

theorem actual_matrix_moved_trace_invariants [IsAlgClosed k] [CharZero k]
    {J : Type w} [Fintype J] (n : J → ℕ) (p : J → k × k) (d : ℕ)
    (q : MotionVariable ι → k) (hq : originalMotionBigCell q) (i : ι) :
    finrank k (ker (topJetTrace n (fun h => matrixMovedPoint q i (p h)) d)) =
      finrank k (ker (topJetTrace n p d)) ∧
    codim (range (topJetTrace n (fun h => matrixMovedPoint q i (p h)) d)) =
      codim (range (topJetTrace n p d)) := by
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨a,b,t,u,ht,hu,hM⟩ := actual_invertible_point_change_on_big_cell
    (q (i,0,0)) (q (i,0,1)) (q (i,1,0)) (q (i,1,1)) (hq i).1 (hq i).2
  have hMarks : (fun h => matrixMovedPoint q i (p h)) = zoomedMarks p a b t ht u := by
    funext h
    exact (hM (p h)).symm
  rw [hMarks]
  have hK := (actual_zoomed_jet_kernel_cokernel_finrank n p (d+1) a b t ht u hu).1
  have hR := actual_zoomed_top_jet_trace_motion n p d a b t ht u hu
  have hDimR : finrank k (range (topJetTrace n (zoomedMarks p a b t ht u) d)) =
      finrank k (range (topJetTrace n p d)) := by
    rw [hR,LinearEquiv.finrank_map_eq]
  have hA := (topJetTrace n (zoomedMarks p a b t ht u) d).finrank_range_add_finrank_ker
  have hB := (topJetTrace n p d).finrank_range_add_finrank_ker
  refine ⟨by omega,?_⟩
  unfold codim
  rw [hDimR]

end
end BiranII.NativeMatrixMovedTraceInvariants
