import BiranIINativeMatrixMovedMatchingMinimum

/-! Scalar representatives of the same genuine projective binary
change give the same actual marked trace image and matching dimension.
This holds on all of GL₂, not merely where a particular representative
lies in the original pointMotion big cell. -/
namespace BiranII.NativeProjectiveMatrixMatching
open BiranII BiranII.NativeTopJetTraceMotion BiranII.NativeActualZoomedJetMotion
open BiranII.NativeMatrixMovedJetRows BiranII.NativeMatrixMovedMatchingMinimum
open Module LinearMap
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u v w z
variable {k : Type u} [Field k]

theorem actual_down_plane_value (D : ℕ) (u : k) (c : Lower k D) :
    planeValue (down D u c) =
      planeValue c ∘ zoom u (LinearEquiv.refl k (k × k)) := by
  funext p
  unfold planeValue
  change (∑ i : Fin D, homValue (u^i.val • c i) p) =
    ∑ i : Fin D, homValue (c i) (u • p)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hom_smul]
  exact (valueMap k i.val p).map_smul (u^i.val) (c i)

theorem actual_scalar_marked_jet_zero_iff [Infinite k]
    {J : Type w} (n : J → ℕ) (p : J → k × k) (D : ℕ)
    (u : k) (hu : u ≠ 0) (c : Lower k D) :
    atSites n p D (down D u c) = 0 ↔
      atSites n (fun a => u • p a) D c = 0 := by
  rw [site_zero_iff,site_zero_iff,actual_down_plane_value]
  exact forall_congr' fun a => vanishes_change _ _ _
    (zoom u (LinearEquiv.refl k (k × k))) (zoom_bijective hu _).2

def actual_scalar_marked_jet_kernel_equiv [Infinite k]
    {J : Type w} (n : J → ℕ) (p : J → k × k) (D : ℕ)
    (u : k) (hu : u ≠ 0) :
    ker (atSites n (fun a => u • p a) D) ≃ₗ[k] ker (atSites n p D) := by
  let E := actualDownEquiv D u hu
  have hE (c : Lower k D) : atSites n p D (E c) = 0 ↔
      atSites n (fun a => u • p a) D c = 0 :=
    actual_scalar_marked_jet_zero_iff n p D u hu c
  refine
    { toFun := fun c => ⟨E c.val,mem_ker.mpr ((hE c.val).mpr (mem_ker.mp c.property))⟩
      invFun := fun c => ⟨E.symm c.val,mem_ker.mpr ((hE (E.symm c.val)).mp (by
        rw [E.apply_symm_apply]
        exact mem_ker.mp c.property))⟩
      left_inv := fun c => Subtype.ext (E.symm_apply_apply c.val)
      right_inv := fun c => Subtype.ext (E.apply_symm_apply c.val)
      map_add' := fun c₁ c₂ => Subtype.ext (E.map_add c₁.val c₂.val)
      map_smul' := fun r c => Subtype.ext (E.map_smul r c.val) }

theorem actual_scalar_marked_trace_same_image [Infinite k]
    {J : Type w} (n : J → ℕ) (p : J → k × k) (d : ℕ)
    (u : k) (hu : u ≠ 0) :
    range (topJetTrace n (fun a => u • p a) d) =
      range (topJetTrace n p d) := by
  let E := actual_scalar_marked_jet_kernel_equiv n p (d+1) u hu
  have hTop (c : ker (atSites n (fun a => u • p a) (d+1))) :
      topJetTrace n p d (E c) = u^d • topJetTrace n (fun a => u • p a) d c := rfl
  let W := range (topJetTrace n p d)
  let W' := range (topJetTrace n (fun a => u • p a) d)
  ext z
  constructor
  · rintro ⟨c,rfl⟩
    have hmem : u^d • topJetTrace n (fun a => u • p a) d c ∈ W :=
      ⟨E c,hTop c⟩
    have h := W.smul_mem (u^d)⁻¹ hmem
    rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hu),one_smul] at h
    exact h
  · rintro ⟨c,rfl⟩
    have h := hTop (E.symm c)
    rw [E.apply_symm_apply] at h
    rw [h]
    exact W'.smul_mem _ ⟨E.symm c,rfl⟩

theorem actual_scalar_marked_trace_kernel_finrank [Infinite k]
    {J : Type w} (n : J → ℕ) (p : J → k × k) (d : ℕ)
    (u : k) (hu : u ≠ 0) :
    finrank k (ker (topJetTrace n (fun a => u • p a) d)) =
      finrank k (ker (topJetTrace n p d)) := by
  have hK := (actual_scalar_marked_jet_kernel_equiv n p (d+1) u hu).finrank_eq
  have hA := (topJetTrace n (fun a => u • p a) d).finrank_range_add_finrank_ker
  have hB := (topJetTrace n p d).finrank_range_add_finrank_ker
  rw [actual_scalar_marked_trace_same_image n p d u hu] at hA
  omega

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {J : ι → Type w}
variable {V : Type z} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

def scaleMotionMatrix (u : ι → k) (q : MotionVariable ι → k) : MotionVariable ι → k :=
  fun a => u a.1 * q a

omit [Fintype ι] [DecidableEq ι] in
theorem actual_scaleMotionMatrix_point (u : ι → k) (q : MotionVariable ι → k)
    (i : ι) (p : k × k) :
    matrixMovedPoint (scaleMotionMatrix u q) i p = u i • matrixMovedPoint q i p := by
  apply Prod.ext <;> simp only [matrixMovedPoint,scaleMotionMatrix,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

omit [DecidableEq ι] in
theorem actual_projective_matrix_matching_well_defined [CharZero k]
    (d : ι → ℕ) (n : ∀ i,J i → ℕ) (p : ∀ i,J i → k × k)
    (r : ∀ i,V →ₗ[k] Layer k (d i))
    (u : ι → k) (hu : ∀ i,u i ≠ 0) (q : MotionVariable ι → k) :
    matrixMovedSeamDim d n p r (scaleMotionMatrix u q) =
      matrixMovedSeamDim d n p r q := by
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  have hPoint (i : ι) : (fun a => matrixMovedPoint (scaleMotionMatrix u q) i (p i a)) =
      (fun a => u i • matrixMovedPoint q i (p i a)) :=
    funext fun a => actual_scaleMotionMatrix_point u q i (p i a)
  have hBeta (i : ι) : finrank k
      (ker (topJetTrace (n i) (fun a => matrixMovedPoint (scaleMotionMatrix u q) i (p i a)) (d i))) =
      finrank k (ker (topJetTrace (n i) (fun a => matrixMovedPoint q i (p i a)) (d i))) := by
    rw [hPoint i]
    exact actual_scalar_marked_trace_kernel_finrank (n i) _ (d i) (u i) (hu i)
  have hRange (i : ι) : range
      (topJetTrace (n i) (fun a => matrixMovedPoint (scaleMotionMatrix u q) i (p i a)) (d i)) =
      range (topJetTrace (n i) (fun a => matrixMovedPoint q i (p i a)) (d i)) := by
    rw [hPoint i]
    exact actual_scalar_marked_trace_same_image (n i) _ (d i) (u i) (hu i)
  unfold matrixMovedSeamDim
  rw [multi_dim,multi_dim,funext hRange]
  exact congrArg (fun z : ℕ => z + finrank k
    (accepted r (fun i => range (topJetTrace (n i)
      (fun a => matrixMovedPoint q i (p i a)) (d i))) Finset.univ))
    (Finset.sum_congr rfl fun i _ => hBeta i)

end
end BiranII.NativeProjectiveMatrixMatching
