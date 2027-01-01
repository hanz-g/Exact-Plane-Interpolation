import BiranIIFiniteBinaryGrid
import BiranIIBinary

/-! II, Theorem 3.1. An optimal tuple among specified motions, retaining the
kernel terms of the original inner maps. All coordinates on one line are
the same t, and the dilation is one. -/
namespace BiranII.BinaryTest
open Module LinearMap
noncomputable section
set_option autoImplicit false
variable {K V ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem motion_one (n : ℕ) (t : K) :
    binaryMotion n t t 1 one_ne_zero = twist n t := by
  have d : dilate n (1 : K) one_ne_zero = LinearEquiv.refl K _ := by
    apply LinearEquiv.ext
    intro x
    funext i
    change (1 : K)^i.val * x i = x i
    rw [one_pow,one_mul]
  unfold binaryMotion
  rw [d]
  rfl

variable [CharZero K] {d : ι → ℕ} {Y : ι → Type*} [∀ i, AddCommGroup (Y i)]
  [∀ i, Module K (Y i)] [∀ i, FiniteDimensional K (Y i)]

theorem finite_gluing
    (r : ∀ i, V →ₗ[K] (Fin (d i) → K)) (s : ∀ i, Y i →ₗ[K] (Fin (d i) → K))
    (k T γ : ι → ℕ) (hd : ∀ i, d i = k i + 1)
    (hw : ∀ i, (finrank K (Y i) : ℤ) = (tri (k i + 1) : ℤ) - T i + γ i)
    (S : ι → Finset K)
    (hs : ∀ i, 2 * (finrank K (range (s i)) * codim (range (s i))) < (S i).card) :
    ∃ t : ι → K, (∀ i, t i ∈ S i) ∧
      let q := fun i => movedTrace (s i) (t i) (t i) 1 one_ne_zero
      (∀ i, q i ∈ motionFamily s i) ∧
      (∀ i, ker (q i) = ker (s i)) ∧
      maximumAt (corner (outerCount r) (fun i => (codim (range (s i)) : ℤ)))
        ((finrank K (multiSeam r q) : ℤ) - ∑ i, (finrank K (ker (s i)) : ℤ)) ∧
      maximumAt (defects (outerCount r) (fun i => (T i : ℤ) - tri (k i))
        (fun i => (finrank K (ker (s i)) : ℤ)) (fun i => (γ i : ℤ)))
        (finrank K (multiSeam r q)) := by
  have bnd : ∀ i, 2 * cost (range (s i)) < (S i).card := by
    intro i
    simpa [cost,codim] using hs i
  obtain ⟨t,ht,a⟩ := finite_grid r (fun i => range (s i)) S bnd
  let q := fun i => movedTrace (s i) (t i) (t i) 1 one_ne_zero
  have eq (i) : ker (q i) = ker (s i) := trace_kernel _ _ _ _ _
  have goal : bestCorner (outerCount r) (fun i => (codim (range (s i)) : ℤ)) Finset.univ ∅
      ((finrank K (multiSeam r q) : ℤ) - ∑ i, (finrank K (ker (s i)) : ℤ)) := by
    have ks : (∑ i, (finrank K (ker (q i)) : ℤ)) = ∑ i, (finrank K (ker (s i)) : ℤ) :=
      Finset.sum_congr rfl fun i _ => by rw [eq]
    rw [multi_dim,Int.natCast_add,Nat.cast_sum,ks,add_sub_cancel_left]
    have er (i) : range (q i) = (range (s i)).map (twist (d i) (t i)).toLinearMap := by
      unfold q
      rw [trace_range,motion_one]
    rw [funext er]
    exact a
  exact ⟨t,ht,fun i => ⟨t i,t i,1,one_ne_zero,rfl⟩,eq,best_iff.mp goal,
    defect_max (bubble_codim s k T γ (fun i => by simp [hd i]) hw) goal⟩

end
end BiranII.BinaryTest
