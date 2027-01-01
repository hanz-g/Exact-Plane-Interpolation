import BiranIIThreshold
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Compactness.Compact

/-! Compactness and separation on the unit sphere use the product
    topology, with chordal distances supplied by the Euclidean radius. -/
namespace BiranII
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem continuous_radius : Continuous (radius : (ι → ℝ) → ℝ) := by
  exact (continuous_finsetSum Finset.univ
    (f := fun i (x : ι → ℝ) => (x i)^2)
    (fun i _ => (continuous_apply i).pow 2)).sqrt

theorem coord_bound (x : ι → ℝ) (i : ι) : |x i| ≤ radius x := by
  apply (sq_le_sq₀ (abs_nonneg _) (radius_nonneg _)).mp
  rw [sq_abs,radius_sq]
  exact Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem chord_positive {x y : ι → ℝ} (h : x ≠ y) : 0 < radius (x-y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hi)) (coord_bound (x-y) i)

def fullSphere (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {x | radius x = 1}

theorem compact_sphere : IsCompact (fullSphere ι) := by
  have h : IsCompact (Set.pi Set.univ (fun _ : ι => Set.Icc (-1:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply h.of_isClosed_subset (isClosed_eq continuous_radius continuous_const)
  intro x hx i _
  exact abs_le.mp ((coord_bound x i).trans (le_of_eq hx))

theorem open_pos : IsOpen {x : ι → ℝ | ∀ i, 0 < x i} := by
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))

def sphereOpen (X : Set (ι → ℝ)) : Prop :=
  X ⊆ positiveSphere ι ∧ ∃ U, IsOpen U ∧ X = fullSphere ι ∩ U

end
end BiranII
