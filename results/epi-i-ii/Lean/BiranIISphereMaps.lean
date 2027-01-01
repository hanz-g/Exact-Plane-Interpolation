import BiranIICompactSphere
import Mathlib.Topology.Algebra.GroupWithZero

/-! Continuity of the coordinate formulas on the open positive chart. -/
namespace BiranII
noncomputable section
variable {α ι : Type*}

theorem continuous_tail : Continuous (tailBlock : (α ⊕ ι → ℝ) → (ι → ℝ)) :=
  continuous_pi (fun i => continuous_apply (Sum.inr i))

theorem continuous_insert : Continuous
    (fun z : (α ⊕ Unit → ℝ) × (ι → ℝ) => insertBlock z.1 z.2) := by
  apply continuous_pi
  rintro (i|i)
  · change Continuous (fun z : (α ⊕ Unit → ℝ) × (ι → ℝ) => z.1 (Sum.inl i))
    exact (continuous_apply (Sum.inl i)).comp continuous_fst
  · exact ((continuous_apply (Sum.inr ())).comp continuous_fst).mul
      ((continuous_apply i).comp continuous_snd)

variable [Fintype ι]

theorem continuous_collapse : Continuous (collapse : (α ⊕ ι → ℝ) → (α ⊕ Unit → ℝ)) := by
  apply continuous_pi
  rintro (i|i)
  · exact continuous_apply (Sum.inl i)
  · exact continuous_radius.comp continuous_tail

theorem continuous_peel [Nonempty ι] :
    ContinuousOn (peelBlock : (α ⊕ ι → ℝ) → (ι → ℝ)) {v | ∀ i, 0 < v i} := by
  apply continuousOn_pi.mpr
  intro i
  have a : Continuous (fun v : α ⊕ ι → ℝ => v (.inr i)) := continuous_apply _
  have b : Continuous (fun v : α ⊕ ι → ℝ => radius (tailBlock v)) :=
    continuous_radius.comp continuous_tail
  exact a.continuousOn.div b.continuousOn (fun _ hv => (positive_tail hv).ne')

end
end BiranII
