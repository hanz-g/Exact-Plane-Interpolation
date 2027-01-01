import BiranIINativeTopJetTraceMotion
import BiranIIBinary

/-! Simultaneous binary selection for the actual moved marked jet
kernels. Unlike an arbitrary family of moved linear maps, every
selected image is the actual top-layer jet kernel of the moved
ordered coordinates. Distinct labels and nonzero directions persist. -/
namespace BiranII.NativeTopJetTraceSelection
open BiranII BiranII.NativeTopJetTraceMotion Module LinearMap
set_option autoImplicit false
noncomputable section
universe u v w
variable {k : Type u} [Field k]

theorem actual_moved_jet_marks_injective {ι : Type v}
    (p : ι → k × k) (hp : Function.Injective p) (a b t : k) (ht : t ≠ 0) :
    Function.Injective (movedJetMarks p a b t ht) :=
  (pointMotion a b t ht).symm.injective.comp hp

theorem actual_moved_jet_marks_nonzero {ι : Type v}
    (p : ι → k × k) (i : ι) (hp : p i ≠ 0) (a b t : k) (ht : t ≠ 0) :
    movedJetMarks p a b t ht i ≠ 0 := by
  intro h
  apply hp
  apply (pointMotion a b t ht).symm.injective
  exact h.trans (map_zero (pointMotion a b t ht).symm).symm

variable {ι : Type v} [DecidableEq ι] [Finite ι] {J : ι → Type w}
variable (n : ∀ i, J i → ℕ) (p : ∀ i, J i → k × k) (d : ι → ℕ)

def actualMovedTopJetTraceImages (i : ι) : Set (Submodule k (Layer k (d i))) :=
  {W | ∃ a b t : k, ∃ ht : t ≠ 0,
    W = range (topJetTrace (n i) (movedJetMarks (p i) a b t ht) (d i))}

set_option linter.unusedSectionVars false in
theorem actual_top_jet_trace_selectability [CharZero k] (i : ι) :
    selects (actualMovedTopJetTraceImages n p d)
      (fun i => codim (range (topJetTrace (n i) (p i) (d i)))) i := by
  intro T
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  let U := range (topJetTrace (n i) (p i) (d i))
  obtain ⟨a,b,t,ht,h⟩ := same_motion (ι := Finset ι) (d := fun _ => d i+1)
    T (fun _ => U)
  let W := range (topJetTrace (n i) (movedJetMarks (p i) a b t ht) (d i))
  have hW : W = U.map (binaryMotion (d i+1) a b t ht).toLinearMap :=
    actual_top_jet_trace_motion (n i) (p i) (d i) a b t ht
  refine ⟨W,⟨a,b,t,ht,rfl⟩,?_,?_⟩
  · change codim W = codim U
    rw [hW]
    unfold codim
    rw [LinearEquiv.finrank_map_eq]
  · intro J
    rw [hW]
    exact h J

end
end BiranII.NativeTopJetTraceSelection
