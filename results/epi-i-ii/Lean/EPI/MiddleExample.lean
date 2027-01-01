import EPI.MiddleWitness

/-! Paper I, D₀. Both rank tests with one common rational perturbation. The lifted numerical column count is 52 plus 28. -/

namespace EPI.Tail.Middle
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment

namespace One

open EPI.Moment.Line Polynomial

def initial : Row := ⟨2107,6663,80,195,5871232,15019875⟩

theorem initial_witness : ∃ P, Witness initial P :=
  witness (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem initial_defect : defect initial = 52 := by
  change fast 6663 2107 80 (floorSum 195 (speed 5871232 15019875)) = 52
  rw [example_floor]
  decide +kernel

theorem initial_gaps : #{i : Fin initial.a | gap initial i = 1} = 52 ∧
    #{i : Fin initial.a | gap initial i = 0} = 28 := by
  obtain ⟨P,w⟩ := initial_witness
  have a := unit_card w.ready w.tests
  have b := zero_card w.ready w.tests
  rw [initial_defect] at a b
  have : initial.a = 80 := by rfl
  omega

theorem initial_maps (K : Type*) [Field K] [CharZero K] :
    ∃ P, Witness initial P ∧ ∀ b : Fin 3 → K, (∀ i, b i ≠ 0) →
      Function.Injective (testMap initial P b (-263)) ∧
      Function.Surjective (testMap initial P b (-262)) ∧
      Module.finrank K (LinearMap.ker (testMap initial P b (-262))) = 28 := by
  obtain ⟨P,w⟩ := initial_witness
  refine ⟨P,w,fun _ v => ?_⟩
  obtain ⟨a,b,c⟩ := w.rank v
  have e : initial.deg = -263 := by decide +kernel
  rw [initial_defect,e,show (-263:ℤ)+1 = -262 by decide] at c
  rw [e,show (-263:ℤ)+1 = -262 by decide] at b
  rw [e] at a
  refine ⟨a,b,?_⟩
  exact Int.ofNat_injective (c.trans (by decide +kernel))

end One

end
end EPI.Tail.Middle
