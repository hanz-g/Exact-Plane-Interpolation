import EPIEllipticTaperedTests
import EPIEllipticFaithfulRectangle

/-! An injective Taylor map separated at height d stays separated in any adapted frame above this height. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open PowerSeries Module LinearMap
open scoped TensorProduct Classical
variable {K : Type*} [Field K] {S : Type*} [Field S] [Algebra K S]
    {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}

theorem LocalChange.detects {v g : PowerSeries (PowerSeries S)}
    (w : LocalChange v g) {F : V →ₗ[K] Rows K n} {d r : ℕ}
    (i : Function.Injective (readJet (fun _ => (d:ℤ)) F)) (h : d ≤ r) :
    Function.Injective (((readSteps n (fun _ => (r:ℤ))).comp (pullFrame n v g)).comp
      (extendRows S F)) := by
  rw [← ker_eq_bot,ker_eq_bot']
  intro x e
  apply extend_injective S i
  rw [map_zero]
  apply mem_ker.mp
  apply (mem_readJet _ _ _).mpr
  have m : Stair n (fun _ => (r:ℤ)) := fun _ _ _ _ => le_add_of_nonneg_right (Int.natCast_nonneg _)
  intro a b c
  exact w.steps m (x:=extendRows S F x) e a b (by omega)

end
end EPI.Elliptic
