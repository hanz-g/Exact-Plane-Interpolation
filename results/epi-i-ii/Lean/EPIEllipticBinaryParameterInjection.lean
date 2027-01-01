import EPIEllipticBinaryReparameterize

/-! Change of disc parameter does not affect the faithful rectangle after scalar extension. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
open LinearMap Module
open scoped TensorProduct
variable {n d : ℕ} {S : Type*} [Field S] [Algebra K S]
    {V : Type*} [AddCommGroup V] [Module K V] (e : PowerSeries S ≃ₐ[S] PowerSeries S)


theorem parameter_detects {v g : PowerSeries (PowerSeries S)}
    (w : LocalChange v g) {F : V →ₗ[K] Rows K n} {r : ℕ}
    (i : Function.Injective (readJet (fun _ => (d:ℤ)) F)) (h : d ≤ r) :
    Function.Injective ((((readSteps n (fun _ => (r:ℤ))).comp (pullFrame n v g)).comp
      (changeParameter e n)).comp (extendRows S F)) := by
  rw [← ker_eq_bot,ker_eq_bot']
  intro x H
  apply extend_injective S i
  rw [map_zero]
  apply LinearMap.mem_ker.mp
  apply (mem_readJet _ _ _).mpr
  have m : Stair n (fun _ => (r:ℤ)) := fun _ _ _ _ => le_add_of_nonneg_right (Int.natCast_nonneg _)
  intro a b c
  have u : X^r ∣ e (extendRows S F x a) := by
    rw [X_pow_dvd_iff]
    intro j l
    exact w.steps m (x:=changeParameter e n (extendRows S F x)) H a j (by omega)
  exact X_pow_dvd_iff.mp ((order_iff e _).mp u) b (by omega)

end
end EPI.Elliptic.Binary
