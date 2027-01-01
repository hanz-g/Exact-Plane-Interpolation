import EPIEllipticBinaryParityPair

/-! The base dimension is exact at every positive height, without a choice of balanced representatives. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
local notation "L₀" => LaurentSeries K
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}

theorem base_dimension (q : 0 < h) (e : 2*N = n+h) (R : L₀ˣ) :
    Module.Finite L₀ (waves n h N R) ∧
    2 * Module.finrank L₀ (waves n h N R) = (n+1)*h.toNat := by
  let f := stripEquiv q e R
  refine ⟨Module.Finite.of_surjective f.symm.toLinearMap f.symm.surjective,?_⟩
  rw [f.finrank_eq,Module.finrank_pi]
  exact entry_card e

theorem character_dimension [CharZero K] (b : 0 < n) (q : 0 < h) (e : 2*N = n+h) (R : L₀ˣ) :
    Module.Finite L₀ (solutions n h N (parameter K) R) ∧
    2 * Module.finrank L₀ (solutions n h N (parameter K) R) = (n+1)*h.toNat := by
  have p : 0 < h.toNat*n := Nat.mul_pos (by omega) b
  let f := scalarEquiv R b p (by rw [Nat.cast_mul,Int.toNat_of_nonneg q.le]) e
  let _ := (base_dimension q e R).1
  refine ⟨Module.Finite.of_surjective f.toLinearMap f.surjective,?_⟩
  rw [← f.finrank_eq]
  exact (base_dimension q e R).2

end
end EPI.Elliptic.Binary
