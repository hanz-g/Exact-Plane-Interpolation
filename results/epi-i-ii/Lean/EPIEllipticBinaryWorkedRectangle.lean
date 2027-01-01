import EPIEllipticBinaryEqualRectangle

/-! The two slow degrees of D(6663;2107^10) need exactly 42 and 43 rows, respectively. -/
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
open LinearMap Module
open scoped TensorProduct
open EPI.Incidence EPI.Incidence.Coble EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Mixed
variable {S : Type*} [Field S] [Algebra (LaurentSeries K) S]
variable {D : Coble.Div} (s : Torus K D)
variable [CharZero K]
variable (p : 0 < n) (q : 0 < (n:ℤ)-2*(numbers D).x)

def exampleDivisor : Coble.Div := (6663,fun _ => 2107)

theorem example_x : (numbers exampleDivisor).x = 55 := by decide +kernel

theorem example_period (n : ℤ) (σ : Fin 9 → Fin 9) :
    scalar exampleDivisor n σ = w ^ (562-2*n) := by
  rw [equal_scalar n 2107 (fun i => rfl),example_x]
  rfl

variable (τ : Torus K exampleDivisor)

theorem example_lower (S : Type*) [Field S] [Algebra L₀ S] :
    Function.Bijective (markedJets τ S 42 (by decide : 0 < 194) (by rw [example_x];norm_num)) ∧
    ∀ m : ℕ, Function.Injective (markedJets τ S m (by decide : 0 < 194)
      (by rw [example_x];norm_num)) ↔ 42 ≤ m := by
  have b : exampleDivisor.1+4*(numbers exampleDivisor).x-3*2107 ≠ 2*(194:ℤ) := by
    rw [example_x]
    decide
  constructor
  · apply marked_bijective _ _ _ _ (by rw [example_x];norm_num)
    rw [← period_square]
    exact equal_nonresonance τ 194 2107 (fun _ => rfl) b
  intro m
  rw [equal_iff _ _ _ _ 2107 (fun _ => rfl) b]
  rw [example_x]
  norm_num
  omega

theorem example_upper (S : Type*) [Field S] [Algebra L₀ S] (m : ℕ) :
    Function.Injective (markedJets τ S m (by decide : 0 < 195)
      (by rw [example_x];norm_num)) ↔ 43 ≤ m := by
  rw [marked_iff _ _ _ _ (by rw [example_x];intro;omega),example_x]
  omega

end
end EPI.Elliptic.Binary
