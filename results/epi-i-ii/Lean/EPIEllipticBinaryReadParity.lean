import EPIEllipticBinaryCoordinates

/-! The base parity is forced by the Fourier parity. No separate assumption about the binary trivialization is needed. -/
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
variable {u v : ℤ → LaurentSeries K} {c : ℤ → ℤ → LaurentSeries K}
open Matrix
variable [CharZero K]


theorem forced_parity (p : 0 < t) {x : Fin (n+1) → L₀}
    (a : ∀ d, ¬Even (b-d) → combine t x d = 0) (i : Fin (n+1)) (l : ¬Even (b-i.val)) :
    x i = 0 := by
  let y (j : Fin (n+1)) := if Even (b-j.val) then x j else 0
  suffices e : combine t x = combine t y by
    rw [congrFun (independent p e) i]
    exact ite_eq_right l
  funext d
  by_cases h : Even (b-d)
  · apply Finset.sum_congr rfl
    intro j _
    by_cases e : Even (b-j.val)
    · rw [show y j = x j from ite_eq_left e]
    have u : ¬Even (d-j.val) := by rw [Int.even_iff] at h e ⊢;omega
    rw [(paired p j).parity _ u,map_zero,mul_zero,mul_zero]
  rw [a _ h]
  symm
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : Even (b-j.val)
  · have u : ¬Even (d-j.val) := by rw [Int.even_iff] at h e ⊢;omega
    rw [(paired p j).parity _ u,map_zero,mul_zero]
  rw [show y j = 0 from ite_eq_right e,zero_mul]

theorem pack_injective (n : ℕ) (p : 0 < t) :
    Function.Injective (pack (K:=K) (n:=n) t) := by
  intro x y e
  funext i v
  exact congrFun (independent (n:=n) p (x:=fun j => x j v)
    (y:=fun j => y j v) (congrFun e v)) i

end
end EPI.Elliptic.Binary
