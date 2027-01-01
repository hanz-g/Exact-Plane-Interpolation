import EPIEllipticRawRows

/-! Intrinsic zero-jet conditions on Fourier coefficients, independent of the auxiliary balanced profile. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open scoped PowerSeries.WithPiTopology
variable {S : Type*} [Field S] {f : PowerSeries K →+* S} {P R T : Sˣ}
variable {a c : ℤ → ℤ → S} {i : Index n l}

theorem record_bijective (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (T R P : Sˣ) :
    Function.Bijective ((record n h N l T P).comp (solutions n h N T R).subtype) := by
  have s := bijective_coordinates b p m T R P
  let w := fun i : Index n l => T.val ^ energy n h N l (freq N l i.1 i.2) i.1 i.1
  have y (i) : w i ≠ 0 := zpow_ne_zero _ T.ne_zero
  constructor
  · intro x a z
    apply s.1
    funext i
    apply mul_left_cancel₀ (y i)
    exact congrFun z i
  intro x
  obtain ⟨a,r⟩ := s.2 (fun i => (w i)⁻¹ * x i)
  refine ⟨a,?_⟩
  funext i
  change w i * coordinates n h N l T R P a i = x i
  rw [r,mul_inv_cancel_left₀ (y i)]

variable [TopologicalSpace K] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {r : ℕ → ℤ}

def Vanish (n : ℕ) (N : ℤ) (r : ℕ → ℤ) (P : Sˣ) (ξ : S) (c : ℤ → ℤ → S) : Prop :=
  ∀ j ≤ n, ∀ k : ℕ, k < r j → HasSum (rawRow N P ξ c j k) 0

theorem vanish_iff (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n) (hf : Continuous f)
    (t : f X = T.val) (w : unitMap f L = R*P^h) (g : Automorphic n h N T R c)
    (ξ : PowerSeries K) (r : ℕ → ℤ) :
    Vanish n N r P (f ξ) c ↔ table n h N l r L ξ f (record n h N l T P c) = 0 := by
  constructor
  · intro a
    funext y
    have z : (y.2.val:ℤ) < r y.1 := by
      have u : y.2.val < (r y.1).toNat := y.2.isLt
      omega
    have e := (raw_sum b p m hf t w g ξ y).unique (a _ (Nat.le_of_lt_succ y.1.isLt) _ z)
    exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero (zpow_ne_zero _ T.ne_zero))
  intro a j hj k hk
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  let y : Index n r := ⟨i,⟨k,by change k < (r j).toNat; omega⟩⟩
  have e := raw_sum b p m hf t w g ξ y
  rw [a,Pi.zero_apply,mul_zero] at e
  exact e

end
end EPI.Elliptic
