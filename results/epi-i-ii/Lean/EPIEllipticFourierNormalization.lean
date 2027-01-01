import EPIEllipticFourierSamples

/-! The ordinary theta multiplier recurrence at q=T^(4hn) reduces to a single unit by rescaling. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {L T : Kˣ} {x y : ℤ}

variable {c : ℤ → ℤ → K} {P R : Kˣ}

def cost (n : ℕ) (h v d : ℤ) : ℤ := n*v^2+h*d^2

structure Automorphic (n : ℕ) (h N : ℤ) (T R : Kˣ) (c : ℤ → ℤ → K) : Prop where
  parity : ∀ v d, ¬Even (v+N-d) → c v d = 0
  swap : ∀ v d, c v (-d) = c v d
  translate : ∀ v d, c (v+h) (d+n) =
    R.val * (T.val ^ (4*h*n:ℤ)) ^ ((v+N+d)/2) * c v d

theorem translate_cost (p : 2*N = n+h) {d : ℤ} (a : Even (v+N-d)) :
    cost n h (v+h) (d+n) = cost n h v d + 4*h*n*((v+N+d)/2) := by
  rw [Int.even_iff] at a
  have e : 2*((v+N+d)/2) = v+N+d := by omega
  unfold cost
  linear_combination -(n:ℤ)*h*p - 2*n*h*e

def scale (n : ℕ) (h N : ℤ) (T P : Kˣ) :
    (ℤ → ℤ → K) →ₗ[K] (ℤ → ℤ → K) where
  toFun c v d := P.val^(v+N) * T.val^(-cost n h v d) * c v d
  map_add' c a := by funext v d; simp [mul_add]
  map_smul' r c := by funext v d; simp; ring

theorem scale_injective (n : ℕ) (h N : ℤ) (T P : Kˣ) :
    Function.Injective (scale n h N T P) := by
  intro a b r
  funext v d
  exact mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero _ P.ne_zero)
    (zpow_ne_zero _ T.ne_zero)) (congrFun (congrFun r v) d :
    P.val^(v+N) * T.val^(-cost n h v d) * a v d =
      P.val^(v+N) * T.val^(-cost n h v d) * b v d)

theorem Automorphic.scaled (a : Automorphic n h N T R c) (p : 2*N = n+h) (P : Kˣ) :
    Normalized n h N (R*P^h) (scale n h N T P c) := by
  refine ⟨fun v d t => by simp [scale,a.parity v d t],
    fun v d => by simp [scale,cost,a.swap],?_⟩
  intro v d
  simp only [scale,LinearMap.coe_mk,AddHom.coe_mk,Units.val_mul,Units.val_zpow_eq_zpow_val,
    a.translate]
  by_cases e : Even (v+N-d)
  · rw [translate_cost p e,show v+h+N = v+N+h by ring,zpow_add₀ P.ne_zero,
      ← zpow_mul,neg_add,zpow_add₀ T.ne_zero,zpow_neg (T:K) (4*h*n*((v+N+d)/2))]
    have r := zpow_ne_zero (4*h*n*((v+N+d)/2)) T.ne_zero
    field_simp
  simp [a.parity _ _ e]

end
end EPI.Elliptic
