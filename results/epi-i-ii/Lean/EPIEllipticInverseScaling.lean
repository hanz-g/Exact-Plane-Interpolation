import EPIEllipticNormalizedBasis

/-! The ordinary theta recurrence also follows from the normalized one. Scaling is reversible. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {L T : Kˣ} {x y : ℤ}

variable {c : ℤ → ℤ → K} {P R : Kˣ}

theorem scale_scale (n : ℕ) (h N : ℤ) (T P : Kˣ) (c : ℤ → ℤ → K) :
    scale n h N T P (scale n h N T⁻¹ P⁻¹ c) = c := by
  funext v d
  simp only [scale,LinearMap.coe_mk,AddHom.coe_mk,Units.val_inv_eq_inv_val,inv_zpow]
  have a := zpow_ne_zero (v+N) P.ne_zero
  have b := zpow_ne_zero (-cost n h v d) T.ne_zero
  field_simp

theorem of_scaled (g : Normalized n h N (R*P^h) (scale n h N T P c)) (p : 2*N = n+h) :
    Automorphic n h N T R c := by
  have non (v d : ℤ) : P.val^(v+N) * T.val^(-cost n h v d) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ P.ne_zero) (zpow_ne_zero _ T.ne_zero)
  have parity (v d : ℤ) (e : ¬Even (v+N-d)) : c v d = 0 :=
    (mul_eq_zero.mp (show P.val^(v+N) * T.val^(-cost n h v d) * c v d = 0 from
      g.parity v d e)).resolve_left (non v d)
  refine ⟨parity,?_,?_⟩
  · intro v d
    have t := g.swap v d
    have w : cost n h v (-d) = cost n h v d := by simp [cost]
    simp only [scale,LinearMap.coe_mk,AddHom.coe_mk,w] at t
    exact mul_left_cancel₀ (non v d) t
  intro v d
  by_cases e : Even (v+N-d)
  · apply mul_left_cancel₀ (non (v+h) (d+n))
    have t := g.step v d
    simp only [scale,LinearMap.coe_mk,AddHom.coe_mk,Units.val_mul,
      Units.val_zpow_eq_zpow_val] at t
    rw [t,translate_cost p e,show v+h+N = v+N+h by ring,zpow_add₀ P.ne_zero (v+N) h,
      ← zpow_mul,neg_add,zpow_add₀ T.ne_zero,zpow_neg (T:K) (4*h*n*((v+N+d)/2))]
    have r := zpow_ne_zero (4*h*n*((v+N+d)/2)) T.ne_zero
    field_simp
  have z : ¬Even (v+h+N-(d+n)) := by
    rw [Int.even_iff] at e ⊢
    omega
  rw [parity _ _ e,parity _ _ z,mul_zero]

end
end EPI.Elliptic
