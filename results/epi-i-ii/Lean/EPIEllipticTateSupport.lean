import EPIEllipticTateTerms

/-! Only the named representative and its possible tied partner contribute to the constant coefficient. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

theorem Orbit.integral (o : Orbit n h v d u e) : h ∣ u-v := by
  obtain ⟨a,b,rfl,_⟩ := o.translated
  exact ⟨a+b,by ring⟩

theorem Orbit.exponent (o : Orbit n h v d u e) :
    (u-v)/h*h = u-v := Int.ediv_mul_cancel o.integral

theorem term_zero (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (g : Fundamental n N l v d) (y : j ≤ n)
    (s : ¬Contributes n h N l v d u e j) :
    constantCoeff (term n h N l v d j k L ξ (u,e)) = 0 := by
  unfold term
  split
  · rename_i c
    have t := (g.minimum b p m c.1 y c.2).resolve_left s
    have a : delay n h N l v d j (u,e) ≠ 0 := by
      dsimp only [delay] at t ⊢; omega
    rw [map_mul,map_pow,constantCoeff_X,zero_pow a,mul_zero]
  exact map_zero _

theorem term_here (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (g : Fundamental n N l v d) (r : Index n l) :
    constantCoeff (term n h N l v d r.1 r.2.val L ξ (v,d)) =
      mode N l (constantCoeff ξ) r d v := by
  unfold mode
  split
  · rename_i a
    have s : delay n h N l v d r.1 (v,d) = 0 := by
      simp [delay,energy,fibreEnergy,a.2]
    rw [term,ite_eq_left ⟨Orbit.refl _ _ _ _,a.1⟩,s,pow_zero,mul_one,atom_here]
  rename_i a
  by_cases z : r.1.val ≤ d
  · apply term_zero b p m g (by omega)
    exact fun w => a ⟨z,w.1⟩
  rw [term,ite_eq_right (fun t => z t.2),map_zero]

end
end EPI.Elliptic
