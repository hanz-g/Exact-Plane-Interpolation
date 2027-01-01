import EPIEllipticColumnExtension

/-! Any independent choice of one coefficient per orbit satisfies the two normalized recurrences. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {L T : Kˣ} {x y : ℤ}

variable {c : ℤ → ℤ → K} {P R : Kˣ}

theorem raised_zero (b : Balanced n h l) (p : 2*N = n+h) (L : Kˣ)
    (a : Index n l → K) {d : ℤ} (t : ¬Even (v+N-d)) :
    raised n h N l L a v d = 0 := by
  apply sum_eq_zero
  intro r _
  apply ite_eq_right
  intro w
  exact t (even_abs.mp (Orbit.parity w p (label_props b N r.1 r.2).parity))

theorem raised_normal (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (L : Kˣ) (a : Index n l → K) : Normalized n h N L (raised n h N l L a) := by
  refine ⟨fun _ _ => raised_zero b p L a,fun v d => by simp [raised],?_⟩
  intro v d
  by_cases t : Even (v+N-d)
  · obtain ⟨r,o,_⟩ := unique_column b p m (even_abs.mpr t)
    have g : Labels h N r (v+h) (d+n:ℤ).natAbs := Orbit.trans o (orbit_shift v h d n)
    have y : (v+h-freq N l r.1 r.2)/h = 1+(v-freq N l r.1 r.2)/h := by
      rw [show v+h-freq N l r.1 r.2 = h+(v-freq N l r.1 r.2) by ring]
      simpa [add_comm] using Int.add_mul_ediv_left (v-freq N l r.1 r.2) 1 b.height.ne'
    rw [raised_at b L a r g,raised_at b L a r o,y,zpow_add₀ L.ne_zero,zpow_one,mul_assoc]
  have z : ¬Even (v+h+N-(d+n)) := by
    rw [Int.even_iff] at t ⊢
    omega
  rw [raised_zero b p L a t,raised_zero b p L a z,mul_zero]

theorem unique_expansion (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (L : Kˣ) (a : Index n l → K) :
    ∃! c, Normalized n h N L c ∧ sample n N l c = a := by
  have y := raised_normal b p m L a
  have w := raised_sample b N L a
  exact ⟨_,⟨y,w⟩,fun _ q => q.1.ext y b p m (q.2.trans w.symm)⟩

end
end EPI.Elliptic
