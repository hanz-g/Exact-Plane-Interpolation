import EPI.RotationHeight
import EPI.MomentGap

/-! The common rotation comparison applies to the actual polynomial maps with original ordered jet lengths on both sides. -/

namespace EPI.Moment.Rotation
noncomputable section
set_option autoImplicit false
open Finset

open EPI.Moment.Line Polynomial

namespace Family

variable {r : Family} {i j : ℕ}

theorem T_pos (r : Family) : 0 < r.T := add_pos r.u.pos r.u.rpos

theorem nested (r : Family) : Nested r.a r.q := by
  intro i j h _
  apply Int.toNat_le_toNat
  exact sub_le_sub_left (Int.floor_mono (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.add_le_add_right h 1) r.T_pos.le)) _

theorem monotone (r : Family) (g : i ≤ j) : r.center i ≤ r.center j := by
  unfold center
  gcongr

theorem decreasing (r : Family) : Decreasing r.a r.R := by
  intro i j h _
  exact Int.floor_mono (sub_le_sub_left (mul_le_mul_of_nonneg_left (r.monotone h) r.u.spos.le) _)

theorem increasing (r : Family) (k : Fin 3) (i j : ℕ) (g : i ≤ j) (_ : j < r.a) :
    r.P k i ≤ r.P k j := by
  apply Int.floor_mono
  have w : r.z i ≤ r.z j := mul_le_mul_of_nonneg_left (r.monotone g)
    (by linarith only [r.u.ratio.1,r.u.spos])
  have t := mul_le_mul_of_nonneg_left (r.monotone g) (show 0 ≤ 1-r.u.σ by
    linarith only [r.u.slope.2])
  unfold left
  split_ifs <;> linarith only [w,t]

theorem Coherent.interlaced (u : r.Coherent) (e : r.u.Ends r.a r.β) (g : r.u.Fewer r.β) :
    Interlaces r.a r.R (Line.level r.a r.e (total r.P) r.q) := by
  apply Profile.interlace e g
  intro p
  refine ⟨r.j p,fun i w => ⟨right_iff w p,?_,?_⟩⟩
  · simpa [n] using (u.capacity w p 0).mp
  simpa [n] using (u.capacity w p 1).mpr

def Simultaneous (r : Family) := r.Coherent ∧
  Interlaces r.a r.R (Line.level r.a r.e (total r.P) r.q)

variable {K : Type*} [Field K] [CharZero K] {b : Fin 3 → K}

def jets (r : Family) (b : Fin 3 → K) (E : ℤ) :=
  taylorJets r.a E (total r.P) r.R (clear r.a r.P b) r.q

theorem Simultaneous.tests (h : r.Simultaneous) (v : ∀ i, b i ≠ 0) :
    Function.Injective (r.jets b r.e) ∧ Function.Surjective (r.jets b (r.e+1)) :=
  all_ends v r.increasing r.nested r.decreasing h.2

end Family

end
end EPI.Moment.Rotation
