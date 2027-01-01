import EPI.CobleFixed

/-! A nonzero restriction in degree zero has dimension exactly one and yields a one-step recurrence. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module
variable {f j : R K} {z : Div} {n : ℕ}

theorem Actual.power (u : Actual v a f) (n : ℕ) : Actual v (n • a) (f^n) := by
  induction n with
  | zero => rw [zero_smul,pow_zero];exact actual_unit _ isUnit_one
  | succ n ih => rw [succ_nsmul,pow_succ];exact ih.mul u

theorem Actual.restrict_nonzero (u : Actual v b j) (t : ¬ f ∣ j) :
    0 < finrank K (W v f b) := by
  have x : res f j ∈ W v f b := mem_W.mpr ⟨j,u.mem,rfl⟩
  exact Nat.pos_of_ne_zero fun g =>
    (Submodule.ne_bot_iff _).mpr ⟨_,x,mt res_zero.mp t⟩ (Submodule.finrank_eq_zero.mp g)

theorem Actual.step [IsAlgClosed K] (u : Actual v a f) (i : Function.Injective v)
    (p : Prime f) (m : pair b a = 0) (w : Actual v b j) (t : ¬ f ∣ j) :
    h0 v b = h0 v (b-a) + 1 := by
  have q := u.full_exact w.effective.1
  have r := w.restrict_nonzero t
  have l := u.restriction_bound i p w.effective.1 r
  rw [m] at l
  omega

theorem Primitive.disjoint_J [IsAlgClosed K] [CharZero K] (u : Primitive a)
    (e : FieldOfDefinition →+* K) (g : Actual (site (point e)) J j)
    (p : Prime j) (n : ℕ) :
    h0 (site (point e)) (n • a) = h0 (site (point e)) (n • a - J) + 1 := by
  obtain ⟨r,x,y⟩ := u.equation (sample_bound e) (sites_injective e)
  have k : Kdot J = 2 := by rw [Kdot,marked_J,pair_scale,canonical_square];decide
  have d : ¬ j ∣ r := by
    intro l
    have b := g.same_prime p x y l
    rw [b,u.orth] at k
    contradiction
  have l : pair (n • a) J = 0 := by
    rw [← natCast_zsmul a n,pair_scale,marked_J,scale_pair,← Kdot,u.orth,mul_zero,mul_zero]
  exact g.step (sites_injective e) p l (x.power n) (fun t => d (p.dvd_of_dvd_pow t))

theorem Primitive.sample_one [IsAlgClosed K] [CharZero K] (u : Primitive a)
    (e : FieldOfDefinition →+* K) : h0 (site (point e)) a = 1 := by
  obtain ⟨j,t,p⟩ := marked_equation e
  have w := u.disjoint_J e t p 1
  rw [one_smul] at w
  by_contra l
  have q := h0_positive.mp (by omega : 0 < h0 (site (point e)) (a-J))
  have h := (u.prime_pair (sample_bound e) (sites_injective e)).1
  have m := (h.2.2 q t.effective (sub_add_cancel a J).symm).resolve_right (by decide)
  have r := u.orth
  rw [sub_eq_zero.mp m,Kdot,marked_J,pair_scale,canonical_square] at r
  contradiction

end
end EPI.Incidence.Coble
