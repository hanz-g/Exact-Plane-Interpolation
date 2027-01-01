import EPI.CobleInduction

/-! On a marked deformation with two distinct prime curves of positive canonical intersection, a nonzero effective divisor cannot project to zero. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

theorem Actual.same_prime (u : Actual v a f) (h : Prime f) (t : Actual v b g)
    (p : Prime g) (d : f ∣ g) : a = b := by
  obtain ⟨r,e⟩ := d
  have l := (p.irreducible.isUnit_or_isUnit e).resolve_left h.not_isUnit
  rw [e] at t
  have := (u.mul (actual_unit v l)).unique t
  rwa [add_zero] at this

theorem Actual.meets (u : Actual v a f) (h : Prime f) (t : Actual v b g)
    (p : Prime g) (i : Function.Injective v) (d : a ≠ b) : 0 ≤ pair a b := by
  rw [commute]
  exact u.intersection i h t.mem t.effective.1 (fun e => d (u.same_prime h t p e))

theorem zero_pairing (n : ℕ) (k : 0 < Kdot a) (p : 0 < n) :
    pair (n • J) a < 0 := by
  rw [← natCast_zsmul J n,pair_scale,marked_J,pair_scale,commute]
  exact mul_neg_of_pos_of_neg (Int.natCast_pos.mpr p)
    (mul_neg_of_neg_of_pos (by decide) k)

theorem joint_prime (s : ProjectionBound v) (i : Function.Injective v)
    (x : Actual v a f) (y : Actual v b g) (h : Prime f) (p : Prime g)
    (t : 0 < Kdot a) (q : 0 < Kdot b) (d : a ≠ b) (u : Component v z) :
    Future (projection z) := by
  rcases s u.effective with ⟨n,rfl⟩|w
  · have l : Kdot (n • J) = 2*(n:ℤ) := by
      rw [Kdot,← natCast_zsmul J n,pair_scale,marked_J,pair_scale,canonical_square]
      ring
    generalize e : n • J = z at u
    rw [e] at l
    cases u with
    | atInfinity => simp [k_formula,plane] at l;omega
    | exceptional j => rw [exceptional_k] at l;omega
    | curve r k =>
      have pos : 0 < n := by
        have m := positive_degree k.ne_zero k.not_isUnit
        have c := r.degree
        rw [← e] at c
        by_contra! j
        rw [Nat.eq_zero_of_le_zero j,zero_smul] at c
        change (_:ℤ) = 0 at c
        omega
      subst z
      by_cases z₁ : n • J = a
      · exact absurd (r.meets k y p i (z₁.symm ▸ d)) (not_le.mpr (zero_pairing n q pos))
      exact absurd (r.meets k x h i z₁) (not_le.mpr (zero_pairing n t pos))
  exact w

end
end EPI.Incidence.Coble
