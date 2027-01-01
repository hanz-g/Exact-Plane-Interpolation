import EPI.CobleSurjectiveProduct

/-! Disjointness at intersection number zero proved by generation in high degree, simultaneously on the affine chart, the line at infinity and the ten exceptional curves. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open EPI.Leading Module

open EPI.Incidence.Coble.Torsion
variable {d : ℕ}

theorem add_twist (b a : Div) (d : ℕ) : b + twist a d = twist (b+a) d := by
  simpa only [twist_zero,zero_add] using (twist_add b a 0 d).symm

theorem twist_commute (b a : Div) (d : ℕ) : b + twist a d = a + twist b d := by
  rw [add_twist,add_twist,add_comm b]

theorem Actual.disjoint (u : Actual v a f) (i : Function.Injective v) (p : Prime f)
    (t : Nonnegative b) (l : g ∈ sections v b) (e : ¬f ∣ g) (q : pair b a = 0)
    (P : Spot v) : value P a f ≠ 0 ∨ value P b g ≠ 0 := by
  obtain ⟨c,h⟩ := u.eventual_surjective i t q
  let d := c + (∑ j, (b+a).2 j).toNat
  have r := h d (Nat.le_add_right _ _)
  have w : Generated v (b+twist a d) := by
    rw [add_twist]
    exact high_free (t.add u.nonnegative) i (Nat.le_add_left _ _)
  obtain ⟨m,s,o⟩ := w.away P
  obtain ⟨z,j,y,k,rfl⟩ := u.generate_mod p l e t.1 (u.nonnegative.twisted d).1 r.le s
  rw [twist_commute,add_sub_cancel_left] at j
  rw [value_add,twist_commute,value_mul P u.nonnegative (t.twisted d) u.mem j,
    twist_commute,value_mul P t (u.nonnegative.twisted d) l k] at o
  by_contra! x
  rw [x.1,x.2,zero_mul,zero_mul,zero_add] at o
  exact o rfl

theorem Actual.free_pair (u : Actual v a f) (i : Function.Injective v) (p : Prime f)
    (n : Null a) (l : g ∈ sections v (a+a)) (e : ¬f ∣ g) (P : Spot v) :
    value P (a+a) (f*f) ≠ 0 ∨ value P (a+a) g ≠ 0 := by
  rw [value_mul P u.nonnegative u.nonnegative u.mem u.mem]
  have q : pair (a+a) a = 0 := by rw [pair_add,← norm,n.square,add_zero]
  exact (u.disjoint i p (u.nonnegative.add u.nonnegative) l e q P).imp_left
    fun h => mul_ne_zero h h

end
end EPI.Incidence.Coble
