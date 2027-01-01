import EPI.CobleFreePencil

/-! The two members in Part I, Lemma 4.2. A section of the canonical neighbour may be constant
when that neighbour is exceptional. The prescribed class keeps track of that component. -/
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

theorem subtract_canonical (a : Div) : a - canonical + (a+canonical) = a+a := by abel

theorem Actual.pencil_members {r : R K} (u : Actual v a f) (i : Function.Injective v)
    (p : Prime f) (n : Null a) (s : h0 v (a+a) = 2)
    (j : Actual v (a-canonical) r) (y : Prime r)
    (l : g ∈ sections v (a+canonical)) (e : g ≠ 0) :
    FreePencil v (a+a) (f*f) (r*g) := by
  have d := (n.adjacent v).1
  have h := sections_mul j.effective.1 d j.mem l
  rw [subtract_canonical] at h
  refine u.pencil i p n h ?_ s
  intro m
  have z := (p.dvd_or_dvd m).resolve_right (u.adjacent_not_dvd d l e)
  have b := congrArg Kdot (u.same_prime p j y z)
  rw [k_sub,n.orth,canonical_k] at b
  omega

structure PrimePencil (v : Ten → K × K) (a b : Div) : Prop where
  primitive : Primitive a
  projected : projection b = a
  positive : Kdot b = 1
  member : b = a - canonical
  component : Component v b
  first : Integral v a
  adjacent : Integral v (a+canonical)
  unique : h0 v a = 1
  rigid : h0 v (a+canonical) = 1
  pencil : h0 v (a+a) = 2
  all : ∀ n : ℕ, h0 v (n • a) = n/2+1
  members : ∃ f r g, Actual v a f ∧ Prime f ∧ Actual v b r ∧ Prime r ∧
    g ∈ sections v (a+canonical) ∧ g ≠ 0 ∧ FreePencil v (a+a) (f*f) (r*g)

theorem PrimePencil.generated (t : PrimePencil v a b) : Generated v (a+a) := by
  obtain ⟨_,_,_,u,_,_,_,_,_,s⟩ := t.members
  exact s.generated (u.nonnegative.add u.nonnegative)

theorem PrimePencil.adjacent_invariants (t : PrimePencil v a b) :
    norm (a+canonical) = -1 ∧ Kdot (a+canonical) = -1 :=
  ⟨t.primitive.toNull.shifted_square,t.primitive.toNull.shifted_k⟩

end
end EPI.Incidence.Coble
