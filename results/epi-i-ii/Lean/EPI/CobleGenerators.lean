import EPI.CobleDimensionAll

/-! The primitive null class and its canonical translate. Both are integral on the Coble sample and on the marked geometric generic fiber. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

@[simp] theorem canonical_k : Kdot canonical = -1 := canonical_square

@[simp] theorem canonical_norm : norm canonical = -1 := canonical_square

theorem Null.fixed (u : Null a) : projection a = a := by
  rw [projection,u.orth,zero_smul,add_zero]

theorem project_canonical : projection canonical = 0 := by
  rw [projection,canonical_k]
  simp

theorem Null.shifted (u : Null a) : projection (a+canonical) = a := by
  rw [project_add,u.fixed,project_canonical,add_zero]

theorem Null.shifted_square (u : Null a) : norm (a+canonical) = -1 := by
  rw [norm_add,u.square,canonical_norm,← Kdot,u.orth]
  decide

theorem Null.shifted_k (u : Null a) : Kdot (a+canonical) = -1 := by
  rw [k_add,u.orth,canonical_k,zero_add]

theorem Null.effective (u : Null a) (v : Ten → K × K) : Effective v a :=
  effective_lower u.degree.le (u.orth.trans u.square.symm).le

theorem Null.adjacent (u : Null a) (v : Ten → K × K) : Effective v (a+canonical) := by
  refine effective_lower ?_ (u.shifted_k.trans u.shifted_square.symm).le
  change 0 ≤ a.1 + -3
  have := u.lower
  omega

theorem Primitive.prime_pair [IsAlgClosed K] (u : Primitive a) (p : ProjectionBound v)
    (i : Function.Injective v) : Integral v a ∧ Integral v (a+canonical) := by
  refine ⟨p.integral i (u.toNull.effective v) ?_ u.orth.le,
    p.integral i (u.toNull.adjacent v) ?_ (by rw [u.toNull.shifted_k];decide)⟩
  · rwa [u.toNull.fixed]
  · rwa [u.toNull.shifted]

theorem Integral.affine (h : Integral v a) (d : 0 < a.1) (u : a ≠ plane) :
    ∃ f, Actual v a f ∧ Prime f := by
  have c := h.component
  cases c with
  | atInfinity => exact (u rfl).elim
  | exceptional j => exact (lt_irrefl (0:ℤ) d).elim
  | curve x y => exact ⟨_,x,y⟩

theorem Null.not_plane (u : Null a) : a ≠ plane := by
  intro e
  have k := u.lower
  rw [e] at k
  exact (by decide : ¬ 3 ≤ plane.1) k

theorem Primitive.equation [IsAlgClosed K] (u : Primitive a) (p : ProjectionBound v)
    (i : Function.Injective v) : ∃ f, Actual v a f ∧ Prime f :=
  (u.prime_pair p i).1.affine u.degree u.toNull.not_plane

end
end EPI.Incidence.Coble
