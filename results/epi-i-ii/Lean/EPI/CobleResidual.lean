import EPI.CoblePositive

/-! The restriction to a positive prime has dimension at most one. The residual class is nonzero, and the strict projection bound forces coefficient one. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open Module EPI.Incidence.Coble.Torsion
variable {q n : ℕ}

theorem Null.orthogonal_prime (t : Null a) (h : projection b = q • a) : pair a b = 0 := by
  have e := congrArg (pair a) h
  rw [projection,add_pair,scale_pair,← Kdot,t.orth,← natCast_zsmul a q,scale_pair,← norm,
    t.square] at e
  simpa using e

theorem Null.residual [IsAlgClosed K] (t : Null a) (i : Function.Injective v)
    (c : Component v b) (k : 0 < Kdot b) (h : projection b = q • a) (s : h0 v (a+a) = 2) :
    Effective v (a+a-b) ∧ a+a-b ≠ 0 := by
  obtain ⟨g,j,y⟩ := c.positive_affine k
  have r := j.restrict_le i y (a+a)
  rw [s,pair_add,t.orthogonal_prime h] at r
  refine ⟨h0_positive.mp (by omega),fun m => ?_⟩
  rw [← sub_eq_zero.mp m,k_add,t.orth] at k
  omega

theorem Null.coefficient [IsAlgClosed K] (t : Null a) (i : Function.Injective v)
    (c : Component v b) (k : 0 < Kdot b) (h : projection b = q • a) (s : h0 v (a+a) = 2)
    (j : StrictBound v) : q = 1 := by
  obtain ⟨u,l⟩ := t.residual i c k h s
  have y := j.positive u l
  rw [k_sub,k_add,t.orth,Prod.fst_sub,Prod.fst_add] at y
  have z := (j.component c).1
  have g : (projection b).1 = (q:ℤ) * a.1 := by rw [h,Prod.smul_fst,nsmul_eq_mul]
  rw [projection_degree] at g z
  have a' := t.degree
  have : q < 2 := by
    by_contra! m
    nlinarith [show (2:ℤ) ≤ q by omega]
  have : q ≠ 0 := fun w => by rw [w,Int.natCast_zero,zero_mul] at g;omega
  omega

theorem Null.canonical_bound [IsAlgClosed K] (t : Null a) (i : Function.Injective v)
    (c : Component v b) (h : projection b = q • a) : Kdot b ≤ 2 := by
  apply (adjunction_null _ (c.adjunction i)).2
  rw [h,← natCast_zsmul a q,norm_scale,t.square,mul_zero]

end
end EPI.Incidence.Coble
