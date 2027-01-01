import EPI.SeamBinary

/-! The inverse construction has bihomogeneous coefficients. It produces a binary form of degree twice the number of pairs in every layer. -/
namespace EPI.Incidence.Coble.Seam
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
variable {K : Type*} [Field K] {v : Ten → K × K} {f g j : R K}
variable {d n m r : ℕ} {e : FieldOfDefinition →+* K}
open Image


open Bridge BiranII
variable {A : Type*} [CommRing A] {P : Bin A} {B C' : Bin (Bin K)}

def inner (m : ℕ) (B : Bin (Bin K)) := ∀ u, (B.coeff u).IsHomogeneous m

theorem inner.add (h : inner m B) (t : inner m C') : inner m (B+C') := by
  intro u
  exact (h u).add (t u)

theorem inner.mul (h : inner m B) (t : inner n C') : inner (m+n) (B*C') := by
  intro u
  rw [coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun v _ => (h v.1).mul (t v.2)

theorem inner.const (h : f.IsHomogeneous m) : inner m (C f) := by
  intro u
  rw [coeff_C]
  split
  · exact h
  exact isHomogeneous_zero ..

theorem inner.var (i : Fin 2) : inner 0 (X i : Bin (Bin K)) := by
  intro u
  rw [coeff_X]
  split
  · exact isHomogeneous_one ..
  exact isHomogeneous_zero ..

theorem inner.pow (h : inner m B) (d : ℕ) : inner (m*d) (B^d) := by
  induction d with
  | zero =>
    rw [mul_zero,pow_zero,← map_one (C : Bin K →+* Bin (Bin K))]
    exact inner.const (isHomogeneous_one ..)
  | succ d k =>
    rw [Nat.mul_succ,pow_succ]
    exact k.mul h

theorem inner.sum {ι : Type*} (s : Finset ι) (p : ι → Bin (Bin K))
    (h : ∀ i ∈ s, inner n (p i)) : inner n (∑ i ∈ s, p i) := by
  intro u
  rw [coeff_sum]
  exact IsHomogeneous.sum _ _ _ fun i w => h i w u

theorem inner.transformed {p s q : Bin K} (h : p.IsHomogeneous m) (l : s.IsHomogeneous 2)
    (k : q.IsHomogeneous 2) :
    inner (2*m) (Bridge.change s q (MvPolynomial.map C p)) := by
  have a : inner 2 (Bridge.change s q (X 0)) := by
    simp [Bridge.change,plug]
    exact (inner.const l).mul (inner.var _)
  have b : inner 2 (Bridge.change s q (X 1)) := by
    simp [Bridge.change,plug]
    exact ((inner.const l).mul (inner.var _)).add ((inner.const k).mul (inner.var _))
  rw [← expand h,polynomial,map_sum,map_sum]
  apply inner.sum
  intro i _
  simp only [binary_monomial,map_mul,map_C,map_pow,map_X,show ∀ c : Bin K, Bridge.change s q (C c) = C c by
      intro c;simp [Bridge.change,plug]]
  have t := ((inner.const (isHomogeneous_C (Fin 2) (p.coeff (exponent i)))).mul
    (a.pow i.rev.val)).mul (b.pow i.val)
  rwa [zero_add,← mul_add,add_comm i.rev.val,rev_total] at t

end
end EPI.Incidence.Coble.Seam
