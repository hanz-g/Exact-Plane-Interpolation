import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Exact.Basic

/-! I, 2.6. The Cech sequence of the tautological quotient. -/

namespace EPI.Incidence.NormalDirections.Exceptional
noncomputable section
set_option autoImplicit false
open LaurentPolynomial
open Polynomial (toLaurent X)
open scoped Polynomial LaurentPolynomial Classical
variable {R : Type*} [CommRing R]

section
/-! Paper I, Proposition 2.6. Cech splitting for the two standard frames of the exceptional quotient. -/
/-- Čech difference for the two frames of the tautological quotient.
The opposite order of the two plane coordinates accounts for the plus. -/
def difference (p q : R[X]) : R[T;T⁻¹] :=
  toLaurent p + invert (toLaurent q) * T 1

theorem difference_add (p q r s : R[X]) :
    difference (p+r) (q+s) = difference p q + difference r s := by
  unfold difference
  rw [map_add,map_add,map_add,add_mul,add_add_add_comm]

/-- Every Laurent polynomial splits between the two charts.
This computes the vanishing of Čech H¹ for this cover. -/
theorem split_overlap (f : R[T;T⁻¹]) :
    ∃ p q, difference p q = f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p,q,rfl⟩ := hf
    obtain ⟨r,s,rfl⟩ := hg
    exact ⟨_,_,difference_add p q r s⟩
  | C_mul_T n a =>
    by_cases h : 0 ≤ n
    · refine ⟨Polynomial.C a * X^n.toNat,0,?_⟩
      rw [difference,Polynomial.toLaurent_C_mul_X_pow,map_zero,map_zero,zero_mul,
        add_zero,Int.toNat_of_nonneg h]
    · refine ⟨0,Polynomial.C a * X^(1-n).toNat,?_⟩
      rw [difference,map_zero,zero_add,Polynomial.toLaurent_C_mul_X_pow,
        map_mul,invert_C,invert_T,mul_assoc,← T_add]
      rw [show -((1-n).toNat : ℤ) + 1 = n by omega]

theorem laurent_coeff (p : R[X]) (n : ℕ) : (toLaurent p).coeff n = p.coeff n := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective p.coeff n

theorem negative_coeff (p : R[X]) {n : ℤ} (hn : n < 0) : (toLaurent p).coeff n = 0 := by
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨i,rfl⟩
  exact (not_lt_of_ge (Int.natCast_nonneg i)) hn

theorem shift_coeff (f : R[T;T⁻¹]) (n j : ℤ) :
    (f * T j).coeff n = f.coeff (n-j) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    rw [add_mul]
    change (f * T j).coeff n + (g * T j).coeff n = f.coeff (n-j) + g.coeff (n-j)
    rw [hf,hg]
  | C_mul_T k a =>
    rw [mul_assoc,← T_add,← single_eq_C_mul_T,← single_eq_C_mul_T]
    change (Finsupp.single (k+j) a) n = (Finsupp.single k a) (n-j)
    simp [Finsupp.single_apply,eq_sub_iff_add_eq]
end

section
/-! Paper I, Proposition 2.6. Global sections of the quotient line on the two exceptional charts. -/
def vector (u v : R) : R[X] := Polynomial.C v - Polynomial.C u * X

theorem vector_zero (u v : R) :
    difference (vector u v) (vector v u) = 0 := by
  unfold difference vector
  rw [map_sub,map_mul,map_sub,map_mul,Polynomial.toLaurent_C,Polynomial.toLaurent_C,
    Polynomial.toLaurent_X,map_sub,map_mul,invert_C,invert_C,invert_T,
    sub_mul,mul_assoc (C v),← T_add,neg_add_cancel,T_zero,mul_one]
  exact sub_add_sub_cancel _ _ _ |>.trans (sub_self _)

theorem flip_zero {p q : R[X]} (e : difference p q = 0) : difference q p = 0 := by
  have h := congrArg (fun f : R[T;T⁻¹] => invert f * T 1) e
  change invert (difference p q) * T 1 = invert (0 : R[T;T⁻¹]) * T 1 at h
  rw [difference,map_add,map_mul,involutive_invert _,invert_T,add_mul,
    mul_assoc,← T_add,neg_add_cancel,T_zero,mul_one,map_zero,zero_mul,add_comm] at h
  exact h

theorem coefficients {p q : R[X]} (e : difference p q = 0) (n : ℕ) :
    p.coeff n + (toLaurent q).coeff (1 - (n:ℤ)) = 0 := by
  have h := congrArg (fun f : R[T;T⁻¹] => f.coeff (n:ℤ)) e
  change (toLaurent p).coeff (n:ℤ) + (invert (toLaurent q) * T 1).coeff (n:ℤ) = 0 at h
  rw [shift_coeff,invert_apply,neg_sub,laurent_coeff] at h
  exact h

theorem vector_of_zero {p q : R[X]} (e : difference p q = 0) :
    p = vector (q.coeff 0) (p.coeff 0) := by
  ext n
  rw [vector,Polynomial.coeff_sub,Polynomial.coeff_C,Polynomial.coeff_C_mul_X]
  have h := coefficients e n
  by_cases hn : n = 0
  · subst n; simp
  by_cases hn' : n = 1
  · subst n
    rw [Nat.cast_one,sub_self,← Nat.cast_zero,laurent_coeff] at h
    simp only [one_ne_zero,↓reduceIte,zero_sub]
    exact eq_neg_of_add_eq_zero_left h
  · rw [negative_coeff q (by omega : 1 - (n:ℤ) < 0),add_zero] at h
    simp [hn,hn',h]

/-- Every compatible pair of local representatives has exactly one center
motion as its source. This identification works over the center ring. -/
theorem global_vectors (p q : R[X]) :
    difference p q = 0 ↔ ∃! w : R × R, p = vector w.1 w.2 ∧ q = vector w.2 w.1 := by
  constructor
  · intro e
    refine ⟨(q.coeff 0,p.coeff 0),⟨vector_of_zero e,vector_of_zero (flip_zero e)⟩,?_⟩
    rintro ⟨u,v⟩ ⟨rfl,rfl⟩
    simp [vector]
  · rintro ⟨⟨u,v⟩,⟨rfl,rfl⟩,_⟩
    exact vector_zero u v
end

section
/-! Paper I, Proposition 2.6. Exact Cech sequence for the exceptional quotient over the center. -/
def coordinates (R : Type*) [CommRing R] : R × R →ₗ[R] R[X] × R[X] where
  toFun z := (vector z.1 z.2,vector z.2 z.1)
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    apply Prod.ext <;> simp [vector,add_mul,add_sub_add_comm]
  map_smul' := by
    rintro c ⟨a,b⟩
    apply Prod.ext <;> simp [vector,Polynomial.smul_eq_C_mul,mul_sub,mul_assoc]

def differential (R : Type*) [CommRing R] : R[X] × R[X] →ₗ[R] R[T;T⁻¹] where
  toFun z := difference z.1 z.2
  map_add' u v := difference_add _ _ _ _
  map_smul' := by
    rintro c ⟨p,q⟩
    change difference (c • p) (c • q) = c • difference p q
    rw [difference,difference,Polynomial.smul_eq_C_mul,Polynomial.smul_eq_C_mul,
      map_mul,map_mul,Polynomial.toLaurent_C,map_mul,invert_C,smul_eq_C_mul,mul_add,
      mul_assoc]

theorem coordinates_injective :
    Function.Injective (coordinates R) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have x := congrArg (fun v : R[X] × R[X] => v.1.coeff 0) h
  have y := congrArg (fun v : R[X] × R[X] => v.2.coeff 0) h
  change (vector a b).coeff 0 = (vector c d).coeff 0 at x
  change (vector b a).coeff 0 = (vector d c).coeff 0 at y
  simp [vector] at x y
  exact Prod.ext y x

theorem cech_sequence :
    Function.Injective (coordinates R) ∧ Function.Exact (coordinates R) (differential R) ∧
    Function.Surjective (differential R) := by
  refine ⟨coordinates_injective,?_,?_⟩
  · rintro ⟨p,q⟩
    change difference p q = 0 ↔ ∃ w : R × R, (vector w.1 w.2, vector w.2 w.1) = (p,q)
    constructor
    · intro h
      obtain ⟨w,⟨rfl,rfl⟩,_⟩ := (global_vectors p q).mp h
      exact ⟨w,rfl⟩
    · rintro ⟨⟨u,v⟩,e⟩
      cases e
      exact vector_zero _ _
  · intro f
    obtain ⟨p,q,h⟩ := split_overlap f
    exact ⟨(p,q),h⟩

/-- The velocity space is the kernel of the actual Laurent transition. -/
def velocitySections (R : Type*) [CommRing R] :
    (R × R) ≃ₗ[R] LinearMap.ker (differential R) :=
  (LinearEquiv.ofInjective (coordinates R) coordinates_injective).trans
    (LinearEquiv.ofEq _ _ (cech_sequence (R := R)).2.1.linearMap_ker_eq.symm)
end

end
end EPI.Incidence.NormalDirections.Exceptional
