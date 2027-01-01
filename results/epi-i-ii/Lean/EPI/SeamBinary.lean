import EPI.SeamFull

/-! Binary forms over arbitrary coefficient rings, indexed by the increasing exponent of the second coordinate. -/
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

def exponent (i : Fin (m+1)) := EPI.PolynomialJet.index i.rev.val i.val

theorem exp_degree (i : Fin (m+1)) : (exponent i).degree = m := by
  rw [exponent,index_degree,add_comm,rev_total]

theorem exp_inj (m : ℕ) : Function.Injective (exponent (m:=m)) := by
  intro i j h
  exact Fin.ext (index_eq.mp h).2

theorem binary_monomial (a : A) (i : Fin (m+1)) :
    monomial (exponent i) a = C a * X 0 ^ i.rev.val * X 1 ^ i.val := by
  rw [exponent,EPI.PolynomialJet.index,monomial_add_single,C_mul_X_pow_eq_monomial]

def polynomial (u : Fin (m+1) → A) : Bin A := ∑ i, monomial (exponent i) (u i)

theorem poly_hom (u : Fin (m+1) → A) : (polynomial u).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ (exp_degree i)

theorem coeff_poly (u : Fin (m+1) → A) (i : Fin (m+1)) :
    (polynomial u).coeff (exponent i) = u i := by
  simp [polynomial,coeff_monomial,(exp_inj m).eq_iff]

theorem expand (h : P.IsHomogeneous m) :
    polynomial (fun i : Fin (m+1) => P.coeff (exponent i)) = P := by
  ext q
  by_cases t : q.degree = m
  · subst m
    obtain ⟨i,y⟩ := every_index q
    have a : exponent i.rev = EPI.PolynomialJet.index i.val i.rev.val := by
      simp [exponent]
    simpa only [a,y] using coeff_poly (fun k => P.coeff (exponent k)) i.rev
  rw [(poly_hom _).coeff_eq_zero t,h.coeff_eq_zero t]

theorem eval_poly (u : Fin (m+1) → A) (a b : A) :
    Bridge.atPair a b (polynomial u) = ∑ i, u i * a^i.rev.val * b^i.val := by
  simp [polynomial,binary_monomial]

theorem leading (u : Fin (m+1) → A) : Bridge.atPair 1 0 (polynomial u) = u 0 := by
  rw [eval_poly,sum_eq_single 0]
  · simp
  · intro i _ k
    rw [zero_pow (by simpa using k : i.val ≠ 0),mul_zero]
  exact fun k => (k (mem_univ _)).elim

end
end EPI.Incidence.Coble.Seam
