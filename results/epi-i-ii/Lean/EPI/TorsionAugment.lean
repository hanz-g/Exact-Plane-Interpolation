import EPI.TorsionFinite

/-! Adjoin independent multiples of the curve equation to a family that is independent modulo it. This compares restrictions without selecting normal forms. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Matrix
variable {ι : Type} [Fintype ι] {x : ι → R K} {y : ι → R L}

def expand (d : Finset Exponent) (c : d → K) : R K :=
  ∑ i : d, monomial i.val (c i)

theorem expand_coeff (d : Finset Exponent) (c : d → K) (i : d) :
    (expand d c).coeff i.val = c i := by
  rw [expand,MvPolynomial.coeff_sum,sum_eq_single i]
  · simp
  · intro j _ t
    rw [coeff_monomial,ite_eq_right (fun e => t (Subtype.ext e))]
  · simp

theorem expand_self (f : R K) :
    expand f.support (fun i => f.coeff i.val) = f := by
  unfold expand
  exact (Finset.sum_attach f.support (fun i => monomial i (f.coeff i))).trans f.as_sum.symm

def augment (x : ι → R K) (f : R K) (d : Finset Exponent) : ι ⊕ d → R K :=
  Sum.elim x fun i => f * monomial i.val 1

theorem augmented_sum (x : ι → R K) (f : R K) (d : Finset Exponent) (c : ι ⊕ d → K) :
    ∑ i, c i • augment x f d i =
      (∑ i, c (Sum.inl i) • x i) + f * expand d (fun i => c (Sum.inr i)) := by
  rw [Fintype.sum_sum_type,expand,mul_sum]
  simp only [augment,Sum.elim_inl,Sum.elim_inr,← mul_smul_comm,smul_monomial,smul_eq_mul,mul_one]

theorem augmented_restriction (x : ι → R K) (f : R K) (d : Finset Exponent) (c : ι ⊕ d → K) :
    res f (∑ i, c i • augment x f d i) =
      ∑ i, c (Sum.inl i) • res f (x i) := by
  rw [augmented_sum,map_add,map_mul,res_zero.mpr (dvd_refl _),zero_mul,add_zero,map_sum]
  exact sum_congr rfl (fun i _ => map_smul _ _ _)

theorem augment_independent (e : f ≠ 0) (h : LinearIndependent K (fun i => res f (x i)))
    (d : Finset Exponent) : LinearIndependent K (augment x f d) := by
  rw [Fintype.linearIndependent_iff]
  intro c y
  have t := congrArg (res f) y
  rw [augmented_restriction,map_zero] at t
  have b : ∀ i, c (Sum.inl i) = 0 := Fintype.linearIndependent_iff.mp h _ t
  rw [augmented_sum] at y
  simp only [b,zero_smul,sum_const_zero,zero_add] at y
  have k := (mul_eq_zero.mp y).resolve_left e
  rintro (i|i)
  · exact b i
  have q := expand_coeff d (fun j => c (Sum.inr j)) i
  rw [k] at q
  exact q.symm

omit [Fintype ι] in
theorem augment_related (t : Coeff p f g) (l : ∀ i, Coeff p (x i) (y i))
    (d : Finset Exponent) (j : ι ⊕ d) :
    Coeff p (augment x f d j) (augment y g d j) := by
  cases j with
  | inl i => exact l i
  | inr i => exact (polynomialLink p).mul t (Coeff.monomial' p i.val (.one p))

end
end EPI.Incidence.Coble.Torsion
