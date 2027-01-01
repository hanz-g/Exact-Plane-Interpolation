import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Paper I §13.6. Explicit inverse for the actual sextic parameter in K(X).
This is a function-field computation for the two specified coordinates; it is
not a claim about an arbitrary Scheme image or a genus theorem. -/
noncomputable section
open scoped Polynomial

namespace EPIPaperISexticRational

def inverseDen {S : Type*} [CommRing S] (f g : S) : S :=
  (89*f)^4 - 3*(89*f)^2*88*g + 88^2*g^2 - f*g^4

def inverseNum {S : Type*} [CommRing S] (f g : S) : S :=
  (89*f)^3*88 - 2*(89*f)*88^2*g - g^4

theorem inverse_cross {S : Type*} [CommRing S] (x f g : S)
    (h2 : g*x^2 = (89*f)*x-88) (h5 : x^5 = f*x-1) :
    inverseDen f g * x = inverseNum f g := by
  let a := (89:S)*f
  let b := (88:S)
  have hz : g*x^2 = a*x-b := h2
  have h3 : g^2*x^3 = (a^2-b*g)*x-a*b := by
    linear_combination (g*x+a)*hz
  have h4 : g^3*x^4 = (a^3-2*a*b*g)*x-(a^2*b-b^2*g) := by
    linear_combination (g*x)*h3+(a^2-b*g)*hz
  have h5' : g^4*x^5 = (a^4-3*a^2*b*g+b^2*g^2)*x-(a^3*b-2*a*b^2*g) := by
    linear_combination (g*x)*h4+(a^3-2*a*b*g)*hz
  change (a^4-3*a^2*b*g+b^2*g^2-f*g^4)*x = a^3*b-2*a*b^2*g-g^4
  linear_combination (g^4)*h5-h5'

variable (K : Type*) [Field K]

abbrev t : RatFunc K := RatFunc.X
def f : RatFunc K := (t K)^4 + (t K)⁻¹
def g : RatFunc K := 89*(t K)^3 + ((t K)⁻¹)^2

theorem t_mul_inv : t K * (t K)⁻¹ = 1 := mul_inv_cancel₀ RatFunc.X_ne_zero

theorem f_mul_t : f K * t K = (t K)^5+1 := by
  calc
    _ = (t K)^5 + t K * (t K)⁻¹ := by unfold f; ring
    _ = _ := by rw [t_mul_inv]

theorem g_mul_t_sq : g K * (t K)^2 = 89*(t K)^5+1 := by
  calc
    _ = 89*(t K)^5+(t K*(t K)⁻¹)^2 := by unfold g; ring
    _ = _ := by rw [t_mul_inv, one_pow]

theorem concrete_inverse_cross :
    inverseDen (f K) (g K)*t K = inverseNum (f K) (g K) := by
  apply inverse_cross
  · linear_combination g_mul_t_sq K-89*f_mul_t K
  · linear_combination -(f_mul_t K)

def fP : K[X] := Polynomial.X^5+1
def gP : K[X] := 89*Polynomial.X^5+1

def clearedDen : K[X] :=
  Polynomial.X^5*((89*fP K)^4-3*(89*fP K)^2*88*gP K+88^2*(gP K)^2) -
    fP K*(gP K)^4

@[simp] theorem map_fP :
    algebraMap K[X] (RatFunc K) (fP K) = f K*t K := by
  rw [f_mul_t]
  simp only [fP, map_add, map_pow, map_one, RatFunc.algebraMap_X]

@[simp] theorem map_gP :
    algebraMap K[X] (RatFunc K) (gP K) = g K*(t K)^2 := by
  rw [g_mul_t_sq]
  simp only [gP, map_add, map_mul, map_ofNat, map_pow, map_one, RatFunc.algebraMap_X]

theorem map_clearedDen :
    algebraMap K[X] (RatFunc K) (clearedDen K) = (t K)^9*inverseDen (f K) (g K) := by
  simp only [clearedDen, map_pow, map_mul, map_sub, map_add, map_ofNat,
    RatFunc.algebraMap_X, map_fP, map_gP, inverseDen, t]
  ring

theorem eval_clearedDen_one : (clearedDen K).eval 1 = (182570416 : K) := by
  norm_num [clearedDen, fP, gP, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]

theorem den_as_fraction :
    inverseDen (f K) (g K) =
      algebraMap K[X] (RatFunc K) (clearedDen K) /
        algebraMap K[X] (RatFunc K) (Polynomial.X^9) := by
  have hx : (t K)^9 ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [map_pow, RatFunc.algebraMap_X, eq_div_iff hx, map_clearedDen]
  exact mul_comm _ _

/-- This is genuine RatFunc.eval at 1; the proof checks that the *reduced*
denominator does not vanish there rather than treating eval as a ring map. -/
theorem inverseDen_at_one :
    RatFunc.eval (RingHom.id K) 1 (inverseDen (f K) (g K)) = (182570416 : K) := by
  let z := inverseDen (f K) (g K)
  let q : K[X] := Polynomial.X^9
  have hq : q ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hden := (RatFunc.denom_dvd (x := z) hq).2 ⟨clearedDen K, den_as_fraction K⟩
  have hqone : q.eval₂ (RingHom.id K) 1 = 1 := by
    simp [q]
  have hzden : z.denom.eval₂ (RingHom.id K) 1 ≠ 0 := by
    intro hz
    have hqzero := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero
      (RingHom.id K) 1 hden hz
    exact one_ne_zero (hqone.symm.trans hqzero)
  change RatFunc.eval (RingHom.id K) 1 z = _
  rw [RatFunc.eval, div_eq_iff hzden]
  have hp := (RatFunc.num_mul_eq_mul_denom_iff (x := z) hq).2 (den_as_fraction K)
  have hval := congrArg (fun p : K[X] => p.eval₂ (RingHom.id K) 1) hp
  have hcleared : (clearedDen K).eval₂ (RingHom.id K) 1 = (182570416 : K) := by
    rw [Polynomial.eval₂_id, eval_clearedDen_one]
  simpa only [Polynomial.eval₂_mul, hqone, mul_one, hcleared] using hval

theorem inverseDen_ne_zero [CharZero K] : inverseDen (f K) (g K) ≠ 0 := by
  intro hz
  have he := inverseDen_at_one K
  rw [hz, RatFunc.eval_zero] at he
  exact (by norm_num : (182570416 : K) ≠ 0) he.symm

theorem exact_ratfunc_inverse [CharZero K] :
    t K = inverseNum (f K) (g K) / inverseDen (f K) (g K) := by
  apply (eq_div_iff (inverseDen_ne_zero K)).2
  simpa only [mul_comm (t K) (inverseDen (f K) (g K))] using concrete_inverse_cross K

/-- The two rational coordinates generate the source function field. -/
theorem coordinates_adjoin_top [CharZero K] :
    IntermediateField.adjoin K ({f K,g K} : Set (RatFunc K)) = ⊤ := by
  let E := IntermediateField.adjoin K ({f K,g K} : Set (RatFunc K))
  have hf : f K ∈ E := IntermediateField.subset_adjoin K _ (by simp)
  have hg : g K ∈ E := IntermediateField.subset_adjoin K _ (by simp)
  have ha : (89:RatFunc K)*f K ∈ E := E.mul_mem (E.natCast_mem 89) hf
  have hb : (88:RatFunc K) ∈ E := E.natCast_mem 88
  have hx : t K ∈ E := by
    rw [exact_ratfunc_inverse K]
    apply E.div_mem
    · unfold inverseNum
      exact E.sub_mem
        (E.sub_mem (E.mul_mem (E.pow_mem ha 3) hb)
          (E.mul_mem (E.mul_mem (E.mul_mem (E.natCast_mem 2) ha) (E.pow_mem hb 2)) hg))
        (E.pow_mem hg 4)
    · unfold inverseDen
      exact E.sub_mem
        (E.add_mem (E.sub_mem (E.pow_mem ha 4)
          (E.mul_mem (E.mul_mem (E.mul_mem (E.natCast_mem 3) (E.pow_mem ha 2)) hb) hg))
          (E.mul_mem (E.pow_mem hb 2) (E.pow_mem hg 2))) (E.mul_mem hf (E.pow_mem hg 4))
  have hE : IntermediateField.adjoin K ({RatFunc.X} : Set (RatFunc K)) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  rw [RatFunc.adjoin_X] at hE
  exact top_unique hE

end EPIPaperISexticRational
