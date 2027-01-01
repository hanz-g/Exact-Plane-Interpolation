import EPI.ConicPoles
import EPI.MatchExpansion

/-! Add the actual polynomial lifts and separate their pole slots
before taking any quotient by the local jet equations. -/
namespace EPI.Quartet.Conic
open EPIOneMarkedRees EPI.PolynomialJet EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K} {p q u v : R K}
open EPI.Leading


open Filter EPI.Polar EPI.Matching
variable {r : K}

open Finset
variable {e n : ℕ}

theorem lift_zero : Lift a b c d e m 0 0 :=
  ⟨0,⟨zero_mem _,zero_mem _,zero_mem _,zero_mem _⟩,
    ⟨by simp,by rw [map_zero],by rw [map_zero]⟩⟩

theorem lift_sum {I : Type*} (s : Finset I) (f g : I → R K)
    (h : ∀ i, Lift a b c d e m (f i) (g i)) :
    Lift a b c d e m (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact lift_zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

def termsAt (m : ℕ) (y : Fin m → K → R K) (f : Fin m → K) (t : K) : R K :=
  ∑ i, ((t^(m-i.val))⁻¹*f i) • y i t

theorem split_sum (l : m ≤ n) (y : Fin n → K → R K) (f : Fin n → K) (t : K) :
    ∑ i, f i • ((t^(m-i.val))⁻¹ • y i t) =
      termsAt m (fun i => y (i.castLE l)) (fun i => f (i.castLE l)) t +
      ∑ i : Fin n with ¬ i.val < m, f i • y i t := by
  rw [← sum_filter_add_sum_filter_not _ (fun i : Fin n => i.val < m)]
  congr 1
  · symm
    refine sum_bij (fun i _ => i.castLE l) ?_ ?_ ?_ ?_
    · exact fun i _ => mem_filter.mpr ⟨mem_univ _,i.isLt⟩
    · exact fun _ _ _ _ e => Fin.ext (congrArg (fun z : Fin n => z.val) e)
    · exact fun i h => ⟨⟨i.val,(mem_filter.mp h).2⟩,mem_univ _,rfl⟩
    intro i _
    rw [smul_smul,mul_comm]
    rfl
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt (mem_filter.mp hi).2),pow_zero,inv_one,one_smul]

end
end EPI.Quartet.Conic
