import EPI.SexticMatrix
import EPI.CubicTrace
import Mathlib.Algebra.Polynomial.Taylor

/-! Why the two constant pair tests need no pivots. The diagonal
trace is a scalar multiple of P(−X)^U at the degree boundary. -/
namespace EPI.Sextic.Sample
open Polynomial Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

abbrev Contact := Fin 5 × Fin 2 × Bool

def opposite (e : Contact) : F := -atBranch e.1 e.2.1 e.2.2

theorem opposite_inj : Function.Injective opposite := by
  have h : ∀ x y, opposite x = opposite y → x = y := by decide +kernel
  exact fun x y => h x y

theorem contact_prod : ∀ j i s,
    ∏ e : Contact, (atBranch j i s - opposite e) = value (-atBranch j i s) := by decide +kernel

variable {H Q U L : ℕ}

def trace (v : Col H Q → F) : F[X] := ∑ b, monomial (weight b) (v b)

theorem trace_bound (v : Col H Q → F) : (trace v).natDegree ≤ H + 2*Q := by
  refine natDegree_sum_le_of_forall_le _ _ fun b _ => (natDegree_monomial_le _).trans ?_
  unfold weight
  omega

theorem trace_opposite (v : Col H Q → F) (a : F) (l : ℕ) :
    (taylor (-a) (trace v)).coeff l =
      ∑ b, jet a b.1.val b.2.val 0 l * v b := by
  rw [taylor_coeff,trace,map_sum,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hasseDeriv_monomial,eval_monomial]
  simp only [weight,jet,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero]
  ring

theorem mem_zero {l : ℕ} (hl : l < U) (a : Fin 2) (s : Bool) :
    Test.opposite a s 0 l ∈ tests U L := by
  have a₀ : a ∈ ([0,1] : List (Fin 2)) := by fin_cases a <;> decide
  have s₀ : s ∈ [false,true] := by cases s <;> decide
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨a,a₀,?_⟩
  refine List.mem_flatMap.mpr ⟨s,s₀,?_⟩
  exact List.mem_map.mpr ⟨l,List.mem_range.mpr (by simpa),rfl⟩

theorem trace_divisible (v : Col H Q → F) (hv : complete H Q U L *ᵥ v = 0) :
    Cubic.divisor opposite (fun _ => U) ∣ trace v := by
  unfold Cubic.divisor
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro i _ j _ hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (opposite_inj.ne hij)))).pow
  rintro ⟨g,a,s⟩ _
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro l hl
  obtain ⟨e,he⟩ := List.mem_iff_get.mp (mem_zero (L := L) hl a s)
  have e₀ := congrFun hv (g,e)
  rw [mulVec_apply_eq_sum] at e₀
  simp only [complete,of_apply,he,entry,Pi.zero_apply] at e₀
  rw [opposite,trace_opposite]
  exact e₀

theorem trace_shape (v : Col H Q → F) (hv : complete H Q U L *ᵥ v = 0)
    (hd : H+2*Q ≤ 20*U) :
    ∃ t : F, trace v = Cubic.divisor opposite (fun _ => U) * C t := by
  obtain ⟨g,hg⟩ := trace_divisible v hv
  by_cases hz : g = 0
  · exact ⟨0,by rw [hg,hz,map_zero]⟩
  have h := trace_bound v
  rw [hg,natDegree_mul (Cubic.divisor_monic _ _).ne_zero hz,Cubic.divisor_degree] at h
  have len : ∑ _e : Contact, U = 20*U := by simp [Contact]
  rw [len] at h
  exact ⟨g.coeff 0,hg.trans (congrArg (_ * ·) (eq_C_of_natDegree_eq_zero (by omega)))⟩

end
end EPI.Sextic.Sample
