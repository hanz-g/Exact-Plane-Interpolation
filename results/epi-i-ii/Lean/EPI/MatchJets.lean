import EPI.MatchPairing

/-! A common affine direction works for every quotient in any finite
list. The vectors use the Taylor coefficients of the polynomial with
vector coefficients v, so binomial factors and zero orders are included. -/
namespace EPI.Matching
open Finset Module LinearMap
noncomputable section
set_option autoImplicit false

variable {I : Type*} [DecidableEq I]

open BiranII Filter
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n a : ℕ}

theorem expand_vector (f : Fin n → K) :
    ∑ i, f i • Pi.single i (1 : K) = f := by
  ext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem shift_entry (t : K) (f : Fin n → K) (j : Fin n) :
    shift t n f j = ∑ i, shift t n (Pi.single i 1) j * f i := by
  have e := congrArg (shift t n) (expand_vector f)
  rw [map_sum] at e
  rw [← e,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

def jet (v : Fin n → V) (t : K) (j : Fin n) :=
  ∑ i, shift t n (Pi.single i 1) j • v i

def initial (v : Fin n → V) (t : K) (h : a ≤ n) (j : Fin a) := jet v t (j.castLE h)

theorem test_initial (U : Submodule K V) (v : Fin n → V) (t : K) (h : a ≤ n) :
    tests U (initial v t h) =
        (takeRows h).comp ((shift t n).toLinearMap.comp (tests U v)) := by
  ext f j
  change f.val (jet v t (j.castLE h)) = shift t n (tests U v f) (j.castLE h)
  rw [shift_entry,jet,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul];rfl

theorem jet_in_span (v : Fin n → V) (t : K) (h : a ≤ n) :
    vectors K (initial v t h) ≤ vectors K v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  unfold initial jet
  exact Submodule.sum_mem (vectors K v) fun i _ =>
    Submodule.smul_mem (vectors K v) _ (show v i ∈ vectors K v from
      Submodule.subset_span (Set.mem_range_self i))

theorem jet_growth [CharZero K] [FiniteDimensional K V]
    (v : Fin n → V) (h : a ≤ n) (U : Submodule K V) :
    ∀ᶠ (t : K) in cofinite, finrank K ↥(U ⊔ vectors K (initial v t h)) =
        min (finrank K U + a) (finrank K ↥(U ⊔ vectors K v)) := by
  filter_upwards [shifted_rows (range (tests U v)) h] with t ht
  rw [← tests_size,← tests_size U v,test_initial,range_comp,range_comp,ht]
  omega

end
end EPI.Matching
