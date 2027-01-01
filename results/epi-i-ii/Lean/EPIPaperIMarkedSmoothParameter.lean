import EPIPaperIMarkedSmoothCompare
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.RingEquiv
import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-! A direction with unit speed proves the dimension drop in the regular local ring. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

theorem regular_parameter [IsRegularLocalRing P] (ρ : P →+* K)
    (r : Function.Surjective ρ) (x : P) (w : P →+* D K)
    (u : ∀ a, (w a).fst = ρ a) (p : w x = eps 1) :
    IsRegularLocalRing (P ⧸ Ideal.span {x}) ∧
      ringKrullDim (P ⧸ Ideal.span {x}) + 1 = ringKrullDim P := by
  have hx : x ∈ maximalIdeal P := by
    rw [← ker_eq_maximalIdeal _ r,RingHom.mem_ker,← u,p]
    rfl
  have hy : x ∉ maximalIdeal P ^ 2 := by
    rw [← ker_eq_maximalIdeal _ r]
    intro e
    have t : Reads ρ (fun _ : Unit => x) w (fun _ => 1) := ⟨u,fun _ => p⟩
    exact one_ne_zero (congrArg TrivSqZeroExt.snd (p.symm.trans (t.square _ e)) : (1:K) = 0)
  have hx0 : x ≠ 0 := fun z => hy (z.symm ▸ Ideal.zero_mem _)
  exact ⟨TauCeti.IsRegularLocalRing.quotient_span_singleton hx hy,
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hx0) hx⟩

end
end EPI.Incidence.Coble.MarkedSmooth
