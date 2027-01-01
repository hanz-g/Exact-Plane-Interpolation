import BiranIIOriginalMarkedCentralTauOpen

/-! Scheme-theoretic coordinate ideal of the same single marked
specialization on the physical τ chart. No family union is asserted. -/
namespace BiranII.OriginalMarkedClosedTauKernel

open MvPolynomial
open BiranII.OriginalMarkedCentralTauOpen

set_option autoImplicit false

noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsDomain R] (τ : R) (hτ : τ ≠ 0) (q : Fin 2 → R)

theorem actual_closed_tau_mark_kernel_is_map :
    RingHom.ker (tauMarkedClosedEval τ hτ q) =
      (RingHom.ker (firstDNCMarkedTauChartEval τ hτ q)).map
        (Ideal.Quotient.mk (tauParameterCut τ hτ)) := by
  let A := firstDNCActualTauChart τ hτ
  let κ : firstDNCPoly R →+* A := algebraMap (firstDNCPoly R) A
  let c : R →+* A := κ.comp C
  let J := tauParameterCut τ hτ
  let k := Ideal.Quotient.mk J
  let e := firstDNCMarkedTauChartEval τ hτ q
  let e₀ := tauMarkedClosedEval τ hτ q
  let μ := Ideal.Quotient.mk (Ideal.span ({τ} : Set R))
  have hcomp : e₀.comp k = μ.comp e := tau_marked_closed_eval_comp_mk τ hτ q
  have hcoeff (r : R) : e (c r) = r := firstDNCMarkedTauChartEval_coeff τ hτ q r
  have hkτ : k (c τ) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change c τ ∈ Ideal.span ({c τ} : Set A)
    exact Ideal.subset_span (Set.mem_singleton _)
  have hkill (r : R) (hr : μ r = 0) : k (c r) = 0 := by
    have hmem : r ∈ Ideal.span ({τ} : Set R) := Ideal.Quotient.eq_zero_iff_mem.mp hr
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hmem
    rw [hb, map_mul, map_mul, hkτ, zero_mul]
  have hread (a : A) : e₀ (k a) = μ (e a) :=
    RingHom.congr_fun hcomp a
  have hk : Function.Surjective k := Ideal.Quotient.mk_surjective
  apply le_antisymm
  · intro y hy
    obtain ⟨a, rfl⟩ := hk y
    have hμ : μ (e a) = 0 := (hread a).symm.trans (RingHom.mem_ker.mp hy)
    let b := a - c (e a)
    have hb : b ∈ RingHom.ker e := by
      change e (a - c (e a)) = 0
      rw [map_sub, hcoeff, sub_self]
    have heq : k b = k a := by
      change k (a - c (e a)) = k a
      rw [map_sub, hkill (e a) hμ, sub_zero]
    have hm : k b ∈ (RingHom.ker e).map k := Ideal.mem_map_of_mem k hb
    exact heq ▸ hm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change e₀ (k a) = 0
    exact (hread a).trans (by rw [RingHom.mem_ker.mp ha, map_zero])

def actualClosedTauMarkGenerator (j : Fin 2) : tauClosedRing τ hτ :=
  Ideal.Quotient.mk (tauParameterCut τ hτ) (firstDNCActualRatio τ hτ j -
    algebraMap (firstDNCPoly R) (firstDNCActualTauChart τ hτ) (C (q j)))

theorem actual_closed_tau_mark_kernel_pair :
    RingHom.ker (tauMarkedClosedEval τ hτ q) =
      Ideal.span {actualClosedTauMarkGenerator τ hτ q 0, actualClosedTauMarkGenerator τ hτ q 1} := by
  rw [actual_closed_tau_mark_kernel_is_map, firstDNCMarkedTauChartEval_kernel, Ideal.map_span,
    ← Set.range_comp']
  change Ideal.span (Set.range (actualClosedTauMarkGenerator τ hτ q)) = _
  apply congrArg Ideal.span
  ext a
  constructor
  · rintro ⟨j, rfl⟩
    have hy : j = 0 ∨ j = 1 := by omega
    rcases hy with rfl | rfl <;> simp
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

end
end BiranII.OriginalMarkedClosedTauKernel
