import EPIPaperICommonSymmetricDirectionRecover
import EPIPaperICommonSymmetricDirectionProfile

/-! A sharp stabilizer theorem for any profile with an attained maximal jump on an effective Cartier chart -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
universe u v
open Polynomial
variable {A : Type u} [CommRing A] {J : Ideal A} {u₀ : ℕ → ℕ}
variable {k m d : ℕ} {p : A[X]}

open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
variable {V : ModuleCat.{u} A}


variable {b c : Module.Basis Bool A V} {t : A} {l : ℕ}

theorem carries.depth (h : carries b c (Ideal.span {t}) u₀ m)
    (s : Monotone u₀) (reg : IsLeftRegular t) (w : k+(l+1) = m)
    (unit : IsUnit ((l+1 : ℕ) : A)) (step : u₀ k + d ≤ u₀ (k+1)) :
    c.repr (b false) true ∈ (Ideal.span {t}) ^ d := by
  have r : t^(u₀ k) ∈ (Ideal.span {t}) ^ u₀ k := by
    rw [Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  have z := h.jump s w r
  rw [Ideal.unit_mul_mem_iff_mem _ unit] at z
  have p := Ideal.pow_le_pow_right step z
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_add] at p
  obtain ⟨x,hx⟩ := p
  rw [mul_assoc] at hx
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact ⟨x,reg.pow _ hx⟩

theorem carries.of_entry (s : Monotone u₀) (h : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (e : c.repr (b false) true ∈ J ^ d) (m : ℕ) : carries b c J u₀ m := by
  intro v r
  exact direction_le s h b c e (LinearEquiv.apply_symm_apply _ _).symm r

theorem carries_iff_depth (s : Monotone u₀) (reg : IsLeftRegular t) (w : k+(l+1) = m)
    (unit : IsUnit ((l+1 : ℕ) : A)) (h : ∀ i, u₀ (i+1) ≤ u₀ i + d)
    (step : u₀ (k+1) = u₀ k + d) :
    carries b c (Ideal.span {t}) u₀ m ↔
      c.repr (b false) true ∈ (Ideal.span {t}) ^ d :=
  ⟨fun p => p.depth s reg w unit step.ge,fun e => carries.of_entry s h e _⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
