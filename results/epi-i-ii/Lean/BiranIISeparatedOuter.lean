import BiranIIStableOuter
import Mathlib.RingTheory.Filtration

/-! Krull separation on the coordinate domain eliminates the
    outer tail without requiring a bound in the statement. -/
namespace BiranII
open Module
noncomputable section
variable {K A V U : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
  [IsDomain A] [IsNoetherianRing A] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (ev : U → A →ₐ[K] K) (C : V →ₗ[K] A)
  (T : Frame K A) (u : U)

theorem exhaust_outer (h : Function.Injective C) (he : cotangentIdentity T (ev u)) :
    ∃ d, orderFlag (chartSymbol T ev C u) d = ⊥ := by
  apply outer_truncation
  intro v hv
  have hn : atPoint (ev u) ≠ ⊤ := by
    intro e
    have l := (mem_atPoint (ev u)).mp (show (1:A) ∈ atPoint (ev u) by rw [e];trivial)
    exact one_ne_zero ((map_one (ev u)).symm.trans l)
  have hz : C v ∈ ⨅ j : ℕ, (atPoint (ev u)) ^ j := by
    rw [Submodule.mem_iInf]
    intro j
    have g := hv j
    rw [flag_is_fat ev C T u he j] at g
    exact g
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ hn,Submodule.mem_bot] at hz
  exact h (hz.trans C.map_zero.symm)
end
end BiranII
