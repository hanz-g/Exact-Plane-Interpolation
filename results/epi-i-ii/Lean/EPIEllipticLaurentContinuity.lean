import EPIEllipticJetVanishing
import Mathlib.RingTheory.LaurentSeries

/-! The Laurent series field is an actual Hausdorff topological coefficient field for the theta calculation. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open scoped PowerSeries.WithPiTopology
variable {S : Type*} [Field S] {f : PowerSeries K →+* S} {P R T : Sˣ}
variable {a c : ℤ → ℤ → S} {i : Index n l}

open scoped LaurentSeries
open WithZero Filter Topology

open MonoidWithZeroHom.ValueGroup₀

theorem laurent_continuous [TopologicalSpace K] [DiscreteTopology K] :
    Continuous (algebraMap (PowerSeries K) (LaurentSeries K)) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  intro U g
  obtain ⟨γ,t⟩ := Valued.mem_nhds_zero.mp g
  let d := 1-(log (embedding γ.val))
  have e : exp (-(d.toNat:ℤ)) < embedding γ.val := by
    rw [← lt_log_iff_exp_lt (by simp)]
    dsimp [d]
    omega
  have q : ∀ᶠ a : PowerSeries K in 𝓝 0, ∀ i ∈ Finset.range d.toNat, coeff i a = 0 := by
    apply (eventually_all_finite (Finset.range d.toNat).finite_toSet).mpr
    intro i _
    have u := (WithPiTopology.continuous_coeff K i).continuousAt (x:=0)
    rw [ContinuousAt,map_zero] at u
    exact u.eventually (show ∀ᶠ b : K in 𝓝 0, b = 0 by simp)
  apply Filter.mem_of_superset q
  intro a h
  apply t
  change Valued.v.restrict (algebraMap (PowerSeries K) (LaurentSeries K) a) < _
  rw [Valued.v.restrict_lt_iff_lt_embedding,LaurentSeries.coe_algebraMap]
  apply lt_of_le_of_lt _ e
  exact (LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero K a).mpr
    fun i k => h i (mem_range.mpr k)

end
end EPI.Elliptic
