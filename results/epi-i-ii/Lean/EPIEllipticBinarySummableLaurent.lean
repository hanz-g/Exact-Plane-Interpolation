import EPIEllipticBinaryLeadingWindow
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-! Finite lower order sets imply summability in the Laurent topology. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {Y : (LaurentSeries K)ˣ} {r : ℤ} {u : ℤ → LaurentSeries K}
open WithZero MonoidWithZeroHom.ValueGroup₀


theorem laurent_nonarchimedean (K : Type*) [Field K] :
    NonarchimedeanAddGroup (LaurentSeries K) where
  is_nonarchimedean U h := by
    obtain ⟨γ,t⟩ := Valued.mem_nhds_zero.mp h
    let V := (Valued.v (R:=LaurentSeries K)).restrict.ltAddSubgroup γ
    have m : (V : Set (LaurentSeries K)) ∈ 𝓝 (0:LaurentSeries K) :=
      Valued.mem_nhds_zero.mpr ⟨γ,Set.Subset.rfl⟩
    exact ⟨⟨V,V.isOpen_of_mem_nhds m⟩,t⟩

theorem summable_by_order
    (h : ∀ H : ℤ, {d : ℤ | u d ≠ 0 ∧ (u d).order < H}.Finite) :
    Summable u := by
  let _ := laurent_nonarchimedean K
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  intro U g
  obtain ⟨γ,t⟩ := Valued.mem_nhds_zero.mp g
  let D := 1-log (embedding γ.val)
  have e : exp (-D) < embedding γ.val := by
    rw [← lt_log_iff_exp_lt (by simp)]
    dsimp [D]
    omega
  apply Filter.mem_of_superset (x:={d : ℤ | u d ≠ 0 ∧ (u d).order < D}ᶜ)
    (show _ ∈ (cofinite : Filter ℤ) from by rw [Filter.mem_cofinite,compl_compl];exact h D)
  intro d w
  apply t
  change Valued.v.restrict (u d) < _
  rw [Valued.v.restrict_lt_iff_lt_embedding]
  apply lt_of_le_of_lt _ e
  apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).mpr
  intro i a
  by_cases z : u d = 0
  · rw [z,HahnSeries.coeff_zero]
  have b : ¬(u d).order < D := fun f => w ⟨z,f⟩
  exact HahnSeries.coeff_eq_zero_of_lt_order (a.trans_le (not_lt.mp b))

end
end EPI.Elliptic.Binary
