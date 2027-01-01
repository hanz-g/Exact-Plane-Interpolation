import EPIPowerSeriesSeparatedNakayama
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Convert a genuine injective residue quotient into finite
generation over K[[X]] once its target is K-finite. No completeness
hypothesis on the PowerSeries module is needed. -/
noncomputable section
open scoped BigOperators

namespace EPI.PowerSeriesSeparatedNakayama
universe u v w
variable {K : Type u} [Field K] {M : Type v} [AddCommGroup M]
    [Module K M] [Module (PowerSeries K) M]
variable {W : Type w} [AddCommGroup W] [Module K W]

theorem finite_of_injective_mod_X_quotient_of_separated
    (T : M →ₗ[K] M)
    (hC : ∀ (c : K) (s : M), PowerSeries.C c • s = c • s)
    (hX : ∀ s : M, (PowerSeries.X : PowerSeries K) • s = T s)
    (f : (M ⧸ T.range) →ₗ[K] W) (hf : Function.Injective f)
    (hW : FiniteDimensional K W)
    (hSep : ∀ z : M, (∀ n : ℕ, ∃ y : M, (PowerSeries.X : PowerSeries K)^n • y = z) → z = 0) :
    Module.Finite (PowerSeries K) M := by
  classical
  let _ : FiniteDimensional K W := hW
  let Q := M ⧸ T.range
  let _ : FiniteDimensional K Q := FiniteDimensional.of_injective f hf
  let e := Module.finBasis K Q
  have hex (i : Fin (Module.finrank K Q)) : ∃ a : M, T.range.mkQ a = e i :=
    T.range.mkQ_surjective (e i)
  choose l hl using hex
  refine finite_of_finitely_generated_mod_X_of_separated l ?_ hSep
  intro z
  let c : Fin (Module.finrank K Q) → K := fun i => e.repr (T.range.mkQ z) i
  let s : M := ∑ i, c i • l i
  have hs : T.range.mkQ s = T.range.mkQ z := by
    simpa only [s,map_sum,map_smul,hl,c] using e.sum_repr (T.range.mkQ z)
  have hm : z - s ∈ T.range := (Submodule.Quotient.eq T.range).mp
    (by simpa only [Submodule.mkQ_apply] using hs.symm)
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hm
  have hsum : (∑ i, PowerSeries.C (c i) • l i) = s :=
    Finset.sum_congr rfl (fun i _ => hC (c i) (l i))
  exact ⟨c,y,((sub_eq_iff_eq_add.mp hy.symm).trans (add_comm _ _)).trans
    (congrArg₂ (fun a b : M => a + b) hsum.symm (hX y).symm)⟩

end EPI.PowerSeriesSeparatedNakayama
