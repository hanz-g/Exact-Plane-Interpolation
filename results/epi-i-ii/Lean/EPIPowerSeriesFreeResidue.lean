import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The genuine residue quotient associated to an actual X action on a
finite free power-series module: reduce its own basis, not an
unrelated comparison vector space. -/
noncomputable section
open scoped BigOperators

namespace EPI.PowerSeriesFreeResidue
universe u v
variable {K : Type u} [Field K] {M : Type v} [AddCommGroup M]
    [Module K M] [Module (PowerSeries K) M]
    [Module.Free (PowerSeries K) M] [Module.Finite (PowerSeries K) M]

private abbrev R (K : Type u) := PowerSeries K

theorem finrank_quotient_X_range_eq
    (T : M →ₗ[K] M)
    (hC : ∀ (c : K) (m : M), PowerSeries.C c • m = c • m)
    (hX : ∀ m : M, (PowerSeries.X : R K) • m = T m) :
    Module.finrank K (M ⧸ T.range) = Module.finrank (R K) M := by
  classical
  let _ : StrongRankCondition (R K) := commRing_strongRankCondition (R K)
  let ι := Module.Free.ChooseBasisIndex (R K) M
  let b : Module.Basis ι (R K) M := Module.Free.chooseBasis (R K) M
  let f : M →ₗ[K] M ⧸ T.range := T.range.mkQ
  let v : ι → M ⧸ T.range := fun i => f (b i)
  have hzero (m : M) : f (T m) = 0 := by
    change (Submodule.Quotient.mk (p := T.range) (T m) : M ⧸ T.range) = 0
    exact (Submodule.Quotient.mk_eq_zero (p := T.range)).mpr (LinearMap.mem_range_self T m)
  have hind : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let z : M := ∑ j, g j • b j
    have hz : f z = 0 := by
      change f (∑ j, g j • b j) = 0
      rw [map_sum]
      simpa only [map_smul, v] using hg
    have hz' : z ∈ T.range :=
      (Submodule.Quotient.mk_eq_zero (p := T.range)).mp hz
    obtain ⟨m, hm⟩ := LinearMap.mem_range.mp hz'
    have hsum : (∑ j, PowerSeries.C (g j) • b j) = z :=
      Finset.sum_congr rfl (fun j _ => hC (g j) (b j))
    have hsum' : (∑ j, PowerSeries.C (g j) • b j) = (PowerSeries.X : R K) • m :=
      hsum.trans (hm.symm.trans (hX m).symm)
    have hcoord : b.coord i (∑ j, PowerSeries.C (g j) • b j) = PowerSeries.C (g i) := by
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hji.symm, smul_zero]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    have hcoef : PowerSeries.C (g i) = PowerSeries.X * b.coord i m :=
      hcoord.symm.trans ((congrArg (b.coord i) hsum').trans (map_smul (b.coord i) _ _))
    have hout := congrArg (PowerSeries.constantCoeff : R K →+* K) hcoef
    simpa only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul] using hout
  have hspan : (⊤ : Submodule K (M ⧸ T.range)) ≤ Submodule.span K (Set.range v) := by
    intro y _
    obtain ⟨m, rfl⟩ := T.range.mkQ_surjective y
    have hterm (i : ι) :
        f (b.repr m i • b i) = PowerSeries.constantCoeff (b.repr m i) • v i := by
      let a : R K := PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (b.repr m i)
      let c : K := PowerSeries.constantCoeff (b.repr m i)
      have ha : b.repr m i = PowerSeries.X * a + PowerSeries.C c :=
        PowerSeries.eq_X_mul_shift_add_const (b.repr m i)
      have hdecomp : b.repr m i • b i = T (a • b i) + c • b i := by
        calc
          b.repr m i • b i = (PowerSeries.X * a + PowerSeries.C c) • b i :=
            congrArg (fun p : R K => p • b i) ha
          _ = T (a • b i) + c • b i :=
            (add_smul _ _ _).trans (congrArg₂ (fun x y : M => x + y)
              ((mul_smul _ _ _).trans (hX (a • b i))) (hC c (b i)))
      change f (b.repr m i • b i) = c • f (b i)
      rw [hdecomp, map_add, hzero, map_smul, zero_add]
    have hs : f m = ∑ i, PowerSeries.constantCoeff (b.repr m i) • v i :=
      ((congrArg f (b.sum_repr m).symm).trans (map_sum f _ _)).trans
        (Finset.sum_congr rfl (fun i _ => hterm i))
    change f m ∈ Submodule.span K (Set.range v)
    rw [hs]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i)))
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hind hspan)).trans
    (Module.finrank_eq_card_basis b).symm

end EPI.PowerSeriesFreeResidue
