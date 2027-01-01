import EPIPaperIActualRamifiedTraitCoefficientDecomposition
import Mathlib.RingTheory.AdjoinRoot

/-! The actual finite ramification of the power-series trait is the
monic polynomial root algebra, with exactly the old scalar embedding
expand_m and the actual new uniformizer. This identifies the ordinary
ramification used in the two node charts, not a substitute formal
parameter. The previous coefficient splitting supplies the exact power
basis and hence bijectivity. -/
namespace EPI.Incidence.Coble.OrdinarySubdivision
noncomputable section
set_option autoImplicit false
open Polynomial Module
open scoped BigOperators
universe u
variable {K : Type u} [Field K]
attribute [local instance 2100] Field.toCommRing

theorem actual_ramified_power_series_trait_iso (m : ℕ) (hm : m ≠ 0) :
    let f : (PowerSeries K)[X] := X^m - C (PowerSeries.X (R:=K))
    ∃ e : AdjoinRoot f ≃+* PowerSeries K,
      (∀ r : PowerSeries K, e (AdjoinRoot.of f r) = PowerSeries.expand m hm r) ∧
      e (AdjoinRoot.root f) = PowerSeries.X := by
  intro f
  let P := AdjoinRoot f
  let a : PowerSeries K →+* PowerSeries K := (PowerSeries.expand m hm).toRingHom
  have hp : f.eval₂ a PowerSeries.X = 0 := by
    change (X^m-C (PowerSeries.X (R:=K)) : (PowerSeries K)[X]).eval₂ a PowerSeries.X = 0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
    exact sub_eq_zero.mpr (PowerSeries.expand_X m hm (R:=K)).symm
  let E : P →+* PowerSeries K := AdjoinRoot.lift a PowerSeries.X hp
  have hOf (r : PowerSeries K) : E (AdjoinRoot.of f r) = PowerSeries.expand m hm r :=
    AdjoinRoot.lift_of hp
  have hRoot : E (AdjoinRoot.root f) = PowerSeries.X := AdjoinRoot.lift_root hp
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C (PowerSeries.X (R:=K)) hm
  have hdim : f.natDegree = m := Polynomial.natDegree_X_pow_sub_C (PowerSeries.X (R:=K))
  let B : Basis (Fin m) (PowerSeries K) P :=
    (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hdim)
  have hB (i : Fin m) : B i = AdjoinRoot.root f ^ i.val := by
    change (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hdim) i = _
    rw [Basis.reindex_apply]
    exact (AdjoinRoot.powerBasis' hf).basis_eq_pow ((finCongr hdim).symm i)
  have hSum (x : P) :
      (∑ i : Fin m, AdjoinRoot.of f (B.repr x i) * AdjoinRoot.root f ^ i.val) = x := by
    calc
      (∑ i : Fin m, AdjoinRoot.of f (B.repr x i) * AdjoinRoot.root f ^ i.val) =
          ∑ i : Fin m, B.repr x i • B i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hB i,Algebra.smul_def,AdjoinRoot.algebraMap_eq]
      _ = x := B.sum_repr x
  have hPoly (c : Fin m → PowerSeries K) :
      E (∑ i : Fin m, AdjoinRoot.of f (c i) * AdjoinRoot.root f ^ i.val) =
        ∑ i : Fin m, PowerSeries.expand m hm (c i) * PowerSeries.X ^ i.val := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_pow,hOf,hRoot]
  have hRead (x : P) :
      E x = ∑ i : Fin m, PowerSeries.expand m hm (B.repr x i) * PowerSeries.X ^ i.val :=
    (congrArg E (hSum x)).symm.trans (hPoly (fun i => B.repr x i))
  have hinj : Function.Injective E := by
    intro x y h
    have hxy : (fun i : Fin m => B.repr x i) = (fun i : Fin m => B.repr y i) :=
      (actual_ramified_series_decomposition_bijective (K:=K) m hm).1
        ((hRead x).symm.trans (h.trans (hRead y)))
    apply B.repr.injective
    exact Finsupp.ext (fun i => congrFun hxy i)
  have hsurj : Function.Surjective E := by
    intro s
    let c : Fin m → PowerSeries K := fun i => ramifiedResidueSeries i s
    refine ⟨∑ i : Fin m, AdjoinRoot.of f (c i) * AdjoinRoot.root f ^ i.val,?_⟩
    exact (hPoly c).trans (actual_ramified_series_decomposition m hm s)
  let e : P ≃+* PowerSeries K := RingEquiv.ofBijective E ⟨hinj,hsurj⟩
  exact ⟨e,hOf,hRoot⟩

end
end EPI.Incidence.Coble.OrdinarySubdivision
