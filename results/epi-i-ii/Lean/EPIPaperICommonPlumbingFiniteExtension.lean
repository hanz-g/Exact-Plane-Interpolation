import EPIPaperICommonPlumbingInvariantStalk
import EPIPaperIActualRamifiedPowerSeriesTraitIso

/-! I, §7.1. Fix the geometric field while changing the power series ring by a finite flat power substitution. -/

namespace EPI.FastChain.Plumbing
noncomputable section
set_option autoImplicit false
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K]
    {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A}
open PowerSeries

section
/-! I, §7.1. An embedding of the original generic trait extends across any positive power change of base in the same algebraic closure. -/
open EPI.Incidence.Coble.OrdinarySubdivision
variable {e : ℕ} {F L : Type u} [Field F] [Field L]

theorem injective_of_parameter (f : PowerSeries K →+* F) (t : f X ≠ 0) :
    Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot,RingHom.ker_eq_bot_iff_eq_zero]
  intro a h
  by_contra z
  have u : IsUnit a.divXPowOrder := by
    rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,Ne,constantCoeff_divXPowOrder_eq_zero_iff]
    exact z
  have v := mul_ne_zero (pow_ne_zero a.order.toNat t) (u.map f).ne_zero
  rw [← map_pow,← map_mul,X_pow_order_mul_divXPowOrder] at v
  exact v h

/-- Fix an embedding of the *new* fraction field into the already chosen
geometric field. This keeps the original marked curve unchanged. -/
theorem fraction_lift [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [IsAlgClosed F] (he : e ≠ 0) (f : PowerSeries K →+* F) (a : Function.Injective f) :
    ∃ g : L →+* F, ∀ s, g (algebraMap (PowerSeries K) L (expand e he s)) = f s := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq (f X) (Nat.pos_of_ne_zero he)
  obtain ⟨d,v,w⟩ := actual_ramified_power_series_trait_iso (K:=K) e he
  let p := Polynomial.X^e - Polynomial.C (X : PowerSeries K)
  have z : p.eval₂ f u = 0 := by
    unfold p
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
        Polynomial.eval₂_C,h,sub_self]
  let r := (AdjoinRoot.lift f u z).comp d.symm.toRingHom
  have k : r X ≠ 0 := by
    change AdjoinRoot.lift f u z (d.symm X) ≠ 0
    rw [show d.symm X = AdjoinRoot.root p from d.symm_apply_eq.mpr w.symm,AdjoinRoot.lift_root]
    exact fun b => (map_ne_zero_iff _ a).mpr X_ne_zero (h.symm.trans (by rw [b,zero_pow he]))
  refine ⟨IsFractionRing.lift (injective_of_parameter r k),fun s => ?_⟩
  rw [IsFractionRing.lift_algebraMap]
  change AdjoinRoot.lift f u z (d.symm (expand e he s)) = _
  rw [← v,RingEquiv.symm_apply_apply,AdjoinRoot.lift_of]
end

section
/-! I, §7.1. Finiteness and flatness of the same power substitution follow from its monic root presentation. -/
open EPI.Incidence.Coble.OrdinarySubdivision
variable {e : ℕ} {F L : Type u} [Field F] [Field L]

theorem finite_flat_power (K : Type u) [Field K] (he : e ≠ 0) :
    (expand e he (R:=K)).toRingHom.Finite ∧ (expand e he (R:=K)).toRingHom.Flat := by
  obtain ⟨d,v,_⟩ := actual_ramified_power_series_trait_iso (K:=K) e he
  let p := Polynomial.X^e - Polynomial.C (X : PowerSeries K)
  have z : p.Monic := Polynomial.monic_X_pow_sub_C _ he
  let B := (AdjoinRoot.powerBasis' z).basis
  have : Module.Free (PowerSeries K) (AdjoinRoot p) := Module.Free.of_basis B
  have : Module.Finite (PowerSeries K) (AdjoinRoot p) := Module.Finite.of_basis B
  have y : (expand e he (R:=K)).toRingHom =
      d.toRingHom.comp (algebraMap (PowerSeries K) (AdjoinRoot p)) :=
    RingHom.ext (fun a => (v a).symm)
  rw [y]
  exact ⟨(RingHom.Finite.of_surjective _ d.surjective).comp
    (RingHom.finite_algebraMap.mpr inferInstance),
    (RingHom.flat_algebraMap_iff.mpr inferInstance).comp
      (RingHom.Flat.of_bijective d.bijective)⟩
end

end
end EPI.FastChain.Plumbing
