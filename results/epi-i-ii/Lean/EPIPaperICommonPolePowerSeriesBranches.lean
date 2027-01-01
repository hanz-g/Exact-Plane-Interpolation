import EPIPaperICommonPoleCyclicFloor
import EPIPaperICommonSpecializationRegularityFromNodes
import EPIPaperICommonLineCoverDirectImage

/-! I, §7.1. The actual substitutions on the two Laurent charts give the signed pole inequalities. -/

namespace EPI.FastChain.Pole
noncomputable section
set_option autoImplicit false
open Finset Polynomial
universe u
variable {K : Type u} [Field K] {r s : RatFunc K} {g : K[X]}

section
/-! I, §7.1. The finite ramified Laurent charts. -/
variable {m : ℕ} (hm : m ≠ 0)
open EPI.Incidence.Coble.TwistedNode

abbrev seriesIn (K : Type u) [Field K] := algebraMap (PowerSeries K) (LaurentSeries K)

theorem seriesIn_injective (K : Type u) [Field K] : Function.Injective (seriesIn K) :=
  IsFractionRing.injective ..

theorem parameter_nonunit (K : Type u) [Field K] :
    ¬ IsUnit (PowerSeries.X : PowerSeries K) := by
  intro h
  have q := h.map PowerSeries.constantCoeff
  simp at q

def finiteMap (hm : m ≠ 0) (x : K) : K[X] →+* PowerSeries K :=
  (PowerSeries.expand m hm).toRingHom.comp (atPoint x)

theorem finite_param (x : K) :
    finiteMap hm x (X-C x) = PowerSeries.X ^ m :=
  (congrArg (PowerSeries.expand m hm) (atPoint_parameter x)).trans (PowerSeries.expand_X m hm)

theorem finite_inj (x : K) : Function.Injective (finiteMap hm x) := by
  intro p q e
  apply taylor_injective x
  apply Polynomial.coe_injective
  exact EPI.Incidence.Coble.TwistedNode.expand_injective hm e

def finiteSeries (hm : m ≠ 0) (x : K) : RatFunc K →+* LaurentSeries K :=
  IsFractionRing.lift (g := (seriesIn K).comp (finiteMap hm x))
    ((seriesIn_injective K).comp (finite_inj hm x))

theorem finite_polynomial (x : K) (p : K[X]) :
    finiteSeries hm x (rat p) = seriesIn K (finiteMap hm x p) :=
  IsFractionRing.lift_algebraMap (g := (seriesIn K).comp (finiteMap hm x))
    ((seriesIn_injective K).comp (finite_inj hm x)) p
end

section
/-! I, §7.1. Expansion at infinity via the reciprocal polynomial coordinate. -/
variable {m : ℕ} (hm : m ≠ 0)
open EPI.Incidence.Coble.TwistedNode

def reverseMap (K : Type u) [Field K] (hm : m ≠ 0) : K[X] →+* LaurentSeries K :=
  let f := (seriesIn K).comp (finiteMap hm (0:K))
  eval₂RingHom (f.comp C) (f X)⁻¹

theorem reverse_reciprocal (K : Type u) [Field K] :
    LineCover.Reciprocal ((seriesIn K).comp (finiteMap hm (0:K))) (reverseMap K hm) := by
  let f := (seriesIn K).comp (finiteMap hm (0:K))
  have h : Function.Injective f := (seriesIn_injective K).comp (finite_inj hm (0:K))
  refine ⟨h,eval₂RingHom_comp_C _ _,?_⟩
  · change f X * eval₂RingHom (f.comp C) (f X)⁻¹ X = 1
    rw [coe_eval₂RingHom,eval₂_X]
    exact mul_inv_cancel₀ (fun e => X_ne_zero (h (e.trans (map_zero f).symm)))

def infinitySeries (K : Type u) [Field K] (hm : m ≠ 0) : RatFunc K →+* LaurentSeries K :=
  IsFractionRing.lift (g := reverseMap K hm) (reverse_reciprocal hm K).other

theorem infinity_chart (K : Type u) [Field K] :
    LineCover.Reciprocal ((infinitySeries K hm).comp (algebraMap K[X] (RatFunc K)))
      ((seriesIn K).comp (finiteMap hm (0:K))) := by
  have e : (infinitySeries K hm).comp (algebraMap K[X] (RatFunc K)) = reverseMap K hm :=
    RingHom.ext (fun p => IsFractionRing.lift_algebraMap (K := RatFunc K) (g := reverseMap K hm)
      (reverse_reciprocal hm K).other p)
  rw [e]
  exact (reverse_reciprocal hm K).symm
end

section
/-! I, §7.1. The two branch inequalities on Laurent expansions. -/
variable {m : ℕ} (hm : m ≠ 0) {l d : ℤ}

def Upstairs (l : ℤ) (v : LaurentSeries K) : Prop :=
  seriesIn K PowerSeries.X ^ l * v ∈ (seriesIn K).range

theorem finite_upstairs {x : K} (lo : m*d ≤ l) (hi : l < m*(d+1))
    (v : Upstairs l (finiteSeries hm x r)) :
    regular (X-C x) (rat (X-C x) ^ d * r) :=
  finite_character (seriesIn_injective K) (finite_polynomial hm x) PowerSeries.X_ne_zero
    (parameter_nonunit K) (finite_param hm x) lo hi v

theorem origin_param (K : Type u) [Field K] :
    finiteMap hm (0:K) X = PowerSeries.X ^ m := by
  simpa using finite_param hm (0:K)

theorem infinity_upstairs (lo : m*d ≤ l) (hi : l < m*(d+1))
    (v : Upstairs l (infinitySeries K hm r)) (hr : r ≠ 0) :
    r.intDegree ≤ d :=
  infinity_character (seriesIn_injective K) (infinity_chart hm K) PowerSeries.X_ne_zero
    (parameter_nonunit K) (origin_param hm K) lo hi v hr
end

end
end EPI.FastChain.Pole
