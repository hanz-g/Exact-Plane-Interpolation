import EPIPaperIFilteredTopImages

/-! The one detecting chart controls the dimension of the top image
even when there are base points on that chart. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPI.Incidence.Coble.Normal FastCurve PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u v w
variable {K : Type u} [Field K]
open Marked hiding X
open BiranII EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {v : Ten → K × K} {b : Ten → PowerSeries K × PowerSeries K}
variable {x y g : coeffRing K} {q p a c w : ℕ}
variable {f s r : R K}
open EPIPaperI.ActualInitialWeightIdeals

variable {C : FlagAtlas.{u,v,w} K} {L : C.Total q}

namespace FlagAtlas.Total.Pullback
variable (P : L.Pullback x y (tau K))

theorem residual_inj (hq : 0 < q) (H : P.scalars) (j : P.detects)
    (cop : IsRelPrime (fibre K x) (fibre K y)) (a c : ℕ) :
    Function.Injective (P.residual hq H a c) := by
  obtain ⟨i,reg,inj⟩ := j
  apply (injective_iff_map_eq_zero _).mpr
  intro z l
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨F,rfl⟩ := (parameter K).onto r
  change P.residual hq H a c (res (fibre K x) (fibre K F)) = 0 at l
  have e := congrFun l i
  simp only [residual,LinearMap.coe_mk,AddHom.coe_mk,P.curve_read,Pi.zero_apply] at e
  have t : (L.X i).red (P.φ i (y^c*F)) = 0 := by
    rw [map_mul,map_pow,map_mul,map_pow]
    exact (reg.pow a) (e.trans (mul_zero _).symm)
  have k := (parameter K).coeff_mem.mp (inj _ t)
  rw [map_mul,map_pow] at k
  exact res_zero.mpr (cop.pow_right.dvd_of_dvd_mul_left k)

def intoTop (hq : 0 < q) (H : P.scalars) (a c : ℕ) : P.top hq H a c →ₗ[K]
    (C.space a).map (P.lastValue a) :=
  ((P.residual hq H a c).comp (P.top hq H a c).subtype).codRestrict _ (fun z => z.property)

theorem top_size (hq : 0 < q) (H : P.scalars) (j : P.detects)
    (cop : IsRelPrime (fibre K x) (fibre K y)) (a c : ℕ) [FiniteDimensional K (C.space a)] :
    FiniteDimensional K (P.top hq H a c) ∧
    finrank K (P.top hq H a c) ≤ finrank K (C.space a) := by
  have i : Function.Injective (P.intoTop hq H a c) :=
    fun _ _ e => Subtype.ext (P.residual_inj hq H j cop a c (congrArg Subtype.val e))
  exact ⟨FiniteDimensional.of_injective _ i,
    (LinearMap.finrank_le_finrank_of_injective i).trans (Submodule.finrank_map_le _ _)⟩

end FlagAtlas.Total.Pullback

end
end EPI.Incidence.Coble.TwoWeights
