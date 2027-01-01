import EPIPaperICommonApplicationTwoGeneratorCriterion

/-! Classes and two endpoint values of the degree-zero plane to cubic ratio -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open ProjectiveMarks BlowCenter ActualSecondGeometry
open SectionCurve (Oplus)
open ProjCoordinates (graded lin)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable {R : Type u} [CommRing R] {W : Ten → Fin 2 → R} (u : Separated W)
local notation "PH" => LineBundleClass.pullback (down W) (LineBundleClass.mk (Oplus R 2 1))
local notation "IP" => markIdealClass u
open EPI.Elliptic.MarkedCubic
open FastCurve

theorem mark_add (D B : Div) : markClass u (D+B) = markClass u D * markClass u B := by
  have h := mark_sub u (D+B) B
  rw [add_sub_cancel_right] at h
  exact (div_eq_iff_eq_mul).mp h.symm

theorem ratio_class (j : Fin 9) :
    markClass u (planeRatio j) = PH * IP (indexOf j) ^ 3 := by
  rw [planeRatio,show (3:ℤ) • oldIdealAt (indexOf j) =
    oldIdealAt (indexOf j) + oldIdealAt (indexOf j) + oldIdealAt (indexOf j) by abel,
    mark_add,mark_add,mark_add,mark_plane,mark_atom,pow_succ,sq]

theorem ratio_degree (j : Fin 9) : Kdot (planeRatio j) = 0 := by
  rw [planeRatio,Kdot,pair_add,pair_scale]
  change Kdot oldPlane + 3 * Kdot (oldIdealAt (indexOf j)) = 0
  rw [mark_degree]
  decide +kernel

open EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.FirstNormalNativeConductor
variable {K : Type u} [Field K] (e : FieldOfDefinition →+* K)

theorem ratio_character (j : Fin 9) :
    planeCharacter e (planeRatio j) =
      actualOriginalNativePlaneEndpointValue K e /
        fun b => (actualOriginalNativeFinitePairEndpointValue K e b j) ^ 3 := by
  have hi : Function.Injective indexOf := by
    intro k l t
    have h := congrArg ordered t
    rw [ordered_index,ordered_index] at h
    exact Option.some.inj h
  funext b
  simp only [planeCharacter,planeRatio,oldPlane,oldIdealAt,oldFrame,Pi.div_apply,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,zero_add,zpow_one]
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
  · intro i _ v
    simp [show indexOf i ≠ indexOf j from fun z => v (hi z)]

end
end EPI.Incidence.Coble.TwoWeights.Applications
