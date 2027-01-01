import EPIPaperIActualRelativeMarkedWholeLine
import EPIPaperIActualSignedMarkedLineInsertion

/-! Compute each generator of the varying marked Picard class over any ring -/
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
abbrev markIdealClass (j : Ten) : LineBundleClass (Surface W) :=
  LineBundleClass.mk (ExceptionalWeight.one_component u j).isEffectiveCartier.toInvertibleSheaf

theorem plane_power_ring (R : Type u) [CommRing R] (d : ℕ) :
    mk (Oplus R 2 d) = mk (Oplus R 2 1) ^ (d : ℤ) := by
  apply Proj.lineBundleClass_twistingSheaf_eq_zpow (𝒜:=graded R 2)
    (fun i : ULift.{u} (Fin (2+1)) => MvPolynomial.X i.down) (fun i => lin _ _)
  have r := ProjCoordinates.open_union R 2
  simp only [ProjCoordinates.inclusion_range] at r
  exact top_unique (r.ge.trans (iSup_le (fun i => le_iSup
    (fun j : ULift.{u} (Fin (2+1)) => SectionCurve.patch (R:=R) j.down) (ULift.up i))))

theorem relative_weight (m : Ten → ℕ) :
    mk (ExceptionalWeight.cartier u m).toInvertibleSheaf = ∏ i, markIdealClass u i ^ m i := by
  let z : ∀ j ∈ (Finset.univ : Finset Ten),
      ((ExceptionalWeight.point W j) ^ m j).IsEffectiveCartier :=
    fun j _ => TauCeti.isEffectiveCartier_pow
      (ExceptionalWeight.one_component u j).isEffectiveCartier (m j)
  refine (mk_toInvertibleSheaf_prod (Finset.univ : Finset Ten) z).trans ?_
  refine Eq.trans ?_ (Finset.prod_attach _ (fun j => markIdealClass u j ^ m j))
  refine Finset.prod_congr rfl ?_
  intro j _
  exact mk_toInvertibleSheaf_pow (ExceptionalWeight.one_component u (j : Ten)).isEffectiveCartier (m j)

theorem relative_positive (D : Div) :
    mk (actualRelativeMarkedPositiveLine u D) =
      PH ^ (D.1.toNat : ℤ) * ∏ i, markIdealClass u i ^ ((D.2 i).toNat : ℤ) := by
  rw [actualRelativeMarkedPositiveLine,mk_tensorProduct,← LineBundleClass.pullback_mk,
    plane_power_ring,LineBundleClass.pullback_zpow,relative_weight u]
  simp only [ordersOf,zpow_natCast]

end
end EPI.Incidence.Coble.TwoWeights.Applications
