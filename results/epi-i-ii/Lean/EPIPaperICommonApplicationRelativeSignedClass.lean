import EPIPaperICommonApplicationRelativeEffectiveClass
import EPIEllipticMarkedCubicIntegralOldBasis

/-! All integral marked classes over the coefficient ring and their differences -/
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
def markClass (D : Div) : LineBundleClass (Surface W) :=
  PH ^ D.1 * ∏ j, IP j ^ D.2 j

theorem mark_sub (D B : Div) : markClass u (D-B) = markClass u D / markClass u B := by
  unfold markClass
  rw [← div_mul_div_comm,← Finset.prod_div_distrib,Prod.fst_sub,zpow_sub]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ => zpow_sub _ _ _))

theorem mark_positive {D : Div} (p : Nonnegative D) :
    mk (actualRelativeMarkedPositiveLine u D) = markClass u D := by
  rw [relative_positive,markClass,Int.toNat_of_nonneg p.1]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun i _ =>
    congrArg ((IP i) ^ ·) (Int.toNat_of_nonneg (p.2 i))))

theorem mark_whole (D : Div) : mk (actualRelativeMarkedWholeLine u D) = markClass u D := by
  rw [actualRelativeMarkedWholeLine,mk_tensorProduct,← inv_mk,← div_eq_mul_inv,
    mark_positive u (Lattice.positive D),mark_positive u (Lattice.negative D),
    ← mark_sub,Lattice.parts]

theorem mark_atom (i : Ten) : markClass u (oldIdealAt i) = IP i := by
  rw [markClass,oldIdealAt]
  simp [apply_ite]

theorem mark_plane : markClass u oldPlane = PH := by
  simp [markClass,oldPlane]

end
end EPI.Incidence.Coble.TwoWeights.Applications
