import EPI.SeamRadialChartModel

/-! Choose radial coordinate first and slope second on both charts of the native affine blowup. -/
namespace EPI.Incidence.Coble.RadialChart
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open TauCeti.AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S]
variable {w v : Fin 2 → R} {W : Ten → Fin 2 → R}
variable {i k : Fin 2} {j l : Ten}
abbrev order (R : Type u) [CommRing R] (i : Fin 2) : Polys R ≃ₐ[R] Polys R :=
  MvPolynomial.renameEquiv R (Equiv.swap i 0)

theorem order_X (R : Type u) [CommRing R] (i k : Fin 2) :
    order R i (X k) = X (Equiv.swap i 0 k) := MvPolynomial.rename_X _ _

theorem order_rev (R : Type u) [CommRing R] (i : Fin 2) :
    order R i (X i.rev) = X 1 := by
  rw [order_X]
  fin_cases i <;> rfl

abbrev AxisRing (R : Type u) [CommRing R] (i : Fin 2) :=
  (origin R).affineBlowup (X i) (Localization.Away (X i : Polys R))

def polynomial (R : Type u) [CommRing R] (i : Fin 2) : AxisRing R i ≃ₐ[R] Polys R :=
  (TauCeti.coordinateBlowupEquiv Set.univ i (Localization.Away (X i : Polys R))).symm.trans
    (order R i)

theorem polynomial_apply (f : Polys R) (i : Fin 2) :
    polynomial R i (algebraMap (Polys R) (AxisRing R i) f) =
      order R i (TauCeti.coordinateBlowupSubst Set.univ i f) :=
  congrArg (order R i) (TauCeti.coordinateBlowupEquiv_symm_algebraMap _ _ _ f)

theorem on_pivot (R : Type u) [CommRing R] (i : Fin 2) :
    polynomial R i (algebraMap (Polys R) (AxisRing R i) (X i)) = X 0 := by
  rw [polynomial_apply,TauCeti.coordinateBlowupSubst_X_pivot,order_X,Equiv.swap_apply_left]

theorem on_other (R : Type u) [CommRing R] (i : Fin 2) :
    polynomial R i (algebraMap (Polys R) (AxisRing R i) (X i.rev)) = X 0 * X 1 := by
  have h : i.rev ≠ i := by fin_cases i <;> decide
  rw [polynomial_apply,TauCeti.coordinateBlowupSubst_X_of_mem _ _ (Set.mem_univ _) h,
    map_mul,order_rev,order_X,Equiv.swap_apply_left,mul_comm]

end
end EPI.Incidence.Coble.RadialChart
