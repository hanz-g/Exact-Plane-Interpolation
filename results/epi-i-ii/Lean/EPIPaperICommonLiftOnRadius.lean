import EPIPaperICommonLiftJetRows

/-! The correction is exactly the off-diagonal coefficient before restriction. No division by a nilpotent is used. -/
namespace EPI.Incidence.Coble.TwoWeights.Lift
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice EPI.Incidence.Coble.Smoothing
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open Bridge Seam Cusp CentralJets
open EPI.PolynomialJet MvPolynomial
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
  {f : Bin K} (w : Motion K) (F : Bin (D K))

open PlaneBlowup


theorem centre_error (r : MvPolynomial.map (residue K) F = f) (h : f ∈ sections v a)
    (l : Ten) (i : Fin 2) :
    moving (movingSites v w l) i F =
      MvPolynomial.X 0 ^ ordersOf a l * PlaneBlowup.strict (movingSites v w l) i (ordersOf a l) F +
      MvPolynomial.C DualNumber.eps *
        MvPolynomial.map (liftK K) (correction (motionRow v a w F) l i) := by
  let m := ordersOf a l
  let p := movingSites v w l
  have u : pack m (atPoint (markCoordinate p) F) =
      fun j => DualNumber.eps * liftK K (motionRow v a w F ⟨l,j⟩) :=
    funext fun j => jets_exact w F r h ⟨l,j⟩
  have g := correction_calc i m (atPoint (markCoordinate p) F)
  rw [u,correction_scale] at g
  rw [CentralJets.correction,correction_map]
  exact sub_eq_iff_eq_add'.mp g

theorem centre_fiber (r : MvPolynomial.map (residue K) F = f)
    (a : Div) (l : Ten) (i : Fin 2) :
    MvPolynomial.map (residue K) (PlaneBlowup.strict (movingSites v w l) i (ordersOf a l) F) =
      chartEq v a f l i := by
  rw [strict_map,r]
  rfl

theorem lift_reduce (f : Bin K) :
    MvPolynomial.map (residue K) (MvPolynomial.map (liftK K) f) = f := by
  ext j
  rw [coeff_map,coeff_map]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.Lift
