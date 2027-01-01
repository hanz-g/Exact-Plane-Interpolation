import EPIRegularCoefficientOperations
import EPIKernelPrincipalOpen

/-! The plane equations have polynomial coefficients in the jet representative. -/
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


attribute [local instance 2100] Field.toCommRing
open MvPolynomial hiding X C constantCoeff
variable {d n j m : ℕ}

open PlaneBlowup
variable {A : Div}

open EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable {B T : Div} {z z' : TestRow A → K}

open EPI.VaryingRows (Regular)
variable {ι : Type v} {r : (ι → K) → TestRow A → K}

theorem regular_representative (v : Ten → K × K) (l : Ten)
    (h : ∀ i, Regular fun z => r z i) :
    Regular fun z => representative v (r z) l := by
  have t : Regular fun z => Seam.unpack (n := ordersOf A l) (fun j => r z ⟨l,j⟩) := by
    unfold Seam.unpack
    exact Regular.sum Finset.univ (fun j z => monomial (Seam.slot j) (r z ⟨l,j⟩))
      (fun j => (h ⟨l,j⟩).monomial _)
  exact t.linear (EPI.PolynomialJet.shift (v l)).symm.toLinearMap

theorem regular_shift {B : Type*} [CommRing B] [Algebra K B]
    {t : (ι → K) → B} (h : Regular t) (u : Fin m → B) (i : Fin m) :
    Regular fun z => shift 1 (t z) u i := by
  unfold shift
  apply Regular.sum Finset.univ (fun j z => u j * entry 1 (t z) j.val i.val)
  intro j
  exact (Regular.fixed (u j)).mul (((Regular.fixed _).mul
    (h.pow (j.val-i.val))).mul (Regular.fixed _))

theorem regular_rows (v : Ten → K × K) (f : Bin K) (D : Div)
    (h : ∀ i, Regular fun z => r z i) (u : Fin (m+1) → Coord f) :
    Regular fun z => planeRows v f D (r z) m u := by
  apply Regular.pi
  intro l
  apply Regular.pi
  intro j
  have y := (regular_representative v l h).linear (res f).toLinearMap
  exact (regular_shift y u j.castSucc).linear
    (Ideal.Quotient.mkₐ K (jetIdeal f (v l) (depth A D l j))).toLinearMap

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
