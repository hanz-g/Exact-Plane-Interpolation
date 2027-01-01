import EPIPaperIMarkedCurveRestriction
import EPIPaperITruncatedExceptionalDivision

/-! A row of the weighted symbol after affine change is divisible
by the exceptional equation. The lift of the section itself need
only satisfy the equations modulo the next power of the parameter. -/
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

namespace WeightChart
variable {S T : Type u} [CommRing S] [CommRing T]
variable {X : WeightChart S} {Y : WeightChart T} {ψ : S →+* T}

theorem dvd_shift (E : X.Over Y ψ q) (hq : 0 < q)
    {F : X.total} {g d : Y.total}
    (reg : ∀ r, Y.ρ Y.x ∣ Y.ρ d*r → Y.ρ Y.x ∣ r)
    (f : E.φ F - d*g ∈ initialWeightIdeal Y.x Y.t q (w+1))
    (h : F ∈ initialWeightIdeal X.x X.t q w) (j : Fin (w/q+1)) :
    Y.red d ∣ shift (Y.red E.u) (Y.red E.z) (ψ ∘ X.read hq h) j := by
  have r := initialWeightIdeal_le_of_coordinate_change q w E.eq (map_weight E.φ E.base h)
  have t : d*g ∈ initialWeightIdeal Y.x Y.t q w := by
    simpa only [sub_sub_cancel] using
      (initialWeightIdeal Y.x Y.t q w).sub_mem r (monotone_weight _ _ _ (Nat.le_succ w) f)
  have hg := Y.param.cancel_aux Y.nonzero reg hq t
  exact ⟨_,(transition_mod E hq f h hg j).symm⟩

end WeightChart

def shiftMap {S T : Type u} [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
    (ψ : S →ₐ[K] T) (z u : T) (m : ℕ) : (Fin (m+1) → S) →ₗ[K] (Fin (m+1) → T) where
  toFun v := shift z u (ψ ∘ v)
  map_add' := by
    intro a b
    funext j
    simp only [shift, Function.comp_apply,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    funext j
    simp only [shift,Function.comp_apply,Pi.smul_apply,map_smul,smul_mul_assoc,
      ← Finset.smul_sum,RingHom.id_apply]

namespace MarkedCharts
variable (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2)

abbrev localRing (b : Ten → PowerSeries K × PowerSeries K) (A : Div) (x : coeffRing K)
    (l : Ten) (i : Fin 2) := Coord (fibre K (localEq b A x l i))

def axis (b : Ten → PowerSeries K × PowerSeries K) (A : Div) (x : coeffRing K)
    (l : Ten) (i : Fin 2) (n : ℕ) : localRing b A x l i :=
  res (fibre K (localEq b A x l i)) (MvPolynomial.X 0 ^ n)

def transfer (M : MarkedCharts v b A x q) (l : Ten) (i : Fin 2) (m : ℕ) :=
  shiftMap (M.traceAt l i) (axis b A x l i (ordersOf A l))
    (res (fibre K (localEq b A x l i)) (fibre K (M.error l i))) m

theorem reduce_axis (K : Type u) [Field K] (n : ℕ) :
    fibre K (MvPolynomial.X 0 ^ n) = MvPolynomial.X 0 ^ n := by
  rw [map_pow]
  exact congrArg (fun t : R K => t^n) (MvPolynomial.map_X _ _)

theorem divisible [Infinite K] (hq : 0 < q) (e : truncated D b w g)
    (h : g ∈ initialWeightIdeal x (tau K) q w) (j : Fin (w/q+1)) :
    axis b A x l i (ordersOf D l) ∣ M.transfer l i (w/q) ((planeChart M.curve.nz).read hq h) j := by
  have reg : ∀ r, fibre K (localEq b A x l i) ∣
      fibre K (MvPolynomial.X 0 ^ ordersOf D l) * r → fibre K (localEq b A x l i) ∣ r := by
    intro r
    rw [localEq,reduced_strict M.central,reduce_axis]
    exact strict_axis_regular (M.curve.order l) i _ r
  have t := WeightChart.dvd_shift (M.overAt l i) hq reg
    (weight_of_power _ _ (e.strict_chart l i)) h j
  have eq (n : ℕ) :
      (planeChart (M.nonzero l i)).red (MvPolynomial.X 0 ^ n) = axis b A x l i n := by
    rw [red_plane,reduce_axis]
    rfl
  change (planeChart (M.nonzero l i)).red (MvPolynomial.X 0 ^ ordersOf D l) ∣
    shift ((planeChart (M.nonzero l i)).red (MvPolynomial.X 0 ^ ordersOf A l)) _ _ _ at t
  rw [eq,eq] at t
  exact t

end MarkedCharts

end
end EPI.Incidence.Coble.TwoWeights
