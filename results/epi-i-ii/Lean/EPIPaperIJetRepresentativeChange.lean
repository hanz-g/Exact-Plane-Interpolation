import EPIPaperICentralJetSpaces
import EPIPaperIDegreeTranslation

/-! Adding the jet of a global polynomial changes the two local
coordinates by triangular translations with diagonal one. -/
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

open EPI.Incidence.Coble.Germ EPI.Incidence.Coble.Cusp

namespace CentralJets
open MarkedCharts
variable (X : Actual v A f) (D : Div) (l : Ten) (i : Fin 2) (z : TestRow A → K)

theorem change_correction (l : Ten) (i : Fin 2) (z : TestRow A → K)
    (h : CoeffCol A → K) :
    correction (z + jetRows A v h) l i =
      correction z l i + (blow (v l) i (Seam.unpack h) -
        MvPolynomial.X 0 ^ ordersOf A l * chartEq v A (Seam.unpack h) l i) := by
  have eq : blow (v l) i (Seam.unpack h) -
        MvPolynomial.X 0 ^ ordersOf A l * chartEq v A (Seam.unpack h) l i =
      correction (jetRows A v h) l i :=
    correction_calc i _ (atPoint (markCoordinate (v l)) (Seam.unpack h))
  rw [eq]
  simp only [correction,jetCorrection,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem translate_shift {S T : Type u} [CommRing S] [CommRing T]
    (φ : S →+* T) (r : S) (e d k : T) (y : Fin (m+1) → S) :
    shift d (e + (φ r - d*k)) (φ ∘ shift 1 (-r) y) =
      shift 1 (-k) (shift d e (φ ∘ y)) := by
  have h : φ ∘ shift 1 (-r) y = shift 1 (-φ r) (φ ∘ y) := by
    funext j
    rw [Function.comp_apply,map_shift,map_one,map_neg]
  rw [h,shift_comp,shift_comp,one_mul,one_mul,mul_one]
  congr 1
  ring

theorem local_translation
    (X : Actual v A f) (D : Div) (l : Ten) (i : Fin 2)
    (t : R K) (e : t = chartEq v A f l i) (z : TestRow A → K)
    (h : CoeffCol A → K) {y : Fin (m+1) → Coord f}
    (hy : y ∈ localTest X D l i t e (correction z l i) m) :
    shift 1 (-res f (Seam.unpack h)) y ∈
      localTest X D l i t e (correction (z + jetRows A v h) l i) m := by
  let φ := (trace X l i t e).toRingHom
  let d := res t (MvPolynomial.X 0 ^ ordersOf A l)
  let I := Ideal.span ({res t (MvPolynomial.X 0 ^ ordersOf D l)} : Set (Coord t))
  let k := res t (chartEq v A (Seam.unpack h) l i)
  let r := res f (Seam.unpack h)
  have hk : res t (correction (z + jetRows A v h) l i) =
      res t (correction z l i) + (φ r - d*k) := by
    rw [change_correction,map_add,map_sub,map_mul]
    rfl
  change shift d (res t (correction z l i)) (φ ∘ y) ∈ filtered (fun _ => I) m at hy
  change shift d (res t (correction (z + jetRows A v h) l i))
     (φ ∘ shift 1 (-r) y) ∈ filtered (fun _ => I) m
  rw [hk,translate_shift]
  exact shift_mem (fun _ _ _ => le_rfl) _ _ hy

end CentralJets

end
end EPI.Incidence.Coble.TwoWeights
