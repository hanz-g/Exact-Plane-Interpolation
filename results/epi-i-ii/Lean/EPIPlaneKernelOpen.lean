import EPIRegularMarkedJets
import EPIMatchingOpen

/-! For any fixed numerical data the best joint test holds on a principal open in the two rows. -/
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


def frameSpace (f s : Bin K) (D : Div) (q p a c : ℕ) :=
  boundedFamily f D.1.toNat f.totalDegree a ⊓
  (filtered (profileIdeals (res f s) q p a c) a).restrictScalars K

instance finite_frame (f s : Bin K) (D : Div) (q p a c : ℕ) :
    FiniteDimensional K (frameSpace f s D q p a c) := by
  have h : frameSpace f s D q p a c ≤ boundedFamily f D.1.toNat f.totalDegree a := inf_le_left
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

abbrev Variables₂ := TestRow fast ⊕ TestRow slow

def rowsCost (v : Ten → K × K) (f s : Bin K) (D : Div) (q p a c : ℕ)
    (z : Variables₂ → K) : ℕ :=
  planeCount D v f s (z ∘ Sum.inl) (z ∘ Sum.inr) q p a c

theorem best_open (v : Ten → K × K) (f s : Bin K) (D : Div) (q p a c : ℕ) :
    ∃ P : MvPolynomial Variables₂ K, P ≠ 0 ∧
      ∀ z, eval z P ≠ 0 → ∀ w, rowsCost v f s D q p a c z ≤ rowsCost v f s D q p a c w := by
  let A (z : Variables₂ → K) := planeRows (A:=fast) v f D (z ∘ Sum.inl) a
  let B (z : Variables₂ → K) := planeRows (A:=slow) v s D (z ∘ Sum.inr) c
  have r (u : Fin (a+1) → Coord f) : Regular fun z => A z u :=
    regular_rows (A:=fast) (r:=fun z : Variables₂ → K => z ∘ Sum.inl) v f D
      (fun i => Regular.variableAt (Sum.inl i)) u
  have t (u : Fin (c+1) → Coord s) : Regular fun z => B z u :=
    regular_rows (A:=slow) (r:=fun z : Variables₂ → K => z ∘ Sum.inr) v s D
      (fun i => Regular.variableAt (Sum.inr i)) u
  exact Matching.least (weightedTrace v (remainder D a c) f s a c)
    (tailMap f a) (tailMap s c) (frameSpace f s D q p a c) (frameSpace s f D p q c a)
    A B r t

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
