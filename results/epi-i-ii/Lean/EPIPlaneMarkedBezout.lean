import EPIPlaneMarkedSeries

/-! Bézout with all ten prescribed orders subtracted. Use eventual Hilbert differences on the one fixed curve. -/
namespace EPI.Incidence.Coble.SmoothingWithArcs
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
universe u
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.SmoothFiber EPI.Incidence.Coble.NormalBase
open EPI.Incidence.Coble.ParameterOpen EPI.Incidence.Coble.CommonOpen
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Crossing EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.Cusp
open EPIShared.ActualAtSitesMatrix BiranII Module
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K]

open TwoWeights ShortContact

open CentralJets EPI.Directional

open EPI.ActualNormalConnecting Transverse

open AlgebraicGeometry.Scheme.Modules
open EPI.PolynomialJet
open BiranII.NativeStandardProjectivePlaneIntegral

open TangentBase (ConormalPair conormal_pair)

open Germ
open EPI.Mixed Filter Topology


open EPI.Elliptic
open scoped TensorProduct
variable {v : Ten → K × K} {f s : Bin K}
variable {Y : Actual v slow s} {D : Div} {P : Powers} {z : ℚ}

open EPIPaperI.ActualInitialWeightIdeals PowerSeries
variable {n o i j : ℕ} {S : Type u} [Field S]

variable [Algebra K S]

open LinearMap
open MvPolynomial (totalDegree_mul totalDegree_mul_of_isDomain restrictTotalDegree mem_restrictTotalDegree)
open scoped TensorProduct
variable {d m r : ℕ}

variable {ρ : Coord s →ₐ[K] PowerSeries S}

variable {B C H : Div} {u : Fin 2 → K}

theorem marked_bezout (g : Actual v H s) (h : Function.Injective v)
    (i : Function.Injective (ρ.toLinearMap.liftBaseChange S))
    (q : AtPoint ρ u) (a : ∀ j, u ≠ markCoordinate (v j))
    (t : SimpleZero (ρ (res s f))) (d : 0 ≤ B.1)
    {y : PowerSeries S} (w : y ∈ markedSpan v ρ B) (b : y ≠ 0) (l : PowerSeries.X ^ r ∣ y) :
    (r:ℤ) ≤ pair B H := by
  let m (i : Ten) := H.2 i + |B.2 i|
  have x (i : Ten) : H.2 i ≤ m i := le_add_of_nonneg_right (abs_nonneg _)
  have z (i : Ten) : H.2 i ≤ (m+B.2) i := by
    rw [Pi.add_apply]
    unfold m
    have := neg_le_abs (B.2 i)
    omega
  obtain ⟨c,hc,c1⟩ := g.curve_high h x
  obtain ⟨k,hk,c2⟩ := g.curve_high h z
  obtain ⟨j,hj,mul⟩ := MarkedOrder.multiply h s B d m
  obtain ⟨N,U,o,p⟩ := high_at_point q a f (m+B.2) r
  let C : Div := (c+k+j+N,m)
  have e := c1 C rfl (by unfold C;dsimp;omega)
  have e' := c2 (C+B) rfl (by rw [Prod.fst_add]; unfold C;dsimp;omega)
  rw [pair_add] at e'
  have vv := p (C+B) rfl (by rw [Prod.fst_add]; unfold C;dsimp;omega)
  have mm := mul C rfl (by unfold C;dsimp;omega)
  have budget := vanishing_budget (branchImage ρ (W v s C)) _ t o vv b
    (fun _ d => image_mul w d mm) l
  rw [image_rank i,image_rank i] at budget
  omega

end
end EPI.Incidence.Coble.SmoothingWithArcs
