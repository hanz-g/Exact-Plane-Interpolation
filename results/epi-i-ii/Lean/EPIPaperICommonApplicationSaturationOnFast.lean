import EPIPaperICommonSymmetricSaturatedSection
import EPIPaperICommonApplicationIndependentRankCone

/-! The actual twisted fast rows are saturated at every point -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable {A : MarkedRows v f s}

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}

variable {Q : Fin 2 → K} (b : A.PointedFast Q)

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
variable {O₀ : A.C.ideal.subscheme.Opens}
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals
open EPI.NativeMatchedPoleFirstOrder
variable (R : A.C.rows)
open EPI.Incidence.Coble.SectionCurve
open IsLocalRing

theorem MarkedRows.saturated_fast (A : MarkedRows v f s) : A.saturation := by
  intro Q b R
  let U : InvertibleSheaf A.C.ideal.subscheme := ⟨𝟙_ _,inferInstance⟩
  exact Presented.saturated_twist (B:=U) (N:=conormalBundle A.C.cartier) R
    b.cartier.toInvertibleSheaf

theorem MarkedRows.PointedFast.moving_directions
    (w : MovingRow K (conormalBundle A.C.cartier) (A.markAtThree^3) b.pole.x R) :
    b.directions R :=
  b.directions_of_moving R w (A.saturated_fast b R)

theorem MarkedRows.from_pure (A : MarkedRows v f s) (N : A.G.rows)
    [CharZero K] [IsAlgClosed K]
    (c : Crossing.One v 67 f 6 s O) (k : SamePair v f s)
    (h : A.independentTests O N) : A.simultaneous O N :=
  A.independent_cone N c k A.saturated_fast h

end
end EPI.Incidence.Coble.TwoWeights.Applications
