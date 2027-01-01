import EPIPaperICommonSymmetricTwoArrows

/-! Transverse extensions at a general ordinary pole on the original fast curve -/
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

abbrev MarkedRows.PointedFast.oneTransversal {Q : Fin 2 → K}
    (b : A.PointedFast Q) (R : A.C.rows) : Prop :=
  transverseAt b.cartier (A.markAtThree^3) R.p

theorem MarkedRows.PointedFast.directions_of_transversal {Q : Fin 2 → K}
    (b : A.PointedFast Q) (R : A.C.rows) (t : b.oneTransversal R) : b.directions R := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  exact transverse_directions (M:=conormalBundle A.C.cartier)
    b.germ b.pole b.cartier _ R.i R.p t

variable (A)

theorem MarkedRows.at_general_of_pairs (d : ℕ) (g : Bin K) (T : Finset K) (n : res f g ≠ 0)
    (y : ∀ (Q : Fin 2 → K), (∀ l, Q ≠ markCoordinate (v l)) → Q ≠ O →
      eval Q f = 0 → eval Q s ≠ 0 → eval Q g ≠ 0 → eval Q s ∉ T →
      ∀ b : A.PointedFast Q, ∃ R : A.C.rows, b.pureRanks R D P z d ∧ b.oneTransversal R) :
    A.atGeneralPole O D P z d := by
  refine ⟨g,T,n,?_⟩
  intro Q away o f₀ s₀ g₀ t₀ b
  obtain ⟨R,p,k⟩ := y Q away o f₀ s₀ g₀ t₀ b
  exact ⟨R,p,b.directions_of_transversal R k⟩

end
end EPI.Incidence.Coble.TwoWeights.Applications
