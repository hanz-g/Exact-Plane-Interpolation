import EPIPaperICommonApplicationSmallMatrixOnSelected
import EPIPaperIMovingKernelReadout

/-! On the actual fast curve, use the ordinary jets of the selected residual space and only the kernel of the joined map -/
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
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))


def MarkedRows.smallPole (z : ℚ) : Prop :=
  ∃ (i : U →ₗ[K] PowerSeries K) (Z : PolySpace K), FiniteDimensional K Z ∧
    finrank K Z + finrank K U ≤ P.a.toNat ∧
    EPI.MovingZero.Binary.divide Z (Polynomial.C PowerSeries.X) = ⊥ ∧
    Function.Injective (initialJets i (finrank K U)) ∧
    ∀ᶠ y in cofinite, ∃ (r : PowerSeries K) (S : PolySpace K),
      PowerSeries.constantCoeff r = y ∧ FiniteDimensional K S ∧
      EPI.MovingZero.Binary.divide S (Polynomial.X - Polynomial.C r) ≤ Z ∧
      ∀ᶠ t in cofinite, liftsKernel P.a.toNat i (fun x => A.fastMatrix x D P z U) r S t

theorem MarkedRows.small_pole_class [CharZero K] [FiniteDimensional K U] (h : A.smallPole U z) :
    ∃ x : A.C.group, Function.Injective (A.fastMatrix x D P z U) := by
  obtain ⟨i,Z,b,l,g,j,t⟩ := h
  exact kernel_readout (fun x => A.fastMatrix x D P z U) l g j t

end
end EPI.Incidence.Coble.TwoWeights.Applications
