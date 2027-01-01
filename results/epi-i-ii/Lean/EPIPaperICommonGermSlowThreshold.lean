import EPIEllipticRectangleComparison
import EPIPaperICommonFiniteFamily
import EPIPaperICommonGermSlowRows

/-! Intrinsic finite cutoff on the actual slow weighted spaces at one point. -/
namespace EPI.Incidence.Coble.TwoWeights.Branch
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
variable {K S : Type u} [Field K] [Field S] [Algebra K S]
variable {v : Ten → K × K} {f s : Bin K} {P : Fin 2 → K} {A B D : Div}
variable {ρ : Coord s →ₐ[K] PowerSeries S}

open EPI.Mixed EPI.Elliptic

open BinaryFrame
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
   (i : Function.Injective v) (t : AtTrace (K:=K) (traceIdeal G C.ideal) K)
   (R : G.rows) (D : Div)

variable {i t R D} (b : FrameAt i t R D)
variable {n o : ℕ} {L : Powers} {z : ℚ}
open Disk
open scoped LaurentSeries
variable {k : Type u} [Field k] [CharZero k] [Algebra (LaurentSeries k) S]
    {τ : Torus k D} {l : ℕ → ℤ}

def FrameAt.Detects (L : Powers) (z : ℚ) (n d : ℕ) : Prop :=
  Function.Injective (readJet (fun _ => (d:ℤ))
    (b.rows z.num.toNat z.den L.b.toNat L.a.toNat n))

theorem FrameAt.threshold [IsIntegral G.ideal.subscheme] (L : Powers) (z : ℚ) (n : ℕ) :
    ∃ d, b.Detects L z n d := by
  have inst : Module.Finite K (level i R D C z.num.toNat z.den L.b.toNat L.a.toNat n) :=
    finite_profile i G C R D _ _ _ _ _
  exact detects_rectangle (b.rows z.num.toNat z.den L.b.toNat L.a.toNat n) (b.inj _ _ _ _ _)

end
end EPI.Incidence.Coble.TwoWeights.Branch
