import EPISlowQuotientRows
import EPIEllipticFrameEmbedding
import EPIPaperICommonGermFixedFrame

/-! The actual slow quotient in this frame satisfies the full reversed staircase. -/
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
   (i : Function.Injective v) (t : AtTrace (K:=K) (traceIdeal G C.ideal) S)
   (R : G.rows) (D : Div)

variable {i t R D} (b : FrameAt i t R D)
variable {n o : ℕ} {L : Powers} {z : ℚ}

theorem FrameAt.flat (k : Contact L z) (r : n+o=L.b.toNat)
    (x : level i R D C z.num.toNat z.den L.b.toNat L.a.toNat n) :
    FlatJet n (EPI.Elliptic.rows L.a z o)
      (fromTop (b.rows z.num.toNat z.den L.b.toNat L.a.toNat n x)) := by
  rw [flat_dvd]
  intro j d
  rw [slow_order k r d]
  exact b.vanish x ⟨n-j,by omega⟩

end
end EPI.Incidence.Coble.TwoWeights.Branch
