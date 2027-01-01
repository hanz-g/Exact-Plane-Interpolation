import EPIPaperIFastOrdinary
import EPIPaperILocalLattice
import EPIPaperILocalReduction

/-! Two pole tests on a dense family of completed local rings imply the fast estimate on the original marked plane model. -/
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


variable {e : FieldOfDefinition →+* K}
    {v : Ten → Geometric K × Geometric K} {f s : Bin (Geometric K)}
    {P : Fin 2 → Geometric K} {Z : FastContacts.Family e v f}


variable [CharZero K] {h : LocalModel e v f s P Z}

def FastPoleTests (h : LocalModel e v f s P Z) : Prop :=
  ∀ (D : Div) (A : Powers) (z : ℚ), FastData D A z →
    PoleTests h.fast_smooth.actual D s z.den z.num.toNat A.a.toNat A.b.toNat
      (fastNeed D A z).toNat

omit [CharZero K] in
theorem FastPoleTests.binary (u : FastPoleTests h) : FastBinary h :=
  fun D A z d => (u D A z d).binary

theorem reduction_via_poles [IsAlgClosed K] (L : Type*) [Field L] [CharZero L]
    (sl : Comparisons h) (fa : FastPoleTests h) : Consequences L :=
  reduction_via_torus L sl fa.binary.estimate

end
end EPI.Incidence.Coble.SmoothingWithArcs
