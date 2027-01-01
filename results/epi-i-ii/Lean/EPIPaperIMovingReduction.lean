import EPIPaperIFastOrdinary
import EPIPaperIFastOpenTest

/-! Simultaneous reduction for the two marked curves. The fast input contains no transversality condition on the prescribed residual space. -/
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

def FastPencils (h : LocalModel e v f s P Z) : Prop :=
  ∀ (D : Div) (A : Powers) (z : ℚ), FastData D A z →
    Pencils h.fast_smooth.actual D s P z.den z.num.toNat A.a.toNat A.b.toNat
      (fastNeed D A z).toNat

theorem FastPencils.estimate (u : FastPencils h) : FastEstimate h.fast_smooth.actual s := by
  let := Deform.geometric_charZero K
  intro D A z d
  have a : 0 < A.a.toNat := by have := d.contact.left; omega
  have r := (u D A z d).choice h.fast_prime h.single.cross a (residual D A)
  rw [Int.toNat_of_nonneg d.loss.1] at r
  exact r

theorem reduction_via_pencils [IsAlgClosed K] (L : Type*) [Field L] [CharZero L]
    (sl : Comparisons h) (fa : FastPencils h) : Consequences L :=
  reduction_via_torus L sl fa.estimate

end
end EPI.Incidence.Coble.SmoothingWithArcs
