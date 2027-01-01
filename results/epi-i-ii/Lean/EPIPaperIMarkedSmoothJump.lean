import EPIPaperIMarkedSmoothMarkedPair
import EPIPaperIMarkedSmoothIntrinsic

/-! Both jump ideals on the same marked local ring, characterized on all quotient rings by primitive surface sections. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential

open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.SmoothingWithArcs EPI.Incidence.Coble.Bridge
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPI.PolynomialJet
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}

open EPI.Incidence.Coble.Hartogs EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.PlaneBase EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.TangentBase (Family Reduction)
attribute [local instance] Hartogs.over
variable {R : Type u} [CommRing R]

open EPI.Incidence.Coble.FiberEquation (curve)
open EPI.Incidence.Coble.LocalDisk (LocalModel)
open EPI.Incidence.Coble.SectionCurve (Numerical)
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FastCurve
attribute [local instance 2100] Field.toCommRing

structure MarkedBase (v : Ten → K × K) (f s : Bin K) : Prop where
  deforms : Deformations v f s
  fast_jump : Defines (origin v) (sectionTest v fast) (extend (atMarks v) (locus K fast))
  slow_jump : Defines (origin v) (sectionTest v slow) (extend (atMarks v) (locus K slow))

theorem marked_base (b : Deformations v f s) : MarkedBase v f s := by
  obtain ⟨m,_⟩ := b.curves
  obtain ⟨_,_,_,_,h⟩ := b.charts (Fin.castLEEmb (by decide))
  exact ⟨b,intrinsic m h.left h.fast_mem h.pivots.1,
    intrinsic m h.right h.slow_mem h.pivots.2⟩

end
end EPI.Incidence.Coble.MarkedSmooth
