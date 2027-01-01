import EPIPaperIMarkedSmoothFramedDimensions
import EPIPaperIMarkedSmoothExactRows

/-! Full marked spaces, two actual one-column presentations and their normal directions with endpoint comparisons. -/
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

structure MarkedTests (v : Ten → K × K) (f s : Bin K) : Prop where
  data : MarkedBase v f s
  ambient : SmoothGerm (atMarks v) ⊥ 20
  fast_locus : Determinantal v fast
  slow_locus : Determinantal v slow
  fast_column : Block v fast 10
  slow_column : Block v slow 1
  frames : ∀ τ : Fin 4 ↪ Ten, ∃ k, Framed v τ k

theorem marked_tests [PerfectField K] (b : MarkedBase v f s) : MarkedTests v f s := by
  obtain ⟨m,_⟩ := b.deforms.curves
  obtain ⟨_,_,_,_,h⟩ := b.deforms.charts (Fin.castLEEmb (by decide))
  have l := determinantal m h.left b.fast_jump
  have r := determinantal m h.right b.slow_jump
  obtain ⟨p,q⟩ := equations h
  refine ⟨b,ambient_space v,l,r,block l p ?_,block r q ?_,?_⟩
  · intro x
    obtain ⟨w,u,_⟩ := full h x 0 0 0
    exact ⟨w,u⟩
  · intro y
    obtain ⟨w,_,u,_⟩ := full h 0 y 0 0
    exact ⟨w,u⟩
  intro τ
  obtain ⟨_,k,_,rfl,u⟩ := b.deforms.charts τ
  exact ⟨k,framed u⟩

end
end EPI.Incidence.Coble.MarkedSmooth
