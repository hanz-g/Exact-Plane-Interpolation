import EPIAllMotions
import EPIModelOfDualFibre
import EPIFixedModelDirection

/-! Realize a direction by the actual moving marked surface. -/
namespace EPI.Incidence.Coble.TangentBase
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

variable {R : Type u} [CommRing R]
variable (F : Family v R) (A : Reduction F.b F.σ v) (w : Motion K)

abbrev first (v : Ten → K × K) (w : Motion K) := coordinates (movingSites v w)

structure Slice where
  model : OnModel A.i (Surface (first v w)) (parameterOn K (BlowCenter.family (first v w)))
  plane : down (first v w) ≫ planeMap (F.eval w) = model.f ≫ down (coordinates F.b)
  centralPlane : down (coordinates v) ≫ planeMap (residue K) = model.j ≫ down (first v w)
  base : model.f ≫ BlowCenter.family (coordinates F.b) =
    BlowCenter.family (first v w) ≫ ofRing (F.eval w)
  fibre : model.j ≫ BlowCenter.family (first v w) =
    BlowCenter.family (coordinates v) ≫ ofRing (residue K)

theorem slice : Nonempty (Slice F A w) := by
  obtain ⟨d,f,m,q,_⟩ := BlowBase.fiber (F.eval w) F.sep (F.atVector w)
  obtain ⟨j,c,z,h⟩ := triangle (F.eval w) (residue K) (F.onCentre w) A.square A.plane q
  have hb : Flat (BlowCenter.family (first v w)) := RadialChart.flat_surface d
  obtain ⟨a,t,r⟩ := dual_model (K:=K) (i:=j) (p:=BlowCenter.family (coordinates v))
    (f:=BlowCenter.family (first v w)) h
  exact ⟨⟨⟨f,j,c,a,t,r⟩,q.w,z,m.w,h.w⟩⟩

end
end EPI.Incidence.Coble.TangentBase
