import EPIPaperIEulerSquare
import EPIPaperIEulerGeometricFibre

/-! Propagate central cohomology along the proper marked smoothing, retaining the input Cartesian square. -/
namespace EPI.Incidence.Coble.CurveEuler
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}}
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.Thickness (baseMap SmoothingData)
open EPI.Incidence.Coble.Normal
variable {D B E C T : X.IdealSheafData}
variable {p : X ⟶ SpecOf (PowerSeries K)}

theorem smooth_value [X.Over (Spec (.of K))] [Y.Over (Spec (.of (Geometric K)))]
    (e : p ≫ fieldMap K = X ↘ Spec (.of K)) (data : SmoothingData p D B E C T n)
    {g : Y ⟶ D.subscheme}
    (h : IsPullback g (Y ↘ Spec (.of (Geometric K))) (baseMap D p) (ofRing (genericMap K)))
    {a : ℤ} (w : Value K (O (D ⊔ T).subscheme) 2 a) :
    Value (Geometric K) (O Y) 2 a := by
  let : D.subscheme.Over (Spec (.of (PowerSeries K))) := ⟨baseMap D p⟩
  have : IsProper (D.subscheme ↘ Spec (.of (PowerSeries K))) := data.family.proper
  have : Flat (D.subscheme ↘ Spec (.of (PowerSeries K))) := data.family.flat
  exact trait_value (X:=D.subscheme) (central_square e data.central D) h w

end
end EPI.Incidence.Coble.CurveEuler
