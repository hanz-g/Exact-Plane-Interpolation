import EPI.SeamFiberEquationGeneric

/-! Both geometric comparisons use one and the same cartesian diagram of marked surfaces. -/
namespace EPI.Incidence.Coble.FiberEquation
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked hiding X
universe u
open EPI.Incidence.Coble.ProjectiveMarks
open AlgebraicGeometry.Scheme.IdealSheafData
open EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.RadialChart
open EPI.Incidence.Coble.Hypersurface EPI.Incidence.Coble.Saturation
open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.BlowBase
open EPI.Incidence.Coble.LocalDisk
open EPIOneMarkedRees EPI.PolynomialJet Image
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.TotalFormula
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}
attribute [local instance 2100] Field.toCommRing
structure GeometricPair (v : Ten → Geometric K × Geometric K) (f g : Bin (Geometric K))
    {T : FastContacts.Family e v f} (V : Cover T g)
    (W : Ten → Fin 2 → PowerSeries K) : Prop where
  comparison : ∃ t, Over W (genericMap K) (coordsOf v) t ∧
    (fastIdeal V W).comap t = curve v 67 f ∧
    (slowIdeal V W).comap t = curve v 6 g
  relative : RelativeCurve.Both (curve v 67 f) (curve v 6 g) (family (coordsOf v))

theorem generic_over [CharZero K] (a : StrictCurve.Global V W) :
    ∃ t, Over W (genericMap K) (coordsOf v₀) t := by
  have h : PlaneBase.change (genericMap K) W = coordsOf v₀ :=
    funext (fun j => (a.changes.marks j).2)
  exact choose_over h (BlowBase.fiber (genericMap K) (ProjectiveMarks.lifted a.changes) h)

theorem geometric_pair [CharZero K] (a : RelativeCurve.Family V W)
    (f : q.totalDegree ≤ 67) (g : s.totalDegree ≤ 6) :
    GeometricPair v₀ q s V W := by
  obtain ⟨t,h⟩ := generic_over a.toGlobal
  have r := generic_fast h a.toGlobal f
  have z := generic_slow h a.toGlobal g
  refine ⟨⟨t,h,r,z⟩,?_⟩
  have w := a.surface.change h.square
  rw [r,z] at w
  exact w

end
end EPI.Incidence.Coble.FiberEquation
