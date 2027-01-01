import EPI.SeamFiberEquationCompare

/-! Exact orders on a field fibre force comparison with its intrinsic strict transform. -/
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
variable {A : Type u} [CommRing A] {M : Ten → Fin 2 → A} {v : Ten → K × K}
variable {σ : A →+* K} {t : Surface (coordsOf v) ⟶ Surface M}
theorem geometric_member [Infinite K] (h : Over M σ (coordsOf v) t)
    {m : Ten → ℕ} {D : (ProjectiveMarks.Plane A).IdealSheafData}
    {C : (Surface M).IdealSheafData} {f : Bin K} {n : ℕ}
    (p : D.comap (down M) = ExceptionalWeight.weight M m * C)
    (q : D.comap (planeMap σ) = member n f)
    (l : f.totalDegree ≤ n) (o : ∀ j, ExactOrder (v j) f (m j)) :
    C.comap t = curve v n f := by
  apply residual h p
  rw [q]
  exact field_curve h.apart l o

end
end EPI.Incidence.Coble.FiberEquation
