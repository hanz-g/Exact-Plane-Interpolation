import EPI.SeamFiberEquationField

/-! A fibre identity proved by cancellation of the same labelled exceptional contribution on the two sides. -/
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
variable {A B : Type u} [CommRing A] [CommRing B]
variable {M : Ten → Fin 2 → A} {U : Ten → Fin 2 → B} {σ : A →+* B}

structure Over (M : Ten → Fin 2 → A) (σ : A →+* B) (U : Ten → Fin 2 → B)
    (t : Surface U ⟶ Surface M) : Prop where
  marks : PlaneBase.change σ M = U
  apart : Separated U
  square : IsPullback t (BlowCenter.family U) (BlowCenter.family M) (PlaneBase.ofRing σ)
  plane : IsPullback (down U) t (planeMap σ) (down M)
  exceptional : (BlowCenter.exceptional M).comap t = BlowCenter.exceptional U

theorem choose_over (h : PlaneBase.change σ M = U) (r : BlowBase.Fiber M σ U) :
    ∃ t, Over M σ U t := by
  obtain ⟨d,t,l,o,p⟩ := r
  exact ⟨t,h,d,l,o,p⟩

theorem residual {t : Surface U ⟶ Surface M} (h : Over M σ U t)
    {m : Ten → ℕ} {D : (ProjectiveMarks.Plane A).IdealSheafData}
    {C : (Surface M).IdealSheafData} {R : (Surface U).IdealSheafData}
    (p : D.comap (down M) = ExceptionalWeight.weight M m * C)
    (q : (D.comap (planeMap σ)).comap (down U) = ExceptionalWeight.weight U m * R) :
    C.comap t = R :=
  ExceptionalWeight.unique h.apart m
    ((ExceptionalWeight.specialize σ t h.plane.w.symm h.marks p).symm.trans q)

theorem over_special [CharZero K] (a : StrictCurve.Global V W) :
    ∃ t, Over W PowerSeries.constantCoeff (specialList e) t :=
  choose_over (funext (fun j => (a.changes.marks j).1)) (BlowBase.reduction a.changes)

theorem over_geometric [CharZero K] (a : StrictCurve.Global V W) :
    ∃ t, Over W (genericMap K) (coordsOf v₀) t :=
  choose_over (funext (fun j => (a.changes.marks j).2)) (BlowBase.extension a.changes)

end
end EPI.Incidence.Coble.FiberEquation
