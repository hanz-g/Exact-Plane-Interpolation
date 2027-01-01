import EPI.SeamSmoothFiberScalar

/-! The actual two geometric generic curves are smooth and proper of relative dimension one, with the original unscaled slow equation. -/
namespace EPI.Incidence.Coble.SmoothFiber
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
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.JacobianOpen
open EPI.Incidence.Coble.PlaneOverlap
variable {K : Type u} [Field K] {P : H 3 K} {n : ℕ}
variable {v : Ten → K × K} {F : Bin K} {a : Div}
variable {i : Patch} {z : Fin 2 → K}
def SmoothProper (v : Ten → K × K) (n : ℕ) (F : Bin K) : Prop :=
  SmoothOfRelativeDimension 1
    ((FiberEquation.curve v n F).subschemeι ≫ family (coordsOf v)) ∧
  IsProper ((FiberEquation.curve v n F).subschemeι ≫ family (coordsOf v))

theorem smooth_proper [IsAlgClosed K] (d : Separated (coordsOf v)) (p : SmoothMarked v a F) :
    SmoothProper v a.1.toNat F := ⟨smooth d p,proper_curve ..⟩

attribute [local instance 2100] Field.toCommRing
open EPI.Incidence.Coble.RelativeCurve
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten} {P : Fin 2 → Geometric K}

structure Pair (v : Ten → Geometric K × Geometric K) (q s : Bin (Geometric K))
    {μ : Geometric K} {Y : FastContacts.Family e v q} (V : Cover Y (μ • s))
    (W : Ten → Fin 2 → PowerSeries K) : Prop where
  fast : SmoothProper v 67 q
  slow : SmoothProper v 6 s
  comparison : ∃ t, FiberEquation.Over W (genericMap K) (coordsOf v) t ∧
    (fastIdeal V W).comap t = FiberEquation.curve v 67 q ∧
    (slowIdeal V W).comap t = FiberEquation.curve v 6 s

theorem pair [CharZero K] [IsAlgClosed K] (H : LocalModel e v₀ q s P Y)
    {μ : Geometric K} (r : μ ≠ 0) {A : Cover Y (μ • s)} (c : FiberEquation.Complete A W) :
    Pair (μ:=μ) (Y:=Y) v₀ q s A W := by
  obtain ⟨t,h,f,g⟩ := c.geometric.comparison
  exact ⟨smooth_proper (a:=Cusp.fast) (F:=q) h.apart H.fast_smooth,smooth_proper (a:=Cusp.slow) (F:=s) h.apart H.smooth,t,h,f,
    g.trans (scale_curve v₀ r 6 s)⟩

end
end EPI.Incidence.Coble.SmoothFiber
