import EPI.SeamIntegralFiberTransform

/-! The two smooth geometric strict transforms and the central sextic transform are integral schemes. -/
namespace EPI.Incidence.Coble.IntegralFiber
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
variable {K : Type u} [Field K] {v : Ten → K × K} {a : Div}
variable {f : Bin K} {n : ℕ}
open EPI.Incidence.Coble.SmoothFiber
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {P : Fin 2 → Geometric K}

theorem integral_center [CharZero K] [IsAlgClosed K] (a : FiberEquation.Complete V W) :
    IsIntegral (FiberEquation.center V).subscheme := by
  obtain ⟨_,r,_⟩ := a.central.comparison
  rw [center_curve]
  obtain ⟨p,u⟩ := affine_sextic e V.sextic
  have z : (Coble.affine V.equation).totalDegree = 6 := by
    have g := congrArg Int.toNat p.degree
    simpa [J] using g
  exact integral (v:=site (Marked.point e)) (n:=6) (f:=Coble.affine V.equation) r.apart u z

attribute [local instance 2100] Field.toCommRing
def IntegralPair (v : Ten → K × K) (q s : Bin K) :=
  IsIntegral (FiberEquation.curve v 67 q).subscheme ∧
  IsIntegral (FiberEquation.curve v 6 s).subscheme

theorem integral_pair [CharZero K] [IsAlgClosed K] (H : LocalModel e v₀ q s P Y)
    {μ : Geometric K} {A : Cover Y (μ • s)} (c : FiberEquation.Complete A W) :
    IntegralPair v₀ q s := by
  obtain ⟨_,r,_⟩ := c.geometric.comparison
  exact ⟨actual (K:=Geometric K) (a:=Cusp.fast) r.apart H.fast_smooth.actual H.fast_prime,
    actual (K:=Geometric K) (a:=Cusp.slow) r.apart H.smooth.actual H.slow_prime⟩

end
end EPI.Incidence.Coble.IntegralFiber
