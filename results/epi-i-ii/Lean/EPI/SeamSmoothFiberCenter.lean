import EPI.SeamSmoothFiberSextic

/-! The common sextic divisor on the actual special surface is a smooth proper curve. -/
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
variable {e : FieldOfDefinition →+* K} {v₀ : Ten → Geometric K × Geometric K}
variable {q s : Bin (Geometric K)} {Y : FastContacts.Family e v₀ q} {V : Cover Y s}
variable {W : Ten → Fin 2 → PowerSeries K} {j : Ten}
theorem congr_ideal {Q : H 3 K} (h : P.IsHomogeneous n) (t : Q.IsHomogeneous n)
    (r : P = Q) : Hypersurface.ideal h = Hypersurface.ideal t := by
  subst Q
  rfl

theorem center_curve (V : Cover Y s) :
    FiberEquation.center V = FiberEquation.curve (site (Marked.point e)) 6 (affine V.equation) :=
  congrArg (StrictCurve.transform (specialList e))
    (congr_ideal V.sextic.degree (ValuedArc.form_degree 6 _) (recover_form V.sextic.degree).symm)

def centerMap (V : Cover Y s) :=
  (FiberEquation.center V).subschemeι ≫ family (specialList e)

theorem center_smooth [CharZero K] [IsAlgClosed K] (a : FiberEquation.Complete V W) :
    SmoothOfRelativeDimension 1 (centerMap V) := by
  obtain ⟨t,r,_⟩ := a.central.comparison
  rw [centerMap,center_curve]
  exact SmoothFiber.smooth (v:=site (Marked.point e)) (a:=J) (F:=affine V.equation) r.apart (sample_smooth V.sextic)

theorem center_proper (V : Cover Y s) : IsProper (centerMap V) :=
  StrictCurve.proper (specialList e) (FiberEquation.sextic V)

end
end EPI.Incidence.Coble.SmoothFiber
