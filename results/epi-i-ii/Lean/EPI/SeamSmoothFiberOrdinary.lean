import EPI.SeamSmoothFiberImages

/-! All three standard opens certify smoothness of the strict curve off the ten exceptional divisors. -/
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
theorem in_center (d : Separated (coordsOf v)) (h : MarkedPoint v (vector z i)) :
    inclusion K (axis i) (atCoord z) ∈ (centre (coordsOf v)).support := by
  obtain ⟨k,t⟩ := mark_map h
  change _ ∈ ((centre (coordsOf v)).support : Set (ProjectiveMarks.Plane K))
  rw [ProjectiveMarks.support d,Set.mem_iUnion]
  exact ⟨k,fieldPoint K,congrArg (fun f : SpecOf K ⟶ ProjectiveMarks.Plane K => f (fieldPoint K)) t⟩

theorem ordinary [IsAlgClosed K] (d : Separated (coordsOf v)) (p : SmoothMarked v a F)
    (x : ProjectiveMarks.Plane K) (h : x ∈ outside (coordsOf v)) :
    JacobianOpen.At (FiberEquation.member a.1.toNat F) (ProjectiveMarks.base K) x := by
  obtain ⟨k,y,rfl⟩ := covered x
  obtain ⟨i,rfl⟩ := RelativeCurve.axis_surjective k
  rw [JacobianOpen.restrict,FiberEquation.member,Hypersurface.restrict,Hypersurface.localIdeal,
    MovingForm.same_read,ProjectiveMarks.base,inclusion_base]
  apply JacobianOpen.away (inclusion K (axis i) ⁻¹ᵁ outside (coordsOf v)) h
  intro z t q
  exact t (in_center d (singular_marked p q))

theorem plain_chart [IsAlgClosed K] (d : Separated (coordsOf v)) (p : SmoothMarked v a F)
    (x : (outside (coordsOf v)).toScheme) :
    JacobianOpen.At (FiberEquation.curve v a.1.toNat F) (family (coordsOf v)) (plain _ x) := by
  rw [JacobianOpen.restrict,FiberEquation.curve,StrictCurve.on_plain,BlowCenter.family,
    ← Category.assoc,plain_down,← JacobianOpen.restrict]
  exact ordinary d p _ x.2

end
end EPI.Incidence.Coble.SmoothFiber
