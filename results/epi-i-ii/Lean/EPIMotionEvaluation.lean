import EPIMarkedDirection

/-! The parameter equations on the marked family recover every linear form. -/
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
variable {F : Family v R} {A : Reduction F.b F.σ v} {w : Motion K}

attribute [local instance] Hartogs.over

theorem Slice.evaluates (P : Slice F A w) :
    P.model.direction.Evaluates (parameters F.b F.r) (fun l => l) w := by
  let a := BlowCenter.family (first v w)
  let c : Form K → Γ(Surface (first v w),⊤) := fun l => baseScalar a (liftK K (l w))
  refine ⟨c,fun l => ?_,fun l => ?_⟩
  · refine (scalar_res (F.eval w) P.model.f _ a P.base (F.r l)).trans ?_
    change baseScalar a (F.eval w (F.r l)) = baseScalar a (liftK K (l w)) *
      baseScalar a DualNumber.eps
    rw [F.pair,map_mul]
  · exact scalar_res (residue K) P.model.j a _ P.fibre (liftK K (l w))

end
end EPI.Incidence.Coble.TangentBase
