import EPILiftAllEquations

/-! A single square-zero base for all marked velocities. -/
namespace EPI.Incidence.Coble.TangentBase
open EPI.Incidence.Marked hiding X
open Transverse Smoothing EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]

abbrev Form := Motion K →ₗ[K] K
abbrev Ring := TrivSqZeroExt K (Form K)
abbrev centre : Ring K →+* K := (TrivSqZeroExt.fstHom K K (Form K)).toRingHom
abbrev generator : Form K → Ring K := TrivSqZeroExt.inr

variable {K}

def velocity (w : Motion K) : Ring K →+* D K :=
  (TrivSqZeroExt.map (LinearMap.applyₗ (R:=K) (M₂:=K) w)).toRingHom

theorem surjective : Function.Surjective (centre K) :=
  fun x => ⟨TrivSqZeroExt.inl x, rfl⟩

theorem kernel : RingHom.ker (centre K) = Ideal.span (Set.range (generator K)) := by
  apply le_antisymm
  · intro x hx
    apply Ideal.subset_span
    exact ⟨x.snd,TrivSqZeroExt.ext (show 0 = x.fst from (RingHom.mem_ker.mp hx).symm) rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact RingHom.mem_ker.mpr rfl

theorem centre_velocity (w : Motion K) :
    (residue K).comp (velocity w) = centre K :=
  RingHom.ext fun z => TrivSqZeroExt.fst_map _ z

theorem velocity_generator (w : Motion K) (l : Form K) :
    velocity w (generator K l) = liftK K (l w) * DualNumber.eps := by
  refine (TrivSqZeroExt.map_inr (LinearMap.applyₗ (R:=K) (M₂:=K) w) l).trans ?_
  apply TrivSqZeroExt.ext <;> simp [liftK]

end
end EPI.Incidence.Coble.TangentBase
