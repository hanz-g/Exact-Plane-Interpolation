import EPIMotionBase

/-! Ten disjoint sections over the common square-zero base specialize
to the prescribed marked points and to every dual-number motion. -/
namespace EPI.Incidence.Coble.TangentBase
open EPI.Incidence.Marked hiding X
open Transverse Smoothing EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open TrivSqZeroExt
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

def axis (j : Ten) (i : Fin 2) : Form K :=
  { toFun := fun w => w j i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def marks (v : Ten → K × K) : Ten → Ring K × Ring K :=
  fun j => (⟨(v j).1,axis j 0⟩, ⟨(v j).2,axis j 1⟩)

theorem at_origin (v : Ten → K × K) :
    PlaneBase.change (centre K) (coordinates (marks v)) = coordinates v := by
  funext j i
  fin_cases i <;> rfl

theorem at_vector (v : Ten → K × K) (w : Motion K) :
    PlaneBase.change (velocity w) (coordinates (marks v)) = coordinates (movingSites v w) := by
  funext j i
  apply TrivSqZeroExt.ext
  · refine (TrivSqZeroExt.fst_map (LinearMap.applyₗ (R:=K) (M₂:=K) w) _).trans ?_
    fin_cases i <;> rfl
  · refine (TrivSqZeroExt.snd_map (LinearMap.applyₗ (R:=K) (M₂:=K) w) _).trans ?_
    fin_cases i <;> rfl

theorem apart (e : Function.Injective v) :
    Separated (coordinates (marks v)) := by
  intro j k h
  obtain ⟨i,u⟩ := separate e h
  refine ⟨i,isUnit_iff_isUnit_fst.mpr ?_⟩
  fin_cases i <;> exact u

end
end EPI.Incidence.Coble.TangentBase
