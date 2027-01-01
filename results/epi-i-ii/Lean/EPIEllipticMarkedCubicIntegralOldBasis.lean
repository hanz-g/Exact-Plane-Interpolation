import EPIEllipticMarkedCubicOldClassTransport

/-! Reflecting twice recovers the original class. Only the plane and the nine other marked ideals are needed on the old side. -/
namespace EPI.Elliptic.MarkedCubic
noncomputable section
set_option autoImplicit false
open EPI.Incidence EPI.Incidence.Marked EPI.Incidence.Coble
open EPI.Incidence.Coble.FirstNormalNativeConductor EPI.Incidence.Coble.FirstNormalNativeLine
open FastCurve Finset
variable {K : Type*} [Field K] (e : Fld →+* K)


def oldPlane : Coble.Div := (1,0)
def oldIdealAt (i : Ten) : Coble.Div := (0,fun j => if j = i then 1 else 0)

theorem reflect_deg (D : Coble.Div) : Kdot (oldClass D) = -Kdot D := by
  rw [oldClass,Kdot,pair_add,pair_scale,show pair canonical canonical = -1 by decide +kernel]
  unfold Kdot
  ring

theorem reflect_twice (D : Coble.Div) : oldClass (oldClass D) = D := by
  change oldClass D + (2*Kdot (oldClass D)) • canonical = D
  rw [reflect_deg,oldClass,mul_neg,neg_smul,add_neg_cancel_right]

theorem reflect_sub (D F : Coble.Div) : oldClass (D-F) = oldClass D - oldClass F := by
  have t : Kdot (D-F) = Kdot D - Kdot F := by simp [Kdot,sub_eq_add_neg]
  rw [oldClass,t,mul_sub,sub_smul,oldClass,oldClass]
  abel

theorem old_basis (S : AddSubgroup Coble.Div) (plane : oldPlane ∈ S)
    (pts : ∀ i : Fin 9, oldIdealAt (indexOf i) ∈ S)
    {D : Coble.Div} (z : D.2 0 = 0) : D ∈ S := by
  have d : D = D.1 • oldPlane + ∑ i : Ten, D.2 i • oldIdealAt i := by
    ext j
    · simp [oldPlane,oldIdealAt,Prod.fst_sum]
    · simp [oldPlane,oldIdealAt,Prod.snd_sum,Finset.sum_apply,apply_ite]
  rw [d]
  refine S.add_mem (S.zsmul_mem plane _) (S.sum_mem (fun i _ => ?_))
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [z,zero_smul]
    exact S.zero_mem
  · obtain ⟨k,rfl⟩ := actual_original_finite_mark_label_bijective.2 j
    rw [actual_original_finite_mark_label_succ]
    exact S.zsmul_mem (pts k) _

end
end EPI.Elliptic.MarkedCubic
