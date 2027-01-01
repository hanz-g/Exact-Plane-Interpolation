import EPIPaperIRaySector
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The ten-point intersection form in the signed weight convention of Paper I. -/
namespace EPI.RayPair
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Plane

abbrev Classes := ℝ × (Fin 10 → ℝ)

def dot (u v : Classes) : ℝ := u.1*v.1 - ∑ i, u.2 i * v.2 i

theorem comm (u v : Classes) : dot u v = dot v u := by
  simp only [dot,mul_comm]

theorem plus (u v w : Classes) : dot (u+v) w = dot u w + dot v w := by
  simp only [dot,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  ring

theorem scale (c : ℝ) (u v : Classes) : dot (c • u) v = c • dot u v := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_sub,
    Finset.mul_sum,mul_assoc]

def bilinear : Classes →ₗ[ℝ] Classes →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dot plus scale
    (fun u v w => by rw [comm,plus,comm v,comm w])
    (fun c u v => by rw [comm,scale,comm v])

def form : Classes →L[ℝ] Classes →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  (LinearMap.toContinuousLinearMap.toLinearMap.comp bilinear)

theorem form_eq (u v : Classes) : form u v = dot u v := rfl

def K : Classes := (-3,fun _ => -1)

theorem self : form K K = -1 := by
  norm_num [form_eq,K,dot]

def pair (C B : Classes) (s : 0 < dot K C) (f : 0 < dot K B) : Pair Classes :=
  ⟨form,comm,K,C,B,self,s,f⟩

def positive : Set Classes := {u | 0 < u.1 ∧ ∀ i, 0 < u.2 i}

theorem open_positive : IsOpen positive := by
  change IsOpen ({u : Classes | 0 < u.1} ∩ {u : Classes | ∀ i, 0 < u.2 i})
  apply IsOpen.inter (isOpen_lt continuous_const continuous_fst)
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_snd)

end Plane

end
end EPI.RayPair
