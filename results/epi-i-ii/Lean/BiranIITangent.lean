import BiranIICotangent
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Intrinsic tangent-space formulation. The frame data and the
    first-order Euler condition follow from a dual-number test. -/
namespace BiranII
open Module LinearMap
noncomputable section
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
  (p : A →ₐ[K] K)

def pointRule (δ : A →ₗ[K] K) : Prop :=
  ∀ a b, δ (a*b) = δ a * p b + p a * δ b

def tangentTest (x y : A) : Prop :=
  ∀ δ : A →ₗ[K] K, pointRule p δ → δ x = 0 → δ y = 0 → ∀ a, δ a = 0

def centreMap : Module.End K A :=
  LinearMap.id - (Algebra.linearMap K A).comp p.toLinearMap

theorem centre_apply (a : A) : centreMap p a = centerFun p a := rfl

theorem centre_product (a b : A) :
    centreMap p (a*b) = p b • centreMap p a + p a • centreMap p b +
      centerFun p a * centerFun p b := by
  simp only [centre_apply,centerFun,map_mul,Algebra.smul_def]
  ring

theorem tangent_linear {f : A →ₗ[K] K}
    (hf : ∀ a ∈ atPoint p ^ 2, f a = 0) :
    pointRule p (f.comp (centreMap p)) := by
  intro a b
  rw [comp_apply,centre_product,map_add,map_add,map_smul,map_smul,
    hf (centerFun p a * centerFun p b) (by rw [sq]; exact Ideal.mul_mem_mul (center_mem p a) (center_mem p b)),
    add_zero,comp_apply,comp_apply,smul_eq_mul,smul_eq_mul,mul_comm (p b)]

theorem tangent_derivation (D : Module.End K A) (h : derivationRule D) :
    pointRule p (p.toLinearMap.comp D) := by
  intro a b
  change p (D (a*b)) = p (D a) * p b + p a * p (D b)
  rw [h,map_add,map_mul,map_mul]

theorem tangent_eval (T : Frame K A) (hp : tangentTest p T.x T.y)
    (δ : A →ₗ[K] K) (hd : pointRule p δ) (a : A) :
    δ a = δ T.x * p (T.X a) + δ T.y * p (T.Y a) := by
  let f := δ - (δ T.x • p.toLinearMap.comp T.X + δ T.y • p.toLinearMap.comp T.Y)
  have h (b : A) : f b = δ b - (δ T.x * p (T.X b) + δ T.y * p (T.Y b)) := rfl
  have g : pointRule p f := by
    intro b c
    rw [h,h,h,hd,T.hx,T.hy,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
    ring
  exact sub_eq_zero.mp (hp f g (by simp [h,T.xx,T.yx]) (by simp [h,T.xy,T.yy]) a)

theorem tangent_span (T : Frame K A) (hp : tangentTest p T.x T.y) :
    cotangentSpan T p := by
  intro a ha
  refine ⟨algebraMap K A (p (T.X a)),algebraMap K A (p (T.Y a)),?_⟩
  by_contra hn
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := (atPoint p ^ 2).restrictScalars K) hn inferInstance
  have h (b : A) (hb : b ∈ atPoint p ^ 2) : f b = 0 := by
    rw [← Submodule.mem_bot (R := K),← hz]
    exact ⟨b,hb,rfl⟩
  have g := tangent_eval p T hp _ (tangent_linear p h) a
  have eq : centreMap p a = a := by
    rw [centre_apply,centerFun,(mem_atPoint p).mp ha,map_zero,sub_zero]
  rw [comp_apply,eq,comp_apply,comp_apply] at g
  rw [map_sub,map_add,mul_comm (centerFun p T.x),mul_comm (centerFun p T.y),
    ← Algebra.smul_def,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hf
  exact hf (sub_eq_zero.mpr (by rw [g,centre_apply,centre_apply,mul_comm (p (T.X a)),mul_comm (p (T.Y a))]))
end
end BiranII
