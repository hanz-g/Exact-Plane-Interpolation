import EPIPaperICommonAdjointElementaryVanishing094

/-! II 10.2 and 10.4. From numerical identities to the integral and real prime versions. -/

namespace EPI.Incidence.Adjoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.Incidence.Coble.GeometricNef.Points
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_surjective)
open scoped AlgebraicGeometry Classical
universe u
variable {X : Scheme.{u}} {K : Type u} [Field K] [X.Over (Spec (.of K))]
open EPI.Incidence.Coble.SectionCurve EPI.Incidence.Coble.GeometricNef
open EPI.ActualSiteTensorSection EPI.ActualOpenDualFrame
open BiranII.NativeClosedLineDiagram BiranII.NativeIdealLineMultiplication
open BiranII.NativeClosedIdealLineExact
open MonoidalCategory CategoryTheory.Limits
open EPI.Incidence.SurfaceTrace
open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
open Scheme.IdealSheafData TopologicalSpace
open EPI.ExtRow
open MonoidalClosed EPI.Incidence.PlaneMotion
open EPI.Incidence.NormalDirections.Tangent

section
/-! Paper II, Lemmas 10.2 and 10.4. Extend numerical Riemann Roch by cancellation and test nefness on primes. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X ≤ 2)
  {W : LineBundleClass X}

def EulerIdentity (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (C A : LineBundleClass Y) : Prop :=
  2 * euler k A = 2 + classIntersectionNumber k Y A A - classIntersectionNumber k Y A C

include d in
theorem cancel_euler (one : euler K (1 : LineBundleClass X) = 1) (A B : LineBundleClass X)
    (p : EulerIdentity K W (A * B)) (q : EulerIdentity K W B) :
    EulerIdentity K W A := by
  unfold EulerIdentity euler at p q ⊢
  rw [eulerCharBelow_mul K d,classIntersectionNumber_mul_left K d,
    classIntersectionNumber_mul_right K d,classIntersectionNumber_mul_right K d,
    classIntersectionNumber_mul_left K d,classIntersectionNumber_comm (k:=K) B A] at p
  unfold euler at one
  omega

include d in
theorem from_intersections [IsAlgClosed K] (one : euler K (1 : LineBundleClass X) = 1)
    (two : betti K (1 : LineBundleClass X) 2 = 0) (all : ∀ A, EulerIdentity K W A) :
    EulerData K W := by
  refine ⟨?_,one,fun A => ?_⟩
  · have r := surface_euler K (1 : LineBundleClass X)
    rw [one,two,constant_rank] at r
    omega
  · have a := all A⁻¹
    have b := all (W * A)
    unfold EulerIdentity at a b
    rw [classIntersectionNumber_inv_left K d,classIntersectionNumber_inv_right K d,
      classIntersectionNumber_inv_left K d] at a
    rw [classIntersectionNumber_mul_left K d,classIntersectionNumber_mul_right K d,
      classIntersectionNumber_mul_right K d,classIntersectionNumber_mul_left K d,
      classIntersectionNumber_comm (k:=K) W A] at b
    omega

include d in
theorem nef_of_prime [IsLocallyNoetherian X] (B : LineBundleClass X) (hn : ∀ η : CodimensionOnePoint X,
    0 ≤ classIntersectionNumber K X B (LineBundleClass.primeDivisorClass η)) :
    ∀ a : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
      0 ≤ classIntersectionNumber K X a.toMul B := by
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  intro a ha
  obtain ⟨D,e,rfl⟩ := Scheme.mem_effectiveClasses_iff_exists_weilDivisor.mp ha
  rw [classIntersectionNumber_comm,classIntersectionNumber_weilToLineBundleClassHom_right K d,
    Finsupp.sum]
  exact Finset.sum_nonneg fun η _ => mul_nonneg (e η) (hn η)
end

section
/-! Paper II, Lemmas 10.2 and 10.4. The integral and real prime tests used by both endpoint statements. -/
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K] [IsLocallyNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (R : EulerData K W) (N : LineBundleClass X)
  (t : TestClass K W N)

include d R t in
theorem adjoint_line (D : InvertibleSheaf X) (B : LineBundleClass X) (e : mk D = W * B)
    (nef : ∀ η : CodimensionOnePoint X,
      0 ≤ classIntersectionNumber K X B (LineBundleClass.primeDivisorClass η))
    (big : 0 < classIntersectionNumber K X B B) :
    Subsingleton (Cohomology D.obj 1) := by
  have h := adjoint_from_test d R B (nef_of_prime d.le B nef) big N t
  exact ss_of_rank D 1 (by rw [e]; exact h)

open scoped TensorProduct in
include d R t in
theorem adjoint_real (D : InvertibleSheaf X) (B : LineBundleClass X) (e : mk D = W * B)
    (nef : ∀ η : CodimensionOnePoint X, 0 ≤ (classIntersectionForm K d.le).baseChange ℝ
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul B)
      ((1:ℝ) ⊗ₜ[ℤ] Additive.ofMul (LineBundleClass.primeDivisorClass η)))
    (big : 0 < classIntersectionNumber K X B B) :
    Subsingleton (Cohomology D.obj 1) := by
  refine adjoint_line d R N t D B e (fun η => ?_) big
  have h := nef η
  rw [LinearMap.BilinForm.baseChange_tmul,classIntersectionForm_apply] at h
  simpa [zsmul_eq_mul] using h
end

end
end EPI.Incidence.Adjoint
