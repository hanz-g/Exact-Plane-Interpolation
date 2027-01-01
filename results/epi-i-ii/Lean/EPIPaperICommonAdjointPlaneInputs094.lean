import EPIPaperICommonAdjointPrimeVanishing094

/-! II 10.2 and 10.4. The plane intersection and Euler input. -/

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
/-! Paper II, Lemmas 10.2 and 10.4. The total line and its negative definite perpendicular on a plane tower. -/
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K] [IsLocallyNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {n : ℕ} (H : LineBundleClass X) (E : Fin n → LineBundleClass X)

abbrev planeD (a : ℤ) (m : Fin n → ℤ) : LineBundleClass X :=
  H^a * ∏ i, E i^(-m i)

omit [X.IsProjectiveOver K] [IsIntegral X] [IsLocallyNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem plane_omega : planeD H E (-3) (fun _ => -1) = H^(-3:ℤ) * ∏ i, E i := by
  simp [planeD]

include d in
omit [IsAlgClosed K] in
theorem plane_test (W : LineBundleClass X) (hw : W = H^(-3:ℤ) * ∏ i, E i)
    (gen : ∀ A, ∃ a m, A = planeD H E a m)
    (gram : ∀ a b m w,
      classIntersectionNumber K X (planeD H E a m) (planeD H E b w) =
      a*b - ∑ i, m i*w i)
    (nef : ∀ η : CodimensionOnePoint X,
      0 ≤ classIntersectionNumber K X H (LineBundleClass.primeDivisorClass η)) :
    TestClass K W H := by
  have pair (a m) : classIntersectionNumber K X (planeD H E a m) H = a := by
    have q := gram a 1 m 0
    have e : planeD H E 1 0 = H := by simp [planeD]
    simpa [e] using q
  refine ⟨nef_of_prime d.le H nef,?_,?_,?_⟩
  · have h := pair 1 0
    have e : planeD H E 1 0 = H := by simp [planeD]
    rw [e] at h
    exact h.ge.trans' zero_le_one
  · rw [hw,← plane_omega H E,pair]
    norm_num
  · intro A
    obtain ⟨a,m,rfl⟩ := gen A
    rw [pair,gram]
    rintro rfl
    simpa using Finset.sum_nonneg (s:=Finset.univ) (fun i _ => mul_self_nonneg (m i))
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Signed Euler formula supplies all duality data on the plane. -/
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K] [IsLocallyNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {n : ℕ} (H : LineBundleClass X) (E : Fin n → LineBundleClass X)

include d in
omit [IsLocallyNoetherian X] in
theorem plane_data (W : LineBundleClass X) (hw : W = H^(-3:ℤ) * ∏ i, E i)
    (gen : ∀ A, ∃ a m, A = planeD H E a m)
    (gram : ∀ a b m w,
      classIntersectionNumber K X (planeD H E a m) (planeD H E b w) =
      a*b - ∑ i, m i*w i)
    (rr : ∀ a m, 2 * euler K (planeD H E a m) = a*a + 3*a + 2 - ∑ i, m i*(m i+1))
    (two : betti K (1 : LineBundleClass X) 2 = 0) : EulerData K W := by
  have t : 2 * euler K (1 : LineBundleClass X) = 2 := by simpa [planeD] using rr 0 0
  refine from_intersections d.le (by omega) two (fun A => ?_)
  obtain ⟨a,m,rfl⟩ := gen A
  rw [EulerIdentity,rr,hw,← plane_omega H E,gram,gram]
  have cost : ∑ i, m i * (m i+1) = (∑ i, m i * m i) + ∑ i, m i := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib]
  rw [cost]
  simp only [mul_neg,mul_one,Finset.sum_neg_distrib]
  ring
end

end
end EPI.Incidence.Adjoint
