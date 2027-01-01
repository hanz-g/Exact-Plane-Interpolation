import EPIPaperICommonAdjointInvertibleKernel094

/-! II 10.2 and 10.4. Vanishing for a big nef adjoint from Euler data and a test class. -/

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
/-! Paper II, Lemmas 10.2 and 10.4. A strict lifting inequality excludes all nonsplit classes. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (H : Polarization K W)
  (U C A B : InvertibleSheaf X)
  (e : 𝟙_ X.Modules ≅ U.obj) (hU : mk U = 1)
  (hB : (mk B)⁻¹ = W) (hA : (mk A)⁻¹ = W * mk C)
  (nef : ∀ a : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
    0 ≤ classIntersectionNumber K X a.toMul (mk C))
  (big : 0 < classIntersectionNumber K X (mk C) (mk C))

include d H e hU hB hA nef big in
theorem inverse_from_gap (van : betti K W 1 = 0)
    (gap : betti K (W * (mk C)⁻¹) 1 < betti K (W * mk C) 0) :
    betti K (mk C)⁻¹ 1 = 0 := by
  by_contra n
  have : AlgebraicGeometry.IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of K))
  have c : mk B * (mk A)⁻¹ = mk C := by
    rw [hA,← hB,mul_inv_cancel_left]
  obtain ⟨P,p⟩ := nonsplit_row U C (K:=K) (by rw [hU,one_mul]; exact n)
  obtain ⟨Q,q⟩ := nonsplit_row A B (K:=K) (by
    rw [← c,mul_inv,inv_inv,mul_comm] at n
    exact n)
  let F := dualLineRow A B Q
  obtain ⟨a,m⟩ := adjoint_pairing H U C A B P Q hU hB hA van gap
  have s : mk B.dual = W := by rwa [← LineBundleClass.inv_mk]
  have t : mk A.dual = W * mk C := by rwa [← LineBundleClass.inv_mk]
  obtain ⟨r,z,w⟩ := rank_one_map H U C B.dual A.dual P F e s t a m
  obtain ⟨L,f,g,i,j⟩ := line_factor U C B.dual A.dual P F a m (A.dual ⊗ B.dual) r z w
  exact no_line_bridge d H U C A B P Q hU hB c nef big p q L f g i j
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Adjoint vanishing without a characteristic or liftability hypothesis. -/
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {W : LineBundleClass X} (H : Polarization K W) (R : EulerData K W)
  (B : LineBundleClass X)
  (nef : ∀ a : Additive (LineBundleClass X), a ∈ X.effectiveClasses →
    0 ≤ classIntersectionNumber K X a.toMul B)
  (big : 0 < classIntersectionNumber K X B B)

include d H R nef big in
/-- Vanishing on a factorial projective surface with rational Euler
data and canonical degree negative for the chosen polarization.
Neither a characteristic restriction nor a lifting hypothesis is used. -/
theorem nef_big_inverse : betti K B⁻¹ 1 = 0 := by
  by_cases empty : betti K B 0 = 0
  · have gap := adjoint_excess d H R B empty (positive_degree d H nef big) big
    obtain ⟨C,rfl⟩ := mk_surjective B
    obtain ⟨A,ha⟩ := mk_surjective (W * mk C)⁻¹
    obtain ⟨N,hn⟩ := mk_surjective W⁻¹
    exact inverse_from_gap d H (InvertibleSheaf.trivial X) C A N
      (InvertibleSheaf.trivialObjIsoUnit X).symm LineBundleClass.mk_trivial
      (by rw [hn,inv_inv]) (by rw [ha,inv_inv]) nef big (unit_canonical d H R) gap
  · exact effective_inverse d H R.unit B (effective_of_sections K (Nat.pos_of_ne_zero empty)) nef big

include d H R nef big in
theorem nef_big_adjoint : betti K (W * B) 1 = 0 :=
  (middle_rank d H R B).symm.trans (nef_big_inverse d H R B nef big)

include d R nef big in
theorem adjoint_from_test (N : LineBundleClass X) (t : TestClass K W N) :
    betti K (W * B) 1 = 0 := by
  obtain ⟨P⟩ := test_polarization d N t
  exact nef_big_adjoint d P R B nef big
end

end
end EPI.Incidence.Adjoint
