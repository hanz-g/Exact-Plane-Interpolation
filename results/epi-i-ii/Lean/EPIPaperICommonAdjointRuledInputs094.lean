import EPIPaperICommonAdjointPlaneInputs094

/-! II 10.2 and 10.4. The fibre and nonnegative-order Euler formula suffice on a ruled tower. -/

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
/-! Paper II, Lemmas 10.2 and 10.4. The fibre gives the required test even though its square is zero. -/
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K] [IsLocallyNoetherian X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {n : ℕ} (h : ℕ) (S F : LineBundleClass X) (E : Fin n → LineBundleClass X)

abbrev ruledD (x y : ℤ) (w : Fin n → ℤ) : LineBundleClass X :=
  S^x * F^y * ∏ i, E i^(-w i)

omit [X.IsProjectiveOver K] [IsIntegral X] [IsLocallyNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem ruled_omega : ruledD S F E (-2) (-((h:ℤ)+2)) (fun _ => -1) =
    S^(-2:ℤ) * F^(-((h:ℤ)+2)) * ∏ i, E i := by
  simp [ruledD]

def RuledGram (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    (t : ℕ) {r : ℕ} (L M : LineBundleClass Y) (D : Fin r → LineBundleClass Y) : Prop :=
  ∀ x y w, let A := ruledD L M D x y w
           classIntersectionNumber k Y A L = -(t:ℤ)*x+y ∧
           classIntersectionNumber k Y A M = x ∧
           (∀ i, classIntersectionNumber k Y A (D i) = w i) ∧
           classIntersectionNumber k Y A A = 2*x*y-(t:ℤ)*x^2-∑ i,(w i)^2

include d in
omit [IsAlgClosed K] in
theorem ruled_test (W : LineBundleClass X)
    (hw : W = S^(-2:ℤ) * F^(-((h:ℤ)+2)) * ∏ i, E i)
    (gen : ∀ A, ∃ x y w, A = ruledD S F E x y w)
    (g : RuledGram K h S F E)
    (nef : ∀ η : CodimensionOnePoint X,
      0 ≤ classIntersectionNumber K X F (LineBundleClass.primeDivisorClass η)) :
    TestClass K W F := by
  refine ⟨nef_of_prime d.le F nef,?_,?_,?_⟩
  · have e : ruledD S F E 0 1 0 = F := by simp [ruledD]
    have u := (g 0 1 0).2.1
    rw [e] at u
    exact u.ge
  · rw [hw,← ruled_omega h S F E,(g _ _ _).2.1]
    norm_num
  · intro A
    obtain ⟨x,y,w,rfl⟩ := gen A
    rw [(g x y w).2.1,(g x y w).2.2.2]
    rintro rfl
    simpa using Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (w i))
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Recover the adjoint identity on the cone of nonnegative orders. -/
variable [X.IsProjectiveOver K] [IsIntegral X]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {n : ℕ} (h : ℕ) (S F : LineBundleClass X) (E : Fin n → LineBundleClass X)

include d in
theorem ruled_pair (g : RuledGram K h S F E)
    (W : LineBundleClass X) (hw : W = S^(-2:ℤ) * F^(-((h:ℤ)+2)) * ∏ i, E i)
    (x y : ℤ) (w : Fin n → ℤ) :
    classIntersectionNumber K X (ruledD S F E x y w) W =
      ((h:ℤ)-2)*x - 2*y + ∑ i, w i := by
  let D := ruledD S F E x y w
  have u (s : Finset (Fin n)) :
      classIntersectionNumber K X D (∏ i ∈ s, E i) = ∑ i ∈ s, w i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,
        classIntersectionNumber_mul_right K d.le,ih,(g x y w).2.2.1 i]
  rw [hw,classIntersectionNumber_mul_right K d.le,u,
    classIntersectionNumber_mul_right K d.le,classIntersectionNumber_zpow_right K d.le,
    classIntersectionNumber_zpow_right K d.le,(g x y w).1,(g x y w).2.1]
  ring

include d in
theorem ruled_positive (g : RuledGram K h S F E)
    (W : LineBundleClass X) (hw : W = S^(-2:ℤ) * F^(-((h:ℤ)+2)) * ∏ i, E i)
    (x y : ℤ) (w : Fin n → ℕ)
    (r : 2 * euler K (ruledD S F E x y (fun i => (w i:ℤ))) =
      (x+1)*(2*y+2-(h:ℤ)*x) - ∑ j, (w j:ℤ)*((w j:ℤ)+1)) :
    EulerIdentity K W (ruledD S F E x y (fun i => (w i:ℤ))) := by
  rw [EulerIdentity,r,(g _ _ _).2.2.2,ruled_pair d h S F E g W hw]
  simp only [pow_two,mul_add,mul_one,Finset.sum_add_distrib]
  ring
end

section
/-! Paper II, Lemmas 10.2 and 10.4. Every signed class is a quotient of two classes of nonnegative orders. -/
variable [X.IsProjectiveOver K] [IsIntegral X] [IsAlgClosed K]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
  (d : topologicalKrullDim X = 2)
  {n : ℕ} (h : ℕ) (S F : LineBundleClass X) (E : Fin n → LineBundleClass X)

omit [X.IsProjectiveOver K] [IsIntegral X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] in
theorem clear_orders (x y : ℤ) (w : Fin n → ℤ) :
    ruledD S F E x y w * ruledD S F E 0 0 (fun i => ((-w i).toNat : ℤ)) =
      ruledD S F E x y (fun i => ((w i).toNat : ℤ)) := by
  unfold ruledD
  rw [zpow_zero,zpow_zero,one_mul,one_mul,mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_add]
  congr 1
  dsimp only
  omega

include d in
theorem ruled_data (W : LineBundleClass X)
    (hw : W = S^(-2:ℤ) * F^(-((h:ℤ)+2)) * ∏ i, E i)
    (gen : ∀ A, ∃ x y w, A = ruledD S F E x y w)
    (g : RuledGram K h S F E)
    (r : ∀ (x y : ℤ) (w : Fin n → ℕ), 2 * euler K (ruledD S F E x y (fun i => (w i:ℤ))) =
      (x+1)*(2*y+2-(h:ℤ)*x) - ∑ j, (w j:ℤ)*((w j:ℤ)+1))
    (two : betti K (1 : LineBundleClass X) 2 = 0) : EulerData K W := by
  have t : 2 * euler K (1 : LineBundleClass X) = 2 := by simpa [ruledD] using r 0 0 0
  have one : euler K (1 : LineBundleClass X) = 1 := by omega
  refine from_intersections d.le one two (fun A => ?_)
  obtain ⟨x,y,w,rfl⟩ := gen A
  apply cancel_euler d.le one _ (ruledD S F E 0 0 (fun i => ((-w i).toNat : ℤ)))
  · rw [clear_orders]
    exact ruled_positive d h S F E g W hw x y _ (r x y (fun i => (w i).toNat))
  · exact ruled_positive d h S F E g W hw 0 0 _ (r 0 0 (fun i => (-w i).toNat))
end

end
end EPI.Incidence.Adjoint
