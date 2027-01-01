import EPIPaperIScalarIndependentFrames

/-! One flex net, the two pencils and a single system in degree three or four. All four tests are inclusions at one fixed precision. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open TauCeti Hartogs Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic EPI.Elliptic.Scalar
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open CurveEuler (HasGenus)
variable (u : FrameUnits S)
    [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))] [QuasiSeparatedSpace X]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (D : I.IsEffectiveCartier) (a : c.Simple) (hI : D.toInvertibleSheaf.eulerDegree K = -1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (hL : L.eulerDegree K = -(x:ℤ))
variable {F : Type*} [NormedField F] [CompleteSpace F] [CharZero F] [IsUltrametricDist F]
    [Algebra F S] {q p A : Fˣ}
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}

def LineAtlas.Eleven (x N : ℕ) (S : Type*) [Field S] [Algebra K S] [Algebra F S]
    (q p A : Fˣ) : Prop :=
  ∃ (u : FrameUnits S) (t : (PowerSeries S)ˣ),
    ProductTest.window S 11 u.φ t.val (LinearMap.range c.cubicRead) ≤
      slice S 11 (germs q p ((-p⁻¹)^3) 3) ∧
    (∀ j ≤ 1, c.quadraticAt u 11 j ≤ slice S 11 (germs q p ((-p⁻¹)^2 * p^j) 2)) ∧
    c.systemAt u 11 x (initial N) 0 ≤
      slice S 11 (germs q p (normalFactor A p N * (-p⁻¹)^(initial N)) (initial N))

omit [QuasiSeparatedSpace X] in
theorem small_degree (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1) (l : j ≤ 2) :
    (quadraticLine P M j).eulerDegree K = 2 := by
  rw [← LineBundleClass.eulerDegree_mk,quadraticLine,LineBundleClass.mk_tensorProduct,
    powerLine_class,powerLine_class,LineBundleClass.eulerDegree_mul_of_smooth,
    class_pow,class_pow,LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_mk,hP,hM]
  omega

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
