import EPIPaperIScalarGlobalTensorRead

/-! A product of total degree at most ten is zero as soon as its first eleven coefficients vanish in the marked frame. -/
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
local notation "PS" => PowerSeries S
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

include a hI in
theorem LineAtlas.eleven_injective (g : LineFrame H.obj c.domain)
    {t : PS} (v : IsUnit t) (w : H.eulerDegree K ≤ 10) :
    SeparatedAt (MarkedChart.chart u.φ t (LinearMap.range (c.expand g))) := by
  apply chart_separated u.parameter v
  intro z k
  obtain ⟨y,e⟩ := a.parameter
  refine frame_order (K:=K) (L:=H) (r:=11) D a.supported c.affine g z
    (a.simple.reflect (fun _ j => c.t.trace c.b c.affine j) e k) ?_
  rw [hI,mul_neg_one]
  omega

omit [QuasiSeparatedSpace X] in
theorem tensor_degree (H J : InvertibleSheaf X) :
    (H.tensorProduct J).eulerDegree K = H.eulerDegree K + J.eulerDegree K := by
  rw [← LineBundleClass.eulerDegree_mk,LineBundleClass.mk_tensorProduct,
    LineBundleClass.eulerDegree_mul_of_smooth,LineBundleClass.eulerDegree_mk,
    LineBundleClass.eulerDegree_mk]

omit [QuasiSeparatedSpace X] in
theorem cubic_degree (hP : P.eulerDegree K = 1) : (powerLine P 3).eulerDegree K = 3 := by
  rw [← LineBundleClass.eulerDegree_mk,powerLine_class,class_pow,
    LineBundleClass.eulerDegree_mk,hP]
  norm_num

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
