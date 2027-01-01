import EPIPaperIScalarWindowRank

/-! Each quadratic comparison can be stated in the forward direction only. The rank two calculation is on the original elliptic curve. -/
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

include b h a hI hP hM in
theorem LineAtlas.quadratic_rank (l : 2 < r) (k : j ≤ 2) :
    Module.finrank S (c.quadraticAt u r j) = 2 := by
  have w : (quadraticLine P M j).eulerDegree K = 2 := by
    rw [← LineBundleClass.eulerDegree_mk,quadraticLine,LineBundleClass.mk_tensorProduct,
      powerLine_class,powerLine_class,LineBundleClass.eulerDegree_mul_of_smooth,
      class_pow,class_pow,LineBundleClass.eulerDegree_mk,LineBundleClass.eulerDegree_mk,hP,hM]
    omega
  exact c.rank_line u b h D a hI (Y:=quadraticLine P M j) (quadraticBasis c.p c.d j)
    (u.trace.isUnit.mul (u.ratio.isUnit.pow j)) w (by decide) l

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
