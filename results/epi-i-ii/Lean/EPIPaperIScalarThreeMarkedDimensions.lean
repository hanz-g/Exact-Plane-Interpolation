import EPIPaperIScalarTaylorFromCubic

/-! Riemann--Roch gives the dimensions of the cubic and the two marked systems on the same curve. Only the original three degrees occur. -/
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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
open CurveEuler (HasGenus)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    {s : Copies.SpecOf K ⟶ X}
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) 1)
    (hP : P.eulerDegree K = 1) (hM : M.eulerDegree K = 1)
    (hL : L.eulerDegree K = -(x:ℤ))

include b h hP hM hL in
theorem marked_dimensions :
    finrank K Γ((powerLine M 3).obj,⊤) = 3 ∧
    finrank K Γ(M.obj,⊤) = 1 ∧ finrank K Γ((scalarLine P M L (x+1) 1).obj,⊤) = 1 := by
  have v := line_rank b h _ (cubic_degree hM) (by norm_num)
  have z := line_rank b h _ hM (by norm_num)
  have t := scalar_rank (m:=x+1) b h hP hM hL (by omega) ⟨1,by omega⟩
  change (finrank K Γ((scalarLine P M L (x+1) 1).obj,⊤) : ℤ) = _ at t
  omega

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
