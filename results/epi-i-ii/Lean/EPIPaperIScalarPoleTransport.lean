import EPIPaperIScalarGenericPoleTest

/-! The comparison on the degree-one bundle provides the required comparison on cubics by functoriality in the Picard group. -/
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
open TauCeti.AlgebraicGeometry
open EPI.NativeConormalRatio
variable {Y : Scheme.{u}} (q : X ⟶ Y) (M₀ : InvertibleSheaf Y)
    (z : Γ(M₀.obj,⊤))
    (a : Γ((M₀.objTensorPow 2).obj,⊤)) (d : Γ((M₀.objTensorPow 3).obj,⊤))

open TauCeti.AlgebraicGeometry.LineBundleClass
theorem generic_power_iso (e : (Scheme.Modules.pullback q).obj M₀.obj ≅ M.obj) (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback q).obj (M₀.objTensorPow n).obj ≅ (powerLine M n).obj) := by
  have h : mk ((InvertibleSheaf.pullback q).obj M₀) = mk M :=
    mk_eq_mk_iff.mpr ⟨e⟩
  change Nonempty (((InvertibleSheaf.pullback q).obj (M₀.objTensorPow n)).obj ≅ (powerLine M n).obj)
  apply mk_eq_mk_iff.mp
  rw [← LineBundleClass.pullback_mk,mk_objTensorPow,LineBundleClass.pullback_pow,
    LineBundleClass.pullback_mk,h,powerLine_class]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
