import EPIPaperIScalarNonvanishingFrame
import EPIPaperICommonSymmetricPullFrame

/-! Read global sections in the actual pullback frame after changing the curve and identifying the target line. -/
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

variable {A : Y.Modules} {W : Y.Opens}

theorem LineFrame.onPreimage_read (e : LineFrame A W) (s : Γ(A,⊤)) :
    (e.onPreimage q).read (q.pullbackSections A ⊤ s) = q.app W (e.read s) := by
  apply ((e.onPreimage q).read_eq _ _).mpr
  refine (q.pullbackSections_restrict A ⊤ W.leTop s).trans ?_
  rw [(e.read_eq s _).mp rfl,map_smulₛₗ]
  rfl

def pullVia (i : (pullback q).obj A ≅ T) (s : Γ(A,⊤)) : Γ(T,⊤) :=
  i.hom.app ⊤ (q.pullbackSections A ⊤ s)

theorem LineFrame.via_preimage_read (e : LineFrame A W) (i : (pullback q).obj A ≅ T)
    (s : Γ(A,⊤)) : ((e.onPreimage q).via i).read (pullVia q i s) = q.app W (e.read s) := by
  unfold pullVia
  let B := (pullback q).obj A
  let f := e.onPreimage q
  let k : Γ(B,q ⁻¹ᵁ W) ≃ₗ[Γ(X,q ⁻¹ᵁ W)] Γ(T,q ⁻¹ᵁ W) :=
    ((sectionsFunctor (q ⁻¹ᵁ W)).mapIso i).toLinearEquiv
  let a : Γ(B,⊤) := q.pullbackSections A ⊤ s
  rw [← e.onPreimage_read q]
  apply ((f.via i).read_eq _ _).mpr
  change T.presheaf.map (q ⁻¹ᵁ W).leTop.op (i.hom.app ⊤ a) = f.read a • k f.section₀
  rw [← Hom.naturality_apply, (f.read_eq a _).mp rfl]
  exact _root_.map_smul k _ f.section₀

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
