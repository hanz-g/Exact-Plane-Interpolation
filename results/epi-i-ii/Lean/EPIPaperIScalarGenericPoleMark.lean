import EPIPaperIScalarTaylorMark

/-! Read both unscaled affine coordinates at the actual crossing on the fibre. -/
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
variable (i : (pullback q).obj (M₀.objTensorPow 3).obj ≅ (powerLine M 3).obj)
open Branch Lift
variable (j₀ : (pullback q).obj M₀.obj ≅ M.obj)
    (O : Copies.SpecOf K ⟶ X) (b : O ≫ (X ↘ Spec (.of K)) = 𝟙 _)
variable (p : RationalSection K I) (h : (I.support : Set X) ⊆ (q ⁻¹ᵁ M₀.obj.nonvanishingLocus z : X.Opens))

def poleMark : K × K :=
  (p.residue h (q.app (M₀.obj.nonvanishingLocus z) (native_conormal_power_ratio M₀ z 2 (by decide) a)),
    p.residue h (q.app (M₀.obj.nonvanishingLocus z) (native_conormal_power_ratio M₀ z 3 (by decide) d)))

theorem poleMark_spec :
    ReadsMark p h (genericPoleFrame q M₀ z i) (genericPoleNet q M₀ z a d i)
      (some (poleMark q M₀ z a d p h)) := by
  obtain ⟨e,f,g⟩ := genericPoleValues q M₀ z a d i
  unfold ReadsMark
  rw [e,f,g,map_one]
  exact ⟨one_ne_zero,(mul_one _).symm,(mul_one _).symm⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
