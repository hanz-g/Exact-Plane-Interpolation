import EPIPaperIScalarActualPoleNet

/-! The original six coefficients yield the equation of the generic net, with no normalization or division by its leading coefficient. -/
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
variable {R : Type*} [CommRing R] (δ : Fin 6 → R)
    (φ : R →+* Γ(Y,M₀.obj.nonvanishingLocus z)) (b : R →+* K)
local notation "W₀" => M₀.obj.nonvanishingLocus z

theorem genericPoleCubic
    (hb : ∀ r, q.app W₀ (φ r) = algebraMap K Γ(X,q ⁻¹ᵁ W₀) (b r))
    (h : let x := native_conormal_power_ratio M₀ z 2 (by decide) a
         let y := native_conormal_power_ratio M₀ z 3 (by decide) d
         y^2 = φ (δ 0) + φ (δ 1)*x + φ (δ 2)*y + φ (δ 3)*x^2 +
           φ (δ 4)*(x*y) + φ (δ 5)*x^3) :
    (genericPoleFrame q M₀ z i).Cubic (genericPoleNet q M₀ z a d i) (b ∘ δ) := by
  obtain ⟨e,f,g⟩ := genericPoleValues q M₀ z a d i
  unfold LineFrame.Cubic
  rw [e,f,g]
  dsimp only at h
  have k := congrArg (q.app W₀) h
  simp only [map_add,map_mul,map_pow,hb] at k
  exact from_affine _ _ _ _ k (mul_one _).symm (mul_one _).symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
