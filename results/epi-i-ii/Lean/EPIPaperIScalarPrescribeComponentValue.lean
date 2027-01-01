import EPIPaperIScalarFrameRescale
import EPIPaperIScalarReadAffineBase

/-! At each contact the coefficient on the old side can be prescribed by a shared frame -/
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

open EPI.Incidence.Coble.Copies (SpecOf)
open Branch Lift
variable {K : Type u} [Field K]
    {X Y Z : Scheme.{u}} {M N F G : X.Modules} {U V : X.Opens}
    {q : Y ⟶ X} {p : SpecOf K ⟶ Y}
    {i : (pullback q).obj M ≅ (pullback q).obj N}
    {f : LineFrame M U} {g : LineFrame N U} {r : K}
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)
variable {D : TwoEnds K X Y Z} {a b a' b' : Bool → K}
open TauCeti.AlgebraicGeometry.LineBundleClass (mk mk_eq_mk_iff mk_tensorProduct)
variable {H J : LineBundleClass X}

variable {W : Scheme.{u}}
open BridgeComparison
variable {w : SpecOf K ⟶ X}

theorem Along.prescribe
    (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U))
    (i : (pullback q).obj M ≅ (pullback q).obj N)
    (f : LineFrame M U) (g : LineFrame N U)
    (d : X ⟶ Spec (.of (PowerSeries K)))
    (hs : (p ≫ q) ≫ d = Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))))
    (hr : r ≠ 0) :
    ∃ f₀ : LineFrame M U, Along q p i f₀ g r := by
  obtain ⟨s,t⟩ := Along.exists_on h i f g
  have c := ((isUnit_iff_ne_zero.mpr (div_ne_zero hr t.ne_zero)).map PowerSeries.C).map
    (openCoeff d U)
  have y : ⊤ ≤ (p ≫ q) ⁻¹ᵁ U := h
  have v := t.adjust c y
  rw [trait_coeff _ y d _ hs,PowerSeries.constantCoeff_C,div_mul_cancel₀ _ t.ne_zero] at v
  exact ⟨_,v⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
