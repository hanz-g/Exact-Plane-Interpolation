import EPIPaperIScalarBothContactTraces

/-! A nonzero measured scalar certifies the nonvanishing of a fiber morphism -/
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
variable {f' : LineFrame F U}
    (z : (pullback q).obj F ⟶ 𝟙_ Y.Modules)
    (v : (pullback q).obj (M ⊗ F) ≅ (pullback q).obj N)
open Functor.LaxMonoidal

theorem observed.ne_zero (c : w = p ≫ q) (f : LineFrame F U)
    (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U))
    (e : observed p h z (f.onPreimage q).section₀ ≠ 0) :
    atNode c z ≠ 0 := by
  intro a
  have b : ⊤ ≤ (𝟙 (SpecOf K)) ⁻¹ᵁ (w ⁻¹ᵁ U) := by
    subst w
    exact h
  apply e
  rw [← observed.at_fiber z c f h b,a,observed]
  exact map_zero (evalTrait (𝟙 (SpecOf K)) b)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
