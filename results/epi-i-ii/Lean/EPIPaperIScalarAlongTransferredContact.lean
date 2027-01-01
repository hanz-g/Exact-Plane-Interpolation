import EPIPaperIScalarObservedAtNode
import EPIPaperIScalarAlongEvaluation

/-! Contact read in the two component frames through a single functional -/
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
variable {k : Z ⟶ X} {d : SpecOf K ⟶ Z}
    {n : (pullback k).obj M ≅ (pullback k).obj N}
    (c : w = p ≫ q) (j : w = d ≫ k)

theorem Along.transfer
    (h : Along k d n f g r)
    (e : μ (pullback w) M F ≫ (inFiber c v).hom =
      evaluate (inFiber j n).hom (atNode c z))
    (t : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) :
    Along q p v (together f f') g
      (r * observed p t z (f'.onPreimage q).section₀) := by
  apply Along.of_fiber c
  have u : ⊤ ≤ (𝟙 (SpecOf K)) ⁻¹ᵁ (w ⁻¹ᵁ U) := (h.in_fiber j).full
  have x := Along.evaluate_at (f':=f') (atNode c z) (inFiber c v) e (h.in_fiber j) u
  rw [observed.at_fiber z c f' t u] at x
  exact x

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
