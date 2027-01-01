import EPIPaperIBridgeComparisonNodeEvaluation
import EPIPaperIScalarAlongReparametrize
import EPIPaperIScalarComponentProduct

/-! Comparing a component frame is equivalent to comparing it in the ambient fiber -/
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

theorem Along.exists_on (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) (i : (pullback q).obj M ≅ (pullback q).obj N)
    (f : LineFrame M U) (g : LineFrame N U) :
    ∃ r : K, Along q p i f g r := by
  obtain ⟨a,ha⟩ := (g.onPreimage q).at_self.2 (i.hom.app _ (q.pullbackSections M U f.section₀))
  exact ⟨_,h,a,ha.symm,rfl⟩

theorem Along.in_fiber (c : w = p ≫ q) (h : Along q p i f g r) :
    Along w (𝟙 _) (inFiber c i) f g r := by
  subst w
  have h' : Along q (𝟙 _ ≫ p) i f g r := by simpa only [Category.id_comp]
  exact h'.parametrize

theorem Along.of_fiber (c : w = p ≫ q)
    (h : Along w (𝟙 _) (inFiber c i) f g r) : Along q p i f g r := by
  have u : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U) := by
    have z : ⊤ ≤ w ⁻¹ᵁ U := by simpa only [Category.id_comp] using
      (show ⊤ ≤ (𝟙 _ ≫ w) ⁻¹ᵁ U from h.full)
    rw [c] at z
    exact z
  obtain ⟨r',t⟩ := Along.exists_on u i f g
  exact (t.in_fiber c |>.unique h) ▸ t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
