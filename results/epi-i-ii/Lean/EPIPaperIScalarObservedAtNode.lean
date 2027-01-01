import EPIPaperIScalarAlongFiberEquivalence
import EPIPaperIScalarFunctionalRatio

/-! The observed value of a pulled functional computed in the common fiber -/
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

theorem observed.fiber_section (p : SpecOf K ⟶ Y) (f : LineFrame F U) :
    (atNode (rfl : p ≫ q = p ≫ q) z).app (p ⁻¹ᵁ (q ⁻¹ᵁ U)) (f.onPreimage (p ≫ q)).section₀ =
      (p.app (q ⁻¹ᵁ U) (z.app _ (f.onPreimage q).section₀) : Γ(SpecOf K,p ⁻¹ᵁ (q ⁻¹ᵁ U))) := by
  unfold atNode
  rw [via_refl]
  change (pullbackObjUnitIso p).hom.app (p ⁻¹ᵁ (q ⁻¹ᵁ U))
    (((pullback p).map z).app (p ⁻¹ᵁ (q ⁻¹ᵁ U))
      (((pullbackComp p q).inv.app F).app _ ((p ≫ q).pullbackSections F U f.section₀))) = _
  refine (congrArg (fun v => (pullbackObjUnitIso p).hom.app (p ⁻¹ᵁ (q ⁻¹ᵁ U))
    (((pullback p).map z).app (p ⁻¹ᵁ (q ⁻¹ᵁ U)) v))
      (q.pullbackSections_comp F U p f.section₀)).trans ?_
  exact (congrArg ((pullbackObjUnitIso p).hom.app (p ⁻¹ᵁ (q ⁻¹ᵁ U)))
    (p.pullbackSections_naturality _ _ z (f.onPreimage q).section₀)).trans <|
    p.pullbackObjUnitIso_hom_app_pullbackSections (q ⁻¹ᵁ U) _

theorem observed.at_fiber (c : w = p ≫ q)
    (f : LineFrame F U) (h : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U)) (b : ⊤ ≤ (𝟙 (SpecOf K)) ⁻¹ᵁ (w ⁻¹ᵁ U)) :
    observed (𝟙 (SpecOf K)) b (atNode c z) (f.onPreimage w).section₀ =
      observed p h z (f.onPreimage q).section₀ := by
  subst w
  unfold observed
  change evalTrait (𝟙 (SpecOf K)) b ((atNode (rfl : p ≫ q = p ≫ q) z).app (p ⁻¹ᵁ (q ⁻¹ᵁ U))
    (f.onPreimage (p ≫ q)).section₀) = _
  rw [observed.fiber_section z p f]
  have h' : ⊤ ≤ (𝟙 _ ≫ p) ⁻¹ᵁ (q ⁻¹ᵁ U) := by simpa only [Category.id_comp]
  change evalTrait (𝟙 (SpecOf K)) b (p.app (q ⁻¹ᵁ U) (z.app _ (f.onPreimage q).section₀)) = _
  refine (trait_comp (𝟙 (SpecOf K)) p h' b (z.app _ (f.onPreimage q).section₀)).trans ?_
  simp only [Category.id_comp]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
