import EPIPaperIScalarAlongComposite

/-! Pull a component reading back by a change of parameter -/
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

def parametrizedIso (k : W ⟶ Y) (i : (pullback q).obj M ≅ (pullback q).obj N) :
    (pullback (k ≫ q)).obj M ≅ (pullback (k ≫ q)).obj N :=
  ((pullbackComp k q).app M).symm ≪≫ (pullback k).mapIso i ≪≫ (pullbackComp k q).app N

theorem Along.parametrize {k : W ⟶ Y} {w : SpecOf K ⟶ W}
    (h : Along q (w ≫ k) i f g r) :
    Along (k ≫ q) w (parametrizedIso k i) f g r := by
  obtain ⟨u,c,d,z⟩ := h
  refine ⟨u,k.app _ c,?_,(trait_comp w k u u c).trans z⟩
  have v := congrArg (fun x => ((pullbackComp k q).hom.app N).app (k ⁻¹ᵁ (q ⁻¹ᵁ U))
    (k.pullbackSections _ _ x)) d
  dsimp only at v
  rw [← k.pullbackSections_naturality,LinearMap.map_smulₛₗ,
    Scheme.Modules.Hom.app_smul,iterated_section] at v
  exact (congrArg (fun x => ((pullbackComp k q).hom.app N).app (k ⁻¹ᵁ (q ⁻¹ᵁ U))
    (((pullback k).map i.hom).app (k ⁻¹ᵁ (q ⁻¹ᵁ U)) x))
    (q.pullbackSections_comp M U k f.section₀)).trans v

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
