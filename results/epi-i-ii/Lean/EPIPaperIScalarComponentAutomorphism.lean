import EPIPaperIScalarReadProductAlong
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

/-! When the ambient lines agree, the component isomorphism differs from that comparison by a single global scalar. -/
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
variable (d : M ≅ N)



theorem component_scalar [isInvertible X N]
    (i : (pullback q).obj M ≅ (pullback q).obj N) :
    ∃ a : Γ(Y,⊤), i.hom = (pullback q).map d.hom ≫
      globalSectionsSmul ((pullback q).obj N) a := by
  obtain ⟨a,h,_⟩ := existsUnique_globalSectionsSmul_eq ((pullback q).obj N)
    ((pullback q).map d.inv ≫ i.hom)
  refine ⟨a,?_⟩
  rw [h,← Category.assoc,← Functor.map_comp,d.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]

theorem frame_ratio (d : M ≅ N) (f : LineFrame M U) (g : LineFrame N U) :
    ∃ c : Γ(X,U), d.hom.app U f.section₀ = c • g.section₀ := by
  obtain ⟨a,h⟩ := g.at_self.2 (d.hom.app U f.section₀)
  exact ⟨a,h.symm⟩

def at_point (p : SpecOf K ⟶ Y) : Γ(Y,⊤) →+* K :=
  evalTrait p p.preimage_top.ge

theorem Along.of_global {a : Γ(Y,⊤)} {c : Γ(X,U)}
    (k : i.hom = (pullback q).map d.hom ≫ globalSectionsSmul ((pullback q).obj N) a)
    (e : d.hom.app U f.section₀ = c • g.section₀)
    (h : ⊤ ≤ (p ≫ q) ⁻¹ᵁ U) :
    Along q p i f g (at_point p a * evalTrait (p ≫ q) h c) := by
  let v : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U) := h
  refine ⟨v,Y.presheaf.map (q ⁻¹ᵁ U).leTop.op a * q.app U c,?_,?_⟩
  · rw [k]
    change Y.presheaf.map (q ⁻¹ᵁ U).leTop.op a • (((pullback q).map d.hom).app _
      (q.pullbackSections M U f.section₀)) = _
    rw [q.pullbackSections_naturality,e,LinearMap.map_smulₛₗ,mul_smul]
  · rw [map_mul,trait_restrict p p.preimage_top.ge v,trait_comp p q h v]
    rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
