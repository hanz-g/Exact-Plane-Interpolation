import EPIPaperIScalarReadAlongComponent

/-! A local comparison has a unique scalar and restricting the two frames does not change it. -/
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



theorem Along.unique {s : K} (h : Along q p i f g r) (e : Along q p i f g s) : r = s := by
  obtain ⟨u,a,t,rfl⟩ := h
  obtain ⟨_,b,d,rfl⟩ := e
  have z : a = b := (g.onPreimage q).at_self.1 (t.symm.trans d)
  rw [z]

theorem Along.restrict (h : Along q p i f g r) (j : V ⟶ U)
    (v : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ V)) :
    Along q p i (f.restrict j) (g.restrict j) r := by
  obtain ⟨u,a,t,rfl⟩ := h
  let k := (Opens.map q.base).map j
  refine ⟨v, Y.presheaf.map k.op a,?_,trait_restrict p u v k a⟩
  unfold LineFrame.restrict
  dsimp only
  rw [← q.pullbackSections_restrict,← q.pullbackSections_restrict,Hom.naturality_apply,t,
    Scheme.Modules.map_smul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
