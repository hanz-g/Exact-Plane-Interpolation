import EPIPaperIScalarPulledFrameProduct

/-! Coordinates of an actual tensor comparison multiply on each marked branch. -/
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
variable {j : (pullback q).obj F ≅ (pullback q).obj G}
    {f' : LineFrame F U} {g' : LineFrame G U} {s : K}



theorem after_inverse {V : X.Opens} (i : M ≅ N) {u : Γ(M,V)} {v : Γ(N,V)}
    {a : Γ(X,V)} (h : u = a • i.inv.app V v) : i.hom.app V u = a • v := by
  have s : i.hom.app V (a • i.inv.app V v) = a • i.hom.app V (i.inv.app V v) :=
    ((sectionsFunctor V).map i.hom).hom.map_smul _ _
  rw [h,s]
  exact congrArg (a • ·) (((sectionsFunctor V).mapIso i).inv_hom_id_apply v)

theorem Along.tensor (h : Along q p i f g r) (k : Along q p j f' g' s) :
    Along q p (tensor_comparison i j) (together f f') (together g g') (r*s) := by
  obtain ⟨u,a,h,rfl⟩ := h
  obtain ⟨_,b,k,rfl⟩ := k
  refine ⟨u,a*b,?_,map_mul _ a b⟩
  let T := Functor.Monoidal.μIso (pullback q) M F
  let W := Functor.Monoidal.μIso (pullback q) N G
  change W.hom.app _ ((i.hom ⊗ₘ j.hom).app _ (T.inv.app _
    (q.pullbackSections (M ⊗ F) U (together f f').section₀))) = _
  apply after_inverse W
  dsimp only [T,W]
  rw [split_tensor,split_tensor,tensor_sections,h,k,_root_.map_smul,tmulRight_smul,mul_smul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
