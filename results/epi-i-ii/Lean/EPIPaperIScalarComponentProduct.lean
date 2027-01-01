import EPIPaperIScalarTwoComponentComparison

/-! The two comparisons may use different neighbourhoods at either end. Intersect only at the point at which a product is required. -/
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



theorem Along.full (h : Along q p i f g r) : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ U) := by
  obtain ⟨t,_⟩ := h
  exact t

theorem Along.pair {f' : LineFrame F V} {g' : LineFrame G V} {s : K}
    {j : (pullback q).obj F ≅ (pullback q).obj G}
    (h : Along q p i f g r) (k : Along q p j f' g' s) :
    let l : U ⊓ V ⟶ U := homOfLE inf_le_left
    let t : U ⊓ V ⟶ V := homOfLE inf_le_right
    Along q p (tensor_comparison i j)
      (together (f.restrict l) (f'.restrict t)) (together (g.restrict l) (g'.restrict t)) (r*s) := by
  intro l t
  have w : ⊤ ≤ p ⁻¹ᵁ (q ⁻¹ᵁ (U ⊓ V)) := fun _ x => ⟨h.full x,k.full x⟩
  exact (h.restrict l w).tensor (k.restrict t w)

theorem TwoEnds.Read.mul (h : D.Read M N a b) (k : D.Read F G a' b') :
    D.Read (M ⊗ F) (N ⊗ G) (a*a') (b*b') := by
  obtain ⟨i,j,m⟩ := h
  obtain ⟨u,v,n⟩ := k
  refine ⟨tensor_comparison i u,tensor_comparison j v,fun l => ?_⟩
  obtain ⟨_,_,_,r,t⟩ := m l
  obtain ⟨_,_,_,s,w⟩ := n l
  exact ⟨_,_,_,r.pair s,t.pair w⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
