import EPIPaperIScalarComponentProduct

/-! If two ambient line bundles are isomorphic then the relative component multiplier is the same at both ends. -/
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



theorem TwoEnds.Read.shared [isInvertible X N]
    (h : D.Read M N a b) (e : M ≅ N) :
    ∃ x y : K, ∀ l, ∃ c : K, a l = x*c ∧ b l = y*c := by
  obtain ⟨i,j,m⟩ := h
  obtain ⟨x,hx⟩ := component_scalar e i
  obtain ⟨y,hy⟩ := component_scalar e j
  refine ⟨at_point (D.first false) x, at_point (D.second false) y, fun l => ?_⟩
  obtain ⟨U,f,g,r,s⟩ := m l
  obtain ⟨c,t⟩ := frame_ratio e f g
  have u : ⊤ ≤ (D.first l ≫ D.left) ⁻¹ᵁ U := r.full
  have v : ⊤ ≤ (D.second l ≫ D.right) ⁻¹ᵁ U := s.full
  have z := r.unique (Along.of_global e hx t u)
  have w := s.unique (Along.of_global e hy t v)
  rw [D.scalarL x l] at z
  rw [D.scalarR y l] at w
  have same : evalTrait (D.first l ≫ D.left) u c =
      evalTrait (D.second l ≫ D.right) v c := by
    have w := D.meet l
    generalize D.first l ≫ D.left = p at u w ⊢
    subst p
    rfl
  rw [same] at z
  exact ⟨_,z,w⟩

theorem TwoEnds.Read.trivial [isInvertible X N]
    (h : D.Read M N a b) (e : M ≅ N) :
    ∃ k : Kˣ, ∀ l, a l = k.val * b l := by
  obtain ⟨x,y,t⟩ := h.shared e
  obtain ⟨_,u,v⟩ := t false
  have p := (h.nonzero false).1
  have q := (h.nonzero false).2
  rw [u] at p
  rw [v] at q
  have nx := left_ne_zero_of_mul p
  have ny := left_ne_zero_of_mul q
  refine ⟨Units.mk0 (x/y) (div_ne_zero nx ny), fun l => ?_⟩
  obtain ⟨z,i,j⟩ := t l
  change a l = (x/y) * b l
  rw [i,j,← mul_assoc,div_mul_cancel₀ _ ny]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
