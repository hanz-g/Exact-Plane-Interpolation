import EPIPaperIScalarComponentAutomorphism

/-! Line comparisons at two labelled points. At each point the two component isomorphisms are tested in the same pair of ambient frames. -/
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



structure TwoEnds (K : Type u) [Field K] (X Y Z : Scheme.{u}) where
  left : Y ⟶ X
  right : Z ⟶ X
  first : Bool → (SpecOf K ⟶ Y)
  second : Bool → (SpecOf K ⟶ Z)
  meet : ∀ b, first b ≫ left = second b ≫ right
  scalarL : ∀ a : Γ(Y,⊤), ∀ b, at_point (first b) a = at_point (first false) a
  scalarR : ∀ a : Γ(Z,⊤), ∀ b, at_point (second b) a = at_point (second false) a

def TwoEnds.Read (D : TwoEnds K X Y Z) (M N : X.Modules) (a b : Bool → K) : Prop :=
  ∃ (i : (pullback D.left).obj M ≅ (pullback D.left).obj N)
    (j : (pullback D.right).obj M ≅ (pullback D.right).obj N),
    ∀ l : Bool, ∃ (U : X.Opens) (s : LineFrame M U) (t : LineFrame N U),
      Along D.left (D.first l) i s t (a l) ∧ Along D.right (D.second l) j s t (b l)

variable {D : TwoEnds K X Y Z} {a b : Bool → K}

theorem TwoEnds.Read.nonzero (h : D.Read M N a b) (l : Bool) : a l ≠ 0 ∧ b l ≠ 0 := by
  obtain ⟨_,_,z⟩ := h
  obtain ⟨_,_,_,m,n⟩ := z l
  exact ⟨m.ne_zero,n.ne_zero⟩

theorem TwoEnds.Read.symm (h : D.Read M N a b) : D.Read N M a⁻¹ b⁻¹ := by
  obtain ⟨i,j,z⟩ := h
  refine ⟨i.symm,j.symm,fun l => ?_⟩
  obtain ⟨U,s,t,m,n⟩ := z l
  exact ⟨U,t,s,m.symm,n.symm⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
