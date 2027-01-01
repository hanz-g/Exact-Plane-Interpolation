import EPIPaperIScalarCentredOnComponent

/-! Two points in one affine chart have a common principal neighbourhood inside any given open containing them. -/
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

variable {X Y Z : Scheme.{u}} {U V : X.Opens}



private theorem exclusive_sum {x : X} {f g : Γ(X,U)}
    (hx : x ∈ X.basicOpen f) (hg : x ∉ X.basicOpen g) : x ∈ X.basicOpen (f+g) := by
  have h : x ∈ X.basicOpen ((f+g)+(-1)*g) := by simpa using hx
  rcases X.basicOpen_add_le (f+g) ((-1)*g) h with t|t
  · exact t
  rw [X.basicOpen_mul] at t
  exact (hg t.2).elim

theorem inside_pair (a : IsAffineOpen U) {x y : X}
    (xU : x ∈ U) (yU : y ∈ U) (xV : x ∈ V) (yV : y ∈ V) :
    ∃ T : X.Opens, IsAffineOpen T ∧ T ≤ V ∧ x ∈ T ∧ y ∈ T := by
  obtain ⟨f,lf,xf⟩ := a.exists_basicOpen_le (⟨x,xV⟩ : V) xU
  obtain ⟨g,lg,yg⟩ := a.exists_basicOpen_le (⟨y,yV⟩ : V) yU
  by_cases yf : y ∈ X.basicOpen f
  · exact ⟨_,a.basicOpen f,lf,xf,yf⟩
  by_cases xg : x ∈ X.basicOpen g
  · exact ⟨_,a.basicOpen g,lg,xg,yg⟩
  refine ⟨_,a.basicOpen (f+g),(X.basicOpen_add_le f g).trans (sup_le lf lg),
    exclusive_sum xf xg,?_⟩
  rw [add_comm]
  exact exclusive_sum yg yf

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
