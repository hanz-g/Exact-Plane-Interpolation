import EPIPaperIScalarEqualTransitions

/-! When the two degree-one lines are isomorphic, their local frames can be chosen simultaneously on a basis. All tensor monomials then have the same transition functions. -/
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
variable {X : Scheme.{u}} {m : ℕ} {M L P : InvertibleSheaf X}
    {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {I : X.IdealSheafData} (c : LineAtlas K I P M L)
attribute [local instance] openAlgebra

variable {U : X.Opens} {T : X.Modules} {r : ℕ}

variable {O : X.Opens} {V : X.Modules}
    {b : LineFrame T U} {b' : LineFrame T O} {e : LineFrame V U} {e' : LineFrame V O}
    {f : O ⟶ U} {a : Γ(X,O)}
variable (j : P.obj ≅ M.obj)


structure Coincident (P L : InvertibleSheaf X) where
  domain : X.Opens
  p : LineFrame P.obj domain
  l : LineFrame L.obj domain

theorem equal_cover (P L : InvertibleSheaf X) :
    Opens.IsBasis (Set.range (Coincident.domain (P:=P) (L:=L))) := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hx => ?_
  obtain ⟨A,a,⟨p⟩⟩ := line_around P x
  obtain ⟨O,_,o,i,⟨l⟩⟩ := line_affine L (show x ∈ A ⊓ U from ⟨a,hx⟩)
  exact ⟨O,⟨⟨O,p.restrict (homOfLE (i.trans inf_le_left)),l⟩,rfl⟩,o,i.trans inf_le_right⟩

def Coincident.basis (B : Coincident P L) (i : Fin (m+1)) :=
  scalarBasis B.p (B.p.via j) B.l m i.val

theorem same_change (B C : Coincident P L) (f : C.domain ⟶ B.domain) (m : ℕ) :
    ∃ a, ∀ i : Fin (m+1), (B.basis j i).transition (C.basis j i) f a := by
  obtain ⟨u,h⟩ := transitions B.p C.p f
  obtain ⟨v,k⟩ := transitions B.l C.l f
  refine ⟨u^m*v,fun i => ?_⟩
  have t := scalar_basis_change h (h.via j) k m i.val
  rw [← pow_add,Nat.sub_add_cancel (show i.val ≤ m from by omega)] at t
  exact t

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
