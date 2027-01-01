import EPIPaperIScalarCoincidentLines

/-! Copy the scalar germ of a global section to all the isomorphic monomial lines. This is a global gluing assertion. -/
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


theorem same_section (i k : Fin (m+1)) (x : Γ((scalarLine P M L m i.val).obj,⊤)) :
    ∃ y : Γ((scalarLine P M L m k.val).obj,⊤), ∀ B : Coincident P L,
      (B.basis j k).read y = (B.basis j i).read x := by
  let v (A : Coincident P L) :=
    (A.basis j i).read x • (A.basis j k).section₀
  have a := basis_glue _ (equal_cover P L) (scalarLine P M L m k.val).obj v
    (fun A B f => by
      obtain ⟨r,h⟩ := same_change j B A f m
      exact copy_piece (h i) (h k) x)
  obtain ⟨y,h,_⟩ := a
  exact ⟨y,fun B => ((B.basis j k).read_eq y _).mpr (h B)⟩

def LineAtlas.aligned (j : P.obj ≅ M.obj) : LineAtlas K I P M L :=
  {c with d := c.p.via j}

theorem LineAtlas.copy (i k : Fin (m+1)) (x : Γ((scalarLine P M L m i.val).obj,⊤)) :
    ∃ y, (c.aligned j).read k y = (c.aligned j).read i x := by
  obtain ⟨y,h⟩ := same_section j i k x
  exact ⟨y,congrArg (c.t.taylor c.b) (h ⟨c.domain,c.p,c.l⟩)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
