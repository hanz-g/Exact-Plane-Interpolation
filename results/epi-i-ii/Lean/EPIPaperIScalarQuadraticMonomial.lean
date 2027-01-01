import EPIPaperIScalarTripleFrames

/-! A quadratic pencil multiplies each scalar line into the next degree-two shift. The global section is obtained on the basis of simultaneous frames. -/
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
open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j : ℕ}

def quadraticLine (P M : InvertibleSheaf X) (j : ℕ) :=
  (powerLine P (2-j)).tensorProduct (powerLine M j)

def quadraticBasis (p : LineFrame P.obj U) (d : LineFrame M.obj U) (j : ℕ) :
    LineFrame (quadraticLine P M j).obj U :=
  (p.powLine (2-j)).mulLine (d.powLine j)

def TripleFrame.res (A : TripleFrame P M L) (m i : ℕ) := scalarBasis A.p A.d A.l m i
def TripleFrame.quad (A : TripleFrame P M L) (j : ℕ) := quadraticBasis A.p A.d j

theorem multiply_global (hi : i ≤ m) (hj : j ≤ 2)
    (x : Γ((quadraticLine P M j).obj,⊤)) (y : Γ((scalarLine P M L m i).obj,⊤)) :
    ∃ z : Γ((scalarLine P M L (m+2) (i+j)).obj,⊤), ∀ A : TripleFrame P M L,
      (A.res (m+2) (i+j)).read z = (A.quad j).read x * (A.res m i).read y := by
  let v (A : TripleFrame P M L) :=
    ((A.quad j).read x * (A.res m i).read y) • (A.res (m+2) (i+j)).section₀
  have a := basis_glue _ (triple_cover P M L) (scalarLine P M L (m+2) (i+j)).obj v
    (fun A B f => by
      obtain ⟨p,h⟩ := transitions B.p A.p f
      obtain ⟨q,k⟩ := transitions B.d A.d f
      obtain ⟨r,l⟩ := transitions B.l A.l f
      have t := scalar_basis_change h k l (m+2) (i+j)
      rw [show m+2-(i+j) = (m-i)+(2-j) by omega,pow_add,pow_add] at t
      refine product_piece (g:=B.res (m+2) (i+j)) (g':=A.res (m+2) (i+j))
        ((h.power (2-j)).prodLine (k.power j))
        (scalar_basis_change h k l m i) ?_ x y
      rw [show p^(2-j)*q^j*(p^(m-i)*q^i*r) =
        p^(m-i)*p^(2-j)*(q^i*q^j)*r by ring]
      exact t)
  obtain ⟨z,h,_⟩ := a
  exact ⟨z,fun B => ((B.res (m+2) (i+j)).read_eq z _).mpr (h B)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
