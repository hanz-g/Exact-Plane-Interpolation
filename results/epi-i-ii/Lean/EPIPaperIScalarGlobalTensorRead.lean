import EPIPaperIScalarLowSuffices
import EPIEllipticTateLineRectify

/-! Tensor two arbitrary line bundles in the fixed chart at the common mark. Compatibility is proved on the full basis of opens trivializing both. -/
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

open EPI.Elliptic.ProductTest EPI.Elliptic.TateLine
open scoped Pointwise
variable {i j x d N : ℕ} {S : Type*} [Field S] [Algebra K S]
open EPI.Elliptic.MarkedChart
variable {H J : InvertibleSheaf X}

theorem tensor_global (r : Γ(H.obj,⊤)) (s : Γ(J.obj,⊤)) :
    ∃ t : Γ((H.tensorProduct J).obj,⊤), ∀ A : Coincident H J,
      (A.p.mulLine A.l).read t = A.p.read r * A.l.read s := by
  let v (A : Coincident H J) :=
    (A.p.read r * A.l.read s) • (A.p.mulLine A.l).section₀
  have w := basis_glue _ (equal_cover H J) (H.tensorProduct J).obj v
    (fun A B f => by
      obtain ⟨p,h⟩ := transitions B.p A.p f
      obtain ⟨q,k⟩ := transitions B.l A.l f
      exact product_piece h k (h.prodLine k) r s)
  obtain ⟨z,g,_⟩ := w
  exact ⟨z,fun B => ((B.p.mulLine B.l).read_eq z _).mpr (g B)⟩

theorem LineAtlas.tensor_read (g : LineFrame H.obj c.domain) (f : LineFrame J.obj c.domain) :
    LinearMap.range (c.expand g) * LinearMap.range (c.expand f) ≤
      LinearMap.range (c.expand (g.mulLine f)) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨r,rfl⟩ _ ⟨s,rfl⟩
  obtain ⟨z,h⟩ := tensor_global (H:=H) (J:=J) r s
  exact ⟨z,(congrArg (c.t.taylor c.b) (h ⟨_,g,f⟩)).trans (_root_.map_mul _ _ _)⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
