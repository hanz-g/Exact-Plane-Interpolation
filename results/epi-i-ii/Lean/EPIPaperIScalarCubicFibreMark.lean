import EPIPaperIScalarCubicBasisRead

/-! At an affine point and at infinity, one nonzero scalar and the three evaluations characterize the space of lines through the point. -/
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
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
open Module
open EPI.Elliptic.MarkedCubic
variable {E H J : InvertibleSheaf X}
variable (v : Module.Basis (Fin 3) K Γ(H.obj,⊤))

def MarkValues (m : Mark S) (z x y : S) : Prop :=
  match m with
  | none => z = 0 ∧ x = 0 ∧ y ≠ 0
  | some (a,b) => z ≠ 0 ∧ x = a*z ∧ y = b*z

theorem MarkValues.vanishes_iff {m : Mark S} {z x y : S} (h : MarkValues m z x y)
    (a b d : S) : vanishes m a b d ↔ a*z + b*x + d*y = 0 := by
  cases m with
  | none =>
    obtain ⟨rfl,rfl,g⟩ := h
    simp [vanishes,g]
  | some l =>
    obtain ⟨i,j⟩ := l
    obtain ⟨g,rfl,rfl⟩ := h
    change a + b*i + d*j = 0 ↔ _
    rw [← mul_assoc,← mul_assoc,← add_mul,← add_mul,mul_eq_zero,or_iff_left g]

theorem cubic_fibre_mark (g : Γ(H.obj,⊤) →ₗ[K] S) {m : Mark S}
    (h : MarkValues m (g (v 0)) (g (v 1)) (g (v 2))) (z : Γ(H.obj,⊤)) :
    vanishes m (algebraMap K S (v.repr z 0)) (algebraMap K S (v.repr z 1))
      (algebraMap K S (v.repr z 2)) ↔ g z = 0 := by
  rw [h.vanishes_iff,cubic_basis_expand v g z]
  simp only [Algebra.smul_def]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
