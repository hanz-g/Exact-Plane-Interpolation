import EPIPaperIScalarThroughPoint

/-! Use one basis of the cubic system in all charts. Taylor expansion and evaluation in another local frame use precisely the same three coefficients. -/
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

theorem cubic_basis_expand {W : Type*} [AddCommMonoid W] [Module K W]
    (g : Γ(H.obj,⊤) →ₗ[K] W) (z : Γ(H.obj,⊤)) :
    g z = v.repr z 0 • g (v 0) + v.repr z 1 • g (v 1) + v.repr z 2 • g (v 2) := by
  conv_lhs => rw [← v.sum_repr z, map_sum, Fin.sum_univ_three]
  simp only [_root_.map_smul]

def LineFrame.fibre (f : LineFrame H.obj U) (ρ : Γ(X,U) →ₐ[K] S) :
    Γ(H.obj,⊤) →ₗ[K] S :=
  ρ.toLinearMap.comp (readScaled K f 1)

theorem LineFrame.fibre_apply (f : LineFrame H.obj U) (ρ : Γ(X,U) →ₐ[K] S) (s : Γ(H.obj,⊤)) :
    f.fibre ρ s = ρ (f.read s) := by
  change ρ (1 * f.read s) = _
  rw [one_mul]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
