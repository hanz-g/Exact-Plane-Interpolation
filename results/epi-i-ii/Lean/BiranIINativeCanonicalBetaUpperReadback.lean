import BiranIINativeCanonicalBetaJetComparison

/-! The actual upper-degree H⁰ equivalence depends only on the named
original B and L, ordered coordinates and the chosen field rB. Project it
from the already strict canonical beta certificate without repeating
b,w witness alignment. Useful for actual central Γ dimension. -/
namespace BiranII.NativeCanonicalBetaUpperReadback
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open BiranII.NativeCanonicalBetaJetComparison
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v

def NativeCanonicalUpperJetSections
    (k : Type u) [Field k] {X : Scheme.{u}} (rB : X ⟶ Spec (CommRingCat.of k))
    (L : X.Modules) {ι : Type v} (s : Finset ι)
    (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) : Prop :=
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨rB⟩
    Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker
      (BiranII.atSites (fun a : s => n a.val) (fun a : s => coords a.val) (d+1)))

theorem actual_native_canonical_beta_upper_readback
    (k : Type u) [Field k] {X E : Scheme.{u}} (rB : X ⟶ Spec (CommRingCat.of k))
    (p : X ⟶ E) (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
    (H : X.IdealSheafData) (L : X.Modules)
    {ι : Type v} (s : Finset ι) (coords : ι → k × k) (n : ι → ℕ) (d : ℕ) (P : Prop)
    (hBeta : CanonicalBetaJetComparison k rB p w H L s coords n d P) :
    NativeCanonicalUpperJetSections k rB L s coords n d := by
  unfold CanonicalBetaJetComparison at hBeta
  exact hBeta.2.2.1
end
end BiranII.NativeCanonicalBetaUpperReadback
