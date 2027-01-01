import EPIPaperICommonSymmetricSaturatedTwist
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section

/-! The rational mark of a smooth curve is Cartier. Its actual ideal cancels the allowed simple pole -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra


theorem rational_cartier [IsSeparated (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (p : RationalSection K I) : I.IsEffectiveCartier := by
  have := p.x.isClosedImmersion_of_comp_eq_id p.base
  rw [p.cut]
  exact Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id p.x p.base ⊤ (Set.subset_univ _)

abbrev withPole (c : I.IsEffectiveCartier) := c.toInvertibleSheaf.dual

def dropPole (c : I.IsEffectiveCartier) (L : InvertibleSheaf X) :
    ((withPole c).obj ⊗ L.obj) ⊗ I.sheaf ≅ L.obj :=
  ((β_ _ _) ▷ᵢ I.sheaf) ≪≫ (α_ L.obj _ _) ≪≫
    (L.obj ◁ᵢ ((β_ _ _) ≪≫ c.toInvertibleSheaf.evaluationDualIso)) ≪≫ (ρ_ L.obj)

theorem pole_vanishing (c : I.IsEffectiveCartier) {j : (withPole c).obj ⟶ V}
    (h : weighted j q I₀ u₀ m L.obj = ⊥) :
    weighted j q I₀ u₀ m (((withPole c).obj ⊗ L.obj) ⊗ I.sheaf) = ⊥ :=
  weighted_twist_bot (dropPole c L) h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
