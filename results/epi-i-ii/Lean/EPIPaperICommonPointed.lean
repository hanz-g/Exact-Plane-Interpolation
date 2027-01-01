import EPIPaperICommonTopClass

/-! A rational section of a smooth proper integral curve cuts a Cartier divisor. Ordinary high-degree Riemann–Roch applies over the original field. -/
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
variable {X : Scheme.{u}} {D V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj} {z : j ≫ π = 0}

variable {K S : Type u} [Field K] [Field S] [Algebra K S] [X.Over (Spec (.of K))]
  {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra

open Hartogs

open TauCeti.AlgebraicGeometry (LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass (mk)
variable {r g : ℕ}
open EPI.Incidence.Coble.CurveEuler (HasGenus)
variable [IsIntegral X] [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    {s : Copies.SpecOf K ⟶ X}

theorem point_cartier (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) :
    s.ker.IsEffectiveCartier := by
  have : IsClosedImmersion (s ≫ X ↘ Spec (.of K)) := b.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  have := IsClosedImmersion.of_comp s (X ↘ Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of K))
  have := TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of K))
  apply s.isEffectiveCartier_ker_of_topologicalKrullDim_eq K (n:=0)
  · exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of K)) (n:=1)
  · rw [Nat.cast_zero]
    exact TauCeti.topologicalKrullDim_eq_zero_of_subsingleton

theorem line_rank (b : s ≫ X ↘ Spec (.of K) = 𝟙 _)
    (h : HasGenus (X ↘ Spec (.of K)) g) (L : InvertibleSheaf X) {d : ℤ}
    (u : L.eulerDegree K = d) (p : 2*(g:ℤ)-2 < d) :
    (Module.finrank K Γ(L.obj,⊤):ℤ) = d+1-g := by
  have : GeometricallyConnected (X ↘ Spec (.of K)) :=
    TauCeti.geometricallyConnected_of_section b
  obtain ⟨f,c⟩ := h
  have e : Module.finrank K (AlgebraicGeometry.Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial X).obj 1) = g := c
  rw [← u,← e] at p ⊢
  rw [← finrank_cohomology_zero_eq_finrank_globalSections]
  exact L.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus_of_smooth p

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
