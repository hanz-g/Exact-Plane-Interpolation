import EPIPaperIEulerMayer
import EPIPaperICommonGermEulerSuffices

/-! For a filtered bundle on a curve, Euler characteristics add and all higher vanishing is preserved. -/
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


open EPI.Incidence.Coble.CurveEuler
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
    {a b : ℤ}

theorem middle {S : ShortComplex X.Modules} (h : S.ShortExact)
    (m : Value K S.X₁ 2 a) (n : Value K S.X₃ 2 b) :
    Value K S.X₂ 2 (a+b) := by
  have := m.finite
  have := n.finite
  have v (i : ℕ) : Module.Finite K (AlgebraicGeometry.Scheme.Modules.Cohomology S.X₂ i) := finite_cohomology_X₂ K X h i
  exact ⟨v,fun i r => TauCeti.AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_X₂
    h i (m.vanish i r) (n.vanish i r),
    (eulerCharBelow_eq_add K h 2 (fun i _ _ => m.finite i) (fun i _ => v i)
      (m.vanish 2 le_rfl)).trans (congrArg₂ (· + ·) m.euler n.euler)⟩

theorem same_euler {M N : X.Modules} (e : M ≅ N) (m : Value K M 2 a) :
    Value K N 2 a :=
  m.change (cohomologyBaseLinearEquivOfIso K e)

theorem euler_le {M : X.Modules} (m : Value K M 2 a) :
    a ≤ (Module.finrank K Γ(M,⊤) : ℤ) := by
  rw [← m.euler,eulerCharBelow_two,finrank_cohomology_zero_eq_finrank_globalSections]
  exact sub_le_self _ (Int.natCast_nonneg _)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
