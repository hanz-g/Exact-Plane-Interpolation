import EPIPaperICommonLatticeTraceDegree

/-! Dimension and finiteness for the jet-constrained top quotient on any smooth proper pointed curve in the high-degree range. -/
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

theorem finite_lineJets (a₀ : (ShortComplex.mk j π z).ShortExact) (K : Type u) [Field K]
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (L : InvertibleSheaf X) (m : ℕ) (c : I.IsEffectiveCartier) (r : ℕ) :
    Module.Finite K (lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r) := by
  have := finiteDimensional_cohomology_of_smooth_of_connected K (withMark M L m c r).obj 0
  have := Module.Finite.equiv (cohomologyZeroBaseLinearEquiv K X (withMark M L m c r).obj)
  exact Module.Finite.equiv (jetsEquiv (M:=M) a₀ K L m c r)

theorem lineJets_rank (a₀ : (ShortComplex.mk j π z).ShortExact) (c : I.IsEffectiveCartier)
    (b : s ≫ X ↘ Spec (.of K) = 𝟙 _) (h : HasGenus (X ↘ Spec (.of K)) g)
    (L : InvertibleSheaf X) (m r : ℕ) {d : ℤ}
    (e : m*M.eulerDegree K + L.eulerDegree K + r*c.toInvertibleSheaf.eulerDegree K = d)
    (p : 2*(g:ℤ)-2 < d) :
    (Module.finrank K (lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r) : ℤ) = d+1-g := by
  rw [jets_rank (M:=M) a₀ K L m c r]
  exact line_rank b h _ ((jet_degree K c M L m r).trans e) p

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
