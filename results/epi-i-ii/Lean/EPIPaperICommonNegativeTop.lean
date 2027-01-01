import EPIPaperICommonGermUniformProposition

/-! A negative degree on the twisted quotient forces every section read out at the top to vanish. -/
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

theorem negative_zero (L : InvertibleSheaf X) (h : L.eulerDegree K < 0) :
    Subsingleton Γ(L.obj,⊤) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  by_contra u
  obtain ⟨J,f,e⟩ := L.exists_isEffectiveCartier_of_ne_zero x u
  have k := f.eulerDegree_inv_mk_toInvertibleSheaf_of_smooth K J default
  rw [e,inv_inv,LineBundleClass.eulerDegree_mk] at k
  exact h.not_ge (k.symm ▸ Int.natCast_nonneg _)

theorem jets_negative (a₀ : (ShortComplex.mk j π z).ShortExact) (c : I.IsEffectiveCartier)
    (h : m*M.eulerDegree K + L.eulerDegree K + r*c.toInvertibleSheaf.eulerDegree K < 0) :
    Subsingleton (lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r) := by
  have := negative_zero _ ((jet_degree K c M L m r).trans_lt h)
  exact (jetsEquiv (M:=M) a₀ K L m c r).surjective.subsingleton

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
