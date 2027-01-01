import EPIPaperICommonTopRange

/-! Exact identification of the target of the top quotient with sections of the marked line bundle. -/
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


def jetsEquiv (a₀ : (ShortComplex.mk j π z).ShortExact) (K : Type u) [Field K]
    [X.Over (Spec (.of K))] (L : InvertibleSheaf X) (m : ℕ)
    (c : I.IsEffectiveCartier) (r : ℕ) :
    Γ((withMark M L m c r).obj,⊤) ≃ₗ[K] lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r := by
  let F := symPow M.obj m ⊗ L.obj
  let f := linear K (includeIdeal F (I^r))
  let N := lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r
  have h (x) : f x ∈ N := top_ideal x
  refine LinearEquiv.ofBijective (f.codRestrict N h) ⟨?_,?_⟩
  · have : Mono (includeIdeal F (I^r)) := Lift.mono_include (topLine M L m) _
    intro x y e
    exact Lift.mono_section (includeIdeal F (I^r)) ⊤ (congrArg Subtype.val e)
  · intro x
    obtain ⟨s,k,_⟩ := top_lift a₀ x
    exact ⟨s,Subtype.ext k⟩

theorem jets_rank (a₀ : (ShortComplex.mk j π z).ShortExact) (K : Type u) [Field K]
    [X.Over (Spec (.of K))] (L : InvertibleSheaf X) (m : ℕ)
    (c : I.IsEffectiveCartier) (r : ℕ) :
    Module.finrank K (lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m r) =
      Module.finrank K Γ((withMark M L m c r).obj,⊤) :=
  (jetsEquiv (M:=M) a₀ K L m c r).finrank_eq.symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
