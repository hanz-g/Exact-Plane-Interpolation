import EPIPaperICommonGermRealRanks

/-! The subspace of quotient-line sections vanishing along the indicated power of the crossing ideal. -/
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
  [V.IsQuasicoherent] {I : X.IdealSheafData} {u₀ : ℕ → ℕ}
attribute [local instance] openAlgebra


variable (K j π I)

def lineJets (L : InvertibleSheaf X) (m r : ℕ) : Submodule K Γ(symPow M.obj m ⊗ L.obj,⊤) where
  carrier := {x | ∀ B : Chart j π L.obj,
    readTop K B.good.projects.choose B.affine B.twist m x ∈
      I.ideal ⟨B.domain,B.affine⟩ ^ r}
  zero_mem' := by intro B; rw [map_zero]; exact Ideal.zero_mem _
  add_mem' := by
    intro x y hx hy B
    rw [map_add]
    exact Ideal.add_mem _ (hx B) (hy B)
  smul_mem' := by
    intro v x hx B
    rw [_root_.map_smul]
    exact Ideal.mul_mem_left _ (algebraMap K Γ(X,B.domain) v) (hx B)

variable {j π I}

include z in
theorem highest_mem (x : sections K j π I u₀ m L.obj) :
    highest K j π I u₀ m L.obj x ∈ lineJets (K:=K) (j:=j) (π:=π) (I:=I) L m (u₀ m) := by
  intro B
  change topRead B.affine B.good.projects.choose B.twist
    ((project π m L.obj).app ⊤ x.val) ∈ _
  rw [read_project (M:=M) (z:=z) B _ B.good.projects.choose_spec]
  exact x.property B.domain B.affine (unitFrame _) B.pair B.good B.twist (Fin.last m)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
