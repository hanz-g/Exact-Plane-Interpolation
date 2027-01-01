import EPIPaperICommonTopIdeal

/-! Bundle structure on the exact sheaf used by the top coefficient map, with no change of its sections. -/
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


open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible isInvertible_tensorObj)

theorem single_line (M : InvertibleSheaf X) (n : ℕ) : isInvertible X (symPow M.obj n) := by
  induction n with
  | zero =>
    exact (isInvertible X).prop_of_iso (power_zero M.obj).symm
      (𝟙_ (InvertibleSheaf X)).property
  | succ n h =>
    have := power_isIso M n
    let e := asIso (actual_native_symmetric_line_sheaf_mul (𝟙 M.obj) n)
    have := M.property
    exact (isInvertible X).prop_of_iso e (isInvertible_tensorObj _ _)

def symLine (M : InvertibleSheaf X) (n : ℕ) : InvertibleSheaf X :=
  ⟨symPow M.obj n,single_line M n⟩

abbrev topLine (M L : InvertibleSheaf X) (n : ℕ) : InvertibleSheaf X :=
  symLine M n ⊗ L

abbrev withMark (M L : InvertibleSheaf X) (n : ℕ) (c : I.IsEffectiveCartier) (r : ℕ) :
    InvertibleSheaf X := topLine M L n ⊗ (TauCeti.isEffectiveCartier_pow c r).toInvertibleSheaf

theorem marked_obj (M L : InvertibleSheaf X) (n : ℕ) (c : I.IsEffectiveCartier) (r : ℕ) :
    (withMark M L n c r).obj = (symPow M.obj n ⊗ L.obj) ⊗ (I^r).sheaf := rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
