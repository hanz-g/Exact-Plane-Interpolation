import EPIPaperICommonEulerMiddle

/-! The extension need not split. Sum the line Euler characteristics along the symmetric filtration. -/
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
open Finset
variable {M L : InvertibleSheaf X} {j : 𝟙_ X.Modules ⟶ V} {π : V ⟶ M.obj}
    {z : j ≫ π = 0} [V.IsQuasicoherent] {x : ℤ}

def power_zero (V : X.Modules) : symPow V 0 ≅ 𝟙_ X.Modules :=
  (SheafOfModules.symmetricPowerZeroIso X.sheaf).app V

theorem graded_value (a₀ : (ShortComplex.mk j π z).ShortExact) (L : InvertibleSheaf X)
    (f : ℕ → ℤ) (h : ∀ m, Value K (symPow M.obj m ⊗ L.obj) 2 (f m)) (n : ℕ) :
    Value K (symPow V n ⊗ L.obj) 2 (∑ i ∈ range (n+1), f i) := by
  induction n with
  | zero =>
    rw [zero_add,sum_range_one]
    exact same_euler ((power_zero M.obj ≪≫ (power_zero V).symm) ▷ᵢ L.obj) (h 0)
  | succ n ih =>
    obtain ⟨u,t⟩ := sheaf_exact a₀ L n
    rw [sum_range_succ]
    exact middle t (same_euler ((ρ_ (symPow V n)).symm ▷ᵢ L.obj) ih) (h (n+1))

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
