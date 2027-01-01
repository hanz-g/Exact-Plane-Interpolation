import EPIPaperICommonLineStep

/-! The line calculation on a smooth proper connected curve. No choice of a divisor presentation is needed. -/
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
open TauCeti.AlgebraicGeometry (LineBundleClass)
variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [ConnectedSpace X]

variable (K) in
theorem degree_add (M L : InvertibleSheaf X) :
    (M.tensorProduct L).eulerDegree K = M.eulerDegree K + L.eulerDegree K :=
  LineBundleClass.eulerDegree_mul_of_smooth K (.mk M) (.mk L)

theorem line_value (e : eulerCharBelow K X (𝟙_ X.Modules) 2 = a) (L : InvertibleSheaf X) :
    Value K L.obj 2 (L.eulerDegree K + a) := by
  refine ⟨finiteDimensional_cohomology_of_smooth_of_connected K L.obj,
    subsingleton_cohomology_of_two_le_of_smooth_of_connected (k:=K) L.obj, ?_⟩
  rw [InvertibleSheaf.eulerDegree_eq_sub_unit K L]
  change eulerCharBelow K X L.obj 2 =
    eulerCharBelow K X L.obj 2 - eulerCharBelow K X (𝟙_ X.Modules) 2 + a
  rw [e, sub_add_cancel]

theorem powers_value (e : eulerCharBelow K X (𝟙_ X.Modules) 2 = a)
    (M L : InvertibleSheaf X) (n : ℕ) :
    Value K (symPow M.obj n ⊗ L.obj) 2 (n*M.eulerDegree K+L.eulerDegree K+a) := by
  induction n generalizing L with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_add]
    exact same_euler ((power_zero M.obj ▷ᵢ L.obj) ≪≫ λ_ L.obj).symm (line_value e L)
  | succ n ih =>
    have := power_isIso M n
    let g := asIso (actual_native_symmetric_line_sheaf_mul (𝟙 M.obj) n)
    have h := ih (M.tensorProduct L)
    rw [degree_add] at h
    rw [Nat.cast_succ]
    rw [add_mul,one_mul,add_assoc _ _ (L.eulerDegree K)]
    exact same_euler ((symPow M.obj n ◁ᵢ M.tensorProductObjIso L) ≪≫ (α_ (symPow M.obj n) M.obj L.obj).symm ≪≫ (g ▷ᵢ L.obj)) h

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
