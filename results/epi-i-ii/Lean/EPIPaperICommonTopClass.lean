import EPIPaperICommonTopEquivalence

/-! Compute the Picard class of the top line and its vanishing twist, with the exponents as natural numbers. -/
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

theorem sym_class (M : InvertibleSheaf X) (n : ℕ) : mk (symLine M n) = mk M ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact LineBundleClass.mk_eq_one_iff.mpr ⟨power_zero M.obj⟩
  | succ n ih =>
    rw [pow_succ,← ih,← LineBundleClass.mk_tensorObj]
    have := power_isIso M n
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(asIso (actual_native_symmetric_line_sheaf_mul (𝟙 M.obj) n)).symm⟩

theorem jet_class (c : I.IsEffectiveCartier) (M L : InvertibleSheaf X) (m r : ℕ) :
    mk (withMark M L m c r) = mk M ^ m * mk L * mk c.toInvertibleSheaf ^ r := by
  rw [withMark,topLine,LineBundleClass.mk_tensorObj,LineBundleClass.mk_tensorObj,
    sym_class,LineBundleClass.mk_toInvertibleSheaf_pow]

variable [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    [ConnectedSpace X]

variable (K) in
theorem class_pow (L : LineBundleClass X) (n : ℕ) :
    LineBundleClass.eulerDegree K (L^n) = n * LineBundleClass.eulerDegree K L := by
  induction n with
  | zero => rw [pow_zero,LineBundleClass.eulerDegree_one,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,LineBundleClass.eulerDegree_mul_of_smooth,ih,Nat.cast_succ,add_mul,one_mul]

variable (K) in
theorem jet_degree (c : I.IsEffectiveCartier) (M L : InvertibleSheaf X) (m r : ℕ) :
    (withMark M L m c r).eulerDegree K =
    m*M.eulerDegree K + L.eulerDegree K + r*c.toInvertibleSheaf.eulerDegree K := by
  rw [← LineBundleClass.eulerDegree_mk,jet_class,
    LineBundleClass.eulerDegree_mul_of_smooth,LineBundleClass.eulerDegree_mul_of_smooth,
    class_pow,class_pow]
  rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
