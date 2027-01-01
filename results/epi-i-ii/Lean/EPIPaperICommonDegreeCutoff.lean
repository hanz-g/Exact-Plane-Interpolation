import EPIPaperICommonNegativeFlag

/-! Rectangular detection bound. For a quotient line of nonnegative degree, the largest graded degree is attained at the last index. -/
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
variable [V.IsQuasicoherent]

theorem negative_flag (a₀ : (ShortComplex.mk j π z).ShortExact)
    (c : I.IsEffectiveCartier) (d : Monotone u₀)
    (p : ∀ a ≤ m, a*M.eulerDegree K + L.eulerDegree K +
      u₀ a*c.toInvertibleSheaf.eulerDegree K < 0) :
    sections K j π I u₀ m L.obj = ⊥ :=
  empty_flag a₀ d fun a u => jets_negative a₀ c (p a u)

theorem constant_flag (a₀ : (ShortComplex.mk j π z).ShortExact)
    (c : I.IsEffectiveCartier) (d : c.toInvertibleSheaf.eulerDegree K = -1)
    (l : 0 ≤ M.eulerDegree K)
    (p : m*M.eulerDegree K + L.eulerDegree K < r) :
    sections K j π I (fun _ => r) m L.obj = ⊥ := by
  apply negative_flag (M:=M) a₀ c monotone_const
  intro a h
  have k := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) l
  rw [d,mul_neg_one]
  omega

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
