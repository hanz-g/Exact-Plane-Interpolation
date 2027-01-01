import EPIPaperICommonSymmetricSaturatedUnadapted
import EPIPaperIActualNativePredecessorPoleEnvelope
import EPIPaperICommonTopLine
import EPIPaperICommonLineDetection

/-! The native binary form is homogeneous substitution in the same frame, with the affine coordinate equal to one -/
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
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra


theorem native_as_form (s : Γ(symPow V m ⊗ T,⊤)) (l' : LineFrame T U) :
    actualNativeFormalBinary τ hQ h b l' m s =
      form (Polynomial.C.comp (τ.read hQ)) 1 Polynomial.X (coords h b l' s) := by
  change (∑ i : Fin (m+1), Polynomial.monomial i.val (τ.read hQ (coords h b l' s i))) = _
  simp only [form,RingHom.comp_apply,one_pow,mul_one,Polynomial.C_mul_X_pow_eq_monomial]

theorem native_at_slope (s : Γ(symPow V m ⊗ L.obj,⊤)) (r : Γ(X,U)) :
    Polynomial.eval (τ.read hQ r) (actualNativeFormalBinary τ hQ h b l m s) =
      τ.read hQ (form (.id _) 1 r (coords h b l s)) := by
  rw [native_as_form,← slope_map_form]
  simp only [form,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_X,RingHom.comp_apply,Polynomial.eval_C]

theorem native_injective [IsIntegral X] [QuasiSeparatedSpace X]
    (a : (ShortComplex.mk j q z).ShortExact) (m : ℕ) :
    Function.Injective (actualNativeFormalBinary τ hQ h b l m) := by
  intro s t r
  apply saturated_detects a L m U.leTop ⟨⟨_,hQ⟩⟩
  apply (localForm h b l m).symm.injective
  funext i
  apply τ.injective hQ
  have w := congrArg (fun p : Binary K => p.coeff i.val) r
  rw [actual_native_formal_binary_coeff τ hQ h b l m s i,
    actual_native_formal_binary_coeff τ hQ h b l m t i] at w
  exact w

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
