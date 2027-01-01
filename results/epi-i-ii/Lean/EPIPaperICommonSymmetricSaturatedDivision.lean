import EPIPaperICommonSymmetricSaturatedFactor

/-! Exact comparison of global pole predecessors and division of native binary expansions, in both directions -/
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

variable (e : LineFrame D.obj U) (r : Γ(X,U))
  (k : j.app U e.section₀ = b true - r • b false)


include k in
theorem native_division [IsIntegral X] [QuasiSeparatedSpace X]
    (a : (ShortComplex.mk j q z).ShortExact) (I : X.IdealSheafData)
    (d : Monotone u₀) (m : ℕ) :
    Binary.divide
      ((actualSaturatedWeightedSections (K:=K) j q I u₀ (m+1) L.obj).map
        (actualNativeFormalBinary τ hQ h b l (m+1)))
      (Polynomial.X - Polynomial.C (τ.read hQ r)) =
      (actualSaturatedWeightedSections (K:=K) j q I u₀ m (D.obj ⊗ L.obj)).map
        (actualNativeFormalBinary τ hQ h b (Lift.together e l) m) := by
  ext p
  rw [Binary.mem_divide]
  constructor
  · rintro ⟨s,hs,hs'⟩
    have hp := native_line (z:=z) τ hQ h b l e r k s (show _ ∣ _ from ⟨p,hs'⟩)
    obtain ⟨t,⟨v,w⟩,_⟩ := (saturated_weighted_kernel a L I d s).mp ⟨hp,hs⟩
    refine ⟨t,w,?_⟩
    rw [← v,native_insert τ hQ h b l e r k] at hs'
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero _) hs'
  · rintro ⟨s,hs,rfl⟩
    exact ⟨(satInsert j m L.obj).app ⊤ s,(sat_insert_iff j q I d s).mpr hs,
      native_insert τ hQ h b l e r k s⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
