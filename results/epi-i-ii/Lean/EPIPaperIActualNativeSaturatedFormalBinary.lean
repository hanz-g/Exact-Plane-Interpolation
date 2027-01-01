import EPIPaperICommonGermRows
import EPIPaperILocalTwoTests

/-! The actual saturated line may be the ideal twist of the moving-zero
line. Keep its original weighted sections over the base field and read
the homogeneous coefficients at the actual pole in a single local frame,
as a polynomial over the same formal parameter ring. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.Incidence.Coble.TwoWeights.Branch EPI.MovingZero
open scoped AlgebraicGeometry Polynomial BigOperators
open TopologicalSpace
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
variable {V D W L : X.Modules} [V.IsQuasicoherent]
variable {I : X.IdealSheafData} {U : X.Opens}
attribute [local instance] openAlgebra

def actualSaturatedWeightedSections (j : D ⟶ V) (q : V ⟶ W) (I : X.IdealSheafData)
    (u₀ : ℕ → ℕ) (n : ℕ) (L : X.Modules) : Submodule K Γ(symPow V n ⊗ L,⊤) where
  carrier := weighted j q I u₀ n L
  zero_mem' := (weighted j q I u₀ n L).zero_mem
  add_mem' := (weighted j q I u₀ n L).add_mem
  smul_mem' := fun r _ t => (weighted j q I u₀ n L).smul_mem
    (baseRingToGlobalSections K X r) t

def actualNativeFormalBinary
    (T : Branch.AtTrace (K:=K) I K) (hQ : T.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L U) (n : ℕ) :
    Γ(symPow V n ⊗ L,⊤) →ₗ[K] Binary K where
  toFun s := ∑ i : Fin (n+1), Polynomial.monomial i.val
    (T.taylor hQ (coords h b l s i))
  map_add' := by
    intro s t
    simp only [coords,map_add,Pi.add_apply,Finset.sum_add_distrib]
  map_smul' := by
    intro r s
    change (∑ i : Fin (n+1), Polynomial.monomial i.val
      (T.taylor hQ (coords h b l (baseRingToGlobalSections K X r • s) i))) = _
    rw [coords_smul,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr := _root_.map_smul (T.taylor hQ) r (coords h b l s i)
    exact (congrArg (Polynomial.monomial i.val) hr).trans
      (Polynomial.smul_monomial r i.val (T.taylor hQ (coords h b l s i))).symm

theorem actual_native_formal_binary_coeff
    (T : Branch.AtTrace (K:=K) I K) (hQ : T.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
    (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L U)
    (n : ℕ) (s : Γ(symPow V n ⊗ L,⊤)) (i : Fin (n+1)) :
    (actualNativeFormalBinary T hQ h b l n s).coeff i.val =
      T.taylor hQ (coords h b l s i) := by
  classical
  change (∑ k : Fin (n+1), Polynomial.monomial k.val
    (T.taylor hQ (coords h b l s k))).coeff i.val = _
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · exact Polynomial.coeff_monomial_same _ _
  · intro k _ hk
    exact Polynomial.coeff_monomial_of_ne _ (fun hki => hk (Fin.ext hki.symm))
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
