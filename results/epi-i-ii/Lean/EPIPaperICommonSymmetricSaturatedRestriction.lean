import EPIPaperICommonSymmetricSaturatedSpecialize
import EPIPaperICommonSymmetricSaturatedDivision

/-! Restriction to a smaller affine through the original pole preserves the entire homogeneous section -/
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

variable (hO : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ O)
  (g : IsAffineOpen O) (c : Pair V O) (f : O ⟶ U)
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)


theorem restrict_at_pole (a : Γ(X,U)) :
    τ.read hO (baseMap f a) = τ.read hQ a := by
  exact congrArg (Scheme.ΓSpecIso (.of (PowerSeries K))).hom
    (Lift.cut_before τ.g (τ.full hO) f (τ.full hQ) a)

theorem write_smaller (l' : LineFrame T U) (s : Γ(symPow V m ⊗ T,⊤)) :
    homogeneousSubmoduleMapₛₗ (shrink V f) m (write b m (coords h b l' s)) =
      write c m (coords g c (l'.restrict f) s) := by
  apply (frame V g (l'.restrict f) m).injective
  rw [← restrict_frame f h g l',reconstruct,reconstruct]
  exact nested _ _ U.leTop f O.leTop

def poleMap : Γ(X,U) →+* Polynomial K :=
  Polynomial.C.comp (PowerSeries.constantCoeff.comp (τ.read hQ))

theorem poleMap_comp :
    (poleMap τ hO).comp (baseMap f) = poleMap τ hQ := by
  ext a : 1
  exact congrArg (fun y => Polynomial.C (PowerSeries.constantCoeff y))
    (restrict_at_pole τ hQ hO f a)

theorem native_fibre (l' : LineFrame T U) (s : Γ(symPow V m ⊗ T,⊤)) :
    Binary.fibre (actualNativeFormalBinary τ hQ h b l' m s) =
      form (poleMap τ hQ) 1 Polynomial.X (coords h b l' s) := by
  simp only [Binary.fibre,native_as_form,form,poleMap,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_pow,RingHom.comp_apply,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one]

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
