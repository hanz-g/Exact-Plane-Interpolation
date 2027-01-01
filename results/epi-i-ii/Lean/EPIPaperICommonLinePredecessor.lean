import EPIPaperICommonLineResidualRank

/-! Multiplication by the distinguished section realizes the full kernel of the top map. -/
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

variable {Z : X.Opens}

open EPI.ActualNormalConnecting
variable {K : Type u} [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {N : X.Modules} (C : Realized K N)
attribute [local instance] overClosed
attribute [local instance] row_coherent
variable (R : C.rows) (J : X.IdealSheafData) (L : InvertibleSheaf X) (q p a c m : ℕ)



def previous : Wspace C R J L q p a c m →ₗ[K] Wspace C R J L q p a c (m+1) :=
  (linear K (insert R.i m (onCurve C L).obj)).restrict fun x hx =>
    (insert_iff (M:=conormalBundle C.cartier) R.short (traceIdeal C J)
      (mono_order p q a c) x).mpr hx

theorem previous_ker (x : Wspace C R J L q p a c m) :
    projection C R J L q p a c (m+1) (previous C R J L q p a c m x) = 0 := by
  obtain ⟨t,_⟩ := sheaf_exact (M:=conormalBundle C.cartier) R.short (onCurve C L) m
  change (insert R.i m (onCurve C L).obj ≫ project R.p (m+1) (onCurve C L).obj).app ⊤ x.val = 0
  erw [insert,Category.assoc,t,Limits.comp_zero,Scheme.Modules.Hom.zero_app]
  rfl

theorem previous_injective : Function.Injective (previous C R J L q p a c m) := by
  intro x y h
  have t := (kernel_profile C R J L q p a c m _).mp (previous_ker C R J L q p a c m y)
  exact t.unique (congrArg Subtype.val h) rfl

theorem previous_range : LinearMap.range (previous C R J L q p a c m) =
    LinearMap.ker (projection C R J L q p a c (m+1)) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact previous_ker C R J L q p a c m x
  intro x h
  obtain ⟨y,u,_⟩ := (kernel_profile C R J L q p a c m x).mp h
  exact ⟨y,Subtype.ext u⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
