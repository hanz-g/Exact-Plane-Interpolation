import EPIPaperICommonSymmetricConormal

/-! Paper I, preliminaries to Lemma 3.1. Use the actual profile and the same Cartier trace in both consecutive degrees. -/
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

open EPI.ActualNormalConnecting
variable {K : Type u} [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {N : X.Modules} (C : Realized K N)
attribute [local instance] overClosed
attribute [local instance] row_coherent
variable (R : C.rows) (J : X.IdealSheafData) (L : InvertibleSheaf X) (q p a c m : ℕ)

abbrev projection := highest K R.i R.p (traceIdeal C J) (order q p a c) m (onCurve C L).obj

theorem kernel_profile (s : Wspace C R J L q p a c (m+1)) :
    projection C R J L q p a c (m+1) s = 0 ↔
    ∃! t : Wspace C R J L q p a c m,
      (insert R.i m (onCurve C L).obj).app ⊤ t.val = s.val := by
  have h := weighted_kernel (M:=conormalBundle C.cartier) R.short
    (onCurve C L) (traceIdeal C J) (mono_order p q a c) s.val
  constructor
  · intro k
    obtain ⟨t,⟨y,b⟩,r⟩ := h.mp ⟨k,s.property⟩
    exact ⟨⟨t,b⟩,y,fun u hu => Subtype.ext (r u.val ⟨hu,u.property⟩)⟩
  rintro ⟨t,y,r⟩
  exact (h.mpr ⟨t.val,⟨y,t.property⟩,fun u hu =>
    congrArg Subtype.val (r ⟨u,hu.2⟩ hu.1)⟩).1

def topIso (d : Wspace C R J L q p a c m = ⊥) :
    Wspace C R J L q p a c (m+1) ≃ₗ[K] Bspace C R J L q p a c (m+1) :=
  LinearEquiv.ofInjective (projection C R J L q p a c (m+1))
    (highest_injective K (M:=conormalBundle C.cartier) R.short
      (onCurve C L) (traceIdeal C J) (mono_order p q a c) d)

theorem topIso_apply (d : Wspace C R J L q p a c m = ⊥)
    (s : Wspace C R J L q p a c (m+1)) :
    (topIso C R J L q p a c m d s).val =
      (project R.p (m+1) (onCurve C L).obj).app ⊤ s.val := rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
