import EPIPaperICommonSymmetricImage
import EPIConormalRepresentatives

/-! The spaces W and B of §3 for an actual Cartier curve, a specified extension and the ideal pulled back from the second component. -/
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

theorem row_coherent (R : C.rows) : R.E.IsQuasicoherent :=
  row_qc (M:=conormalBundle C.cartier) R.short

attribute [local instance] row_coherent

abbrev traceIdeal (J : X.IdealSheafData) := J.comap C.ideal.subschemeι

abbrev onCurve (L : InvertibleSheaf X) : InvertibleSheaf C.ideal.subscheme :=
  (InvertibleSheaf.pullback C.ideal.subschemeι).obj L

abbrev Wspace (R : C.rows) (J : X.IdealSheafData) (L : InvertibleSheaf X) (q p a c m : ℕ) :=
  sections K R.i R.p (traceIdeal C J) (order q p a c) m (onCurve C L).obj

abbrev Bspace (R : C.rows) (J : X.IdealSheafData) (L : InvertibleSheaf X) (q p a c m : ℕ) :=
  image K R.i R.p (traceIdeal C J) (order q p a c) m (onCurve C L).obj

theorem row_independent (R S : C.rows) (h : C.cls R = C.cls S)
    (J : X.IdealSheafData) (L : InvertibleSheaf X) (q p a c m : ℕ) :
    (Wspace C R J L q p a c m = ⊥ ↔ Wspace C S J L q p a c m = ⊥) ∧
      Bspace C R J L q p a c m = Bspace C S J L q p a c m := by
  obtain ⟨g,i,t⟩ := ((classify_conormal C.cartier).2.1 R S).mpr h
  obtain ⟨r,b⟩ := same_tests K (M:=conormalBundle C.cartier) R.short S.short
    g i t (traceIdeal C J) (order q p a c) m (onCurve C L).obj
  exact ⟨r.symm,b⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
