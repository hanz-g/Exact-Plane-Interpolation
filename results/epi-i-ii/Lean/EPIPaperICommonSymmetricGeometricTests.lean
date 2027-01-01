import EPIPaperICommonSymmetricGeometricTarget

/-! Two one-direction comparisons suffice for the initial-forms lemma. Surjectivity of all ambient polynomial representatives is not needed. -/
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
variable {X : Scheme.{u}} {T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace

open EPI.ActualNormalConnecting
variable {K : Type u} [Field K] [X.Over (Spec (CommRingCat.of K))]
variable {N : X.Modules} (C : Realized K N)
attribute [local instance] overClosed
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Normal FastCurve EPIOneMarkedRees EPI.PolynomialJet
open EPIShared.ActualAtSitesMatrix BiranII Bridge Smoothing Seam MarkedSlice
open CentralJets PlaneBlowup
attribute [local instance] row_coherent
variable {v : Ten → K × K} {f s : Bin K} {D A : Div}
variable {Y : Actual v A f} {σ : TestRow A → K} {q p a c : ℕ}
variable {J : X.IdealSheafData} {L : InvertibleSheaf X} {R : C.rows}
variable (E : OnDivisor C R J L Y D s σ)
  (e : LineFrame ((Scheme.Modules.pullback C.ideal.subschemeι).obj T) E.ref.domain)


variable [IsIntegral C.ideal.subscheme]

include E in
theorem to_predecessor (S : C.rows) (u : C.cls R = C.cls S)
    (h : Wspace C S J L q p a c m = ⊥) :
    Module.finrank K (space Y D s σ q p a c m) = 0 := by
  have l := (row_independent C R S u J L q p a c m).1.mpr h
  exact Submodule.finrank_eq_zero.mpr
    (central_vanish (M:=conormalBundle C.cartier) (L:=onCurve C L) R.short E l)

theorem to_target (S : C.rows) (u : C.cls R = C.cls S)
    {x : Coord f} {t : Γ(T,⊤)} (k : e.read (along C T t) = E.φ x)
    (h : x ∈ CentralJets.output Y D s σ q p a c) :
    t ∈ obey C T (target C E e S q p a c) := by
  apply (target_mem C E e S u (along C T t)).mpr
  obtain ⟨b,g⟩ := central_top (M:=conormalBundle C.cartier) (L:=onCurve C L)
    R.short E h
  rw [map_mul,map_pow] at g
  exact ⟨b,by rw [g,k]⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
