import EPIPaperICommonSymmetricRestrictionLinear

/-! The subspace in the residual H is specified by the true quotient image of the chosen extension. A fixed-endpoint replacement can be made independently on either curve. -/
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

abbrev OnDivisor (R : C.rows) (J : X.IdealSheafData) (L : InvertibleSheaf X)
    (Y : Actual v A f) (D : Div) (s : Bin K) (σ : TestRow A → K) :=
  Atlas (M:=conormalBundle C.cartier) R.i R.p (onCurve C L).obj (traceIdeal C J) Y D s σ

variable (E : OnDivisor C R J L Y D s σ)
  (e : LineFrame ((Scheme.Modules.pullback C.ideal.subschemeι).obj T) E.ref.domain)

def target (S : C.rows) (q p a c : ℕ) :
    Submodule K Γ((Scheme.Modules.pullback C.ideal.subschemeι).obj T,⊤) :=
  residual K (M:=conormalBundle C.cartier) (L:=onCurve C L)
    E.ref.good.projects.choose E.ref.affine E.ref.twist e (E.φ (res f s)^c)
    (Bspace C S J L q p a c a)

theorem target_mem (S : C.rows) (u : C.cls R = C.cls S)
    (t : Γ((Scheme.Modules.pullback C.ideal.subschemeι).obj T,⊤)) :
    t ∈ target C E e S q p a c ↔ ∃ b : Wspace C R J L q p a c a,
      coords E.ref.affine E.ref.pair E.ref.twist b.val (Fin.last a) =
        E.φ (res f s)^c * e.read t := by
  unfold target
  rw [← (row_independent C R S u J L q p a c a).2]
  exact (readImage_iff K (M:=conormalBundle C.cartier) (L:=onCurve C L)
    (z:=R.w) E.ref _ E.ref.good.projects.choose_spec e (E.φ (res f s)^c) t).symm

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
