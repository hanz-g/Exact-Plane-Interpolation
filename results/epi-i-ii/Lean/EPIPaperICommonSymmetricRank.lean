import EPIPaperICommonSymmetricRowInjection

/-! Every coefficient family embeds in the actual W for any representative of its extension class. -/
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




variable [IsProper (C.ideal.subscheme ↘ Spec (.of K))]

omit [IsIntegral C.ideal.subscheme] in
theorem finite_W (R : C.rows) (J : X.IdealSheafData) (L : InvertibleSheaf X)
    (q p a c m : ℕ) : Module.Finite K (Wspace C R J L q p a c m) :=
  finite_weighted (K:=K) (M:=conormalBundle C.cartier) R.short (onCurve C L)
    (traceIdeal C J) (order q p a c) m

theorem rank_bound (h : BaseLinear E) (S : C.rows) (u : C.cls R = C.cls S)
    (q p a c m : ℕ) :
    Module.finrank K (space Y D s σ q p a c m) ≤
      Module.finrank K (Wspace C S J L q p a c m) := by
  have := finite_W C S J L q p a c m
  obtain ⟨g,i,t⟩ := ((classify_conormal C.cartier).2.1 R S).mpr u
  obtain ⟨e,k⟩ := row_injection K (M:=conormalBundle C.cartier) R.short
    g i t (traceIdeal C J) (order q p a c) m (onCurve C L).obj
  obtain ⟨z,x,_⟩ := linear_lift (M:=conormalBundle C.cartier) (L:=onCurve C L)
    R.short E h q p a c m
  exact LinearMap.finrank_le_finrank_of_injective (show Function.Injective (e.comp z) from k.comp x)

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
