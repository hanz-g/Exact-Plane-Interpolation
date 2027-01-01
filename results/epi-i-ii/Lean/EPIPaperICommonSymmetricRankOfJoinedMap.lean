import EPIPaperICommonSymmetricTopAndResidual
import EPIPaperICommonSymmetricRank

/-! The exact rank needed from the one top coefficient, including an arbitrary finite residual space -/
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


variable (H : Submodule K Γ((Scheme.Modules.pullback C.ideal.subschemeι).obj T,⊤))

attribute [local instance] openAlgebra


open Module
variable [IsIntegral C.ideal.subscheme] [IsProper (C.ideal.subscheme ↘ Spec (.of K))]

theorem joined_rank_iff [Module.Finite K H] (n : Nonempty E.ref.domain)
    (S : C.rows) (k : C.cls R = C.cls S) (ha : 0 < a) :
    finrank K (LinearMap.range (joinedMap C E e H q p a c)) =
      finrank K (Wspace C R J L q p a c a) + finrank K H ↔
    finrank K (Wspace C S J L q p a c (a-1)) = 0 ∧
      Disjoint H (target C E e S q p a c) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_eq_add_one] at hr
  subst a
  have := finite_W C R J L q p (r+1) c (r+1)
  have := finite_W C S J L q p (r+1) c r
  let g := joinedMap C E e H q p (r+1) c
  have h := g.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at h
  rw [Nat.add_sub_cancel,Submodule.finrank_eq_zero,← joined_iff C E e H n S k,
    ← injective_iff_joined,← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  change finrank K (LinearMap.range g) = _ ↔ finrank K (LinearMap.ker g) = 0
  omega

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
