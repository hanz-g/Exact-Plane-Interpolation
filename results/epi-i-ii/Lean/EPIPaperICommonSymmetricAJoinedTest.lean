import EPIPaperICommonSymmetricGeometricTarget
import EPIPaperICommonLinePredecessor

/-! One homogeneous test on the top degree and a fixed subspace also detects the previous degree -/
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


def Joined (q p a c : ℕ) : Prop :=
  ∀ (w : Wspace C R J L q p a c a) (u : H),
    coords E.ref.affine E.ref.pair E.ref.twist w.val (Fin.last a) =
      E.φ (res f s)^c * e.read u.val → w = 0 ∧ u = 0

theorem Joined.disjoint_target (S : C.rows) (k : C.cls R = C.cls S)
    (h : Joined C E e H q p a c) :
    Disjoint H (target C E e S q p a c) := by
  apply Submodule.disjoint_def.mpr
  intro u z t
  obtain ⟨w,b⟩ := (target_mem C E e S k u).mp t
  exact congrArg Subtype.val (h w ⟨u,z⟩ b).2

theorem Joined.previous_vanish (h : Joined C E e H q p (m+1) c) :
    Wspace C R J L q p (m+1) c m = ⊥ := by
  rw [← le_bot_iff]
  intro u t
  let x : Wspace C R J L q p (m+1) c m := ⟨u,t⟩
  let b := previous C R J L q p (m+1) c m x
  have z := (h b 0 (by
    change coords _ _ _ ((insert R.i m _).app ⊤ u) _ = E.φ (res f s)^c * e.read 0
    rw [inserted_coords (M:=conormalBundle C.cartier) (q:=R.p) E.ref.affine E.ref.good E.ref.twist u]
    simp [appendZero,LineFrame.read])).1
  have y : x = 0 := previous_injective C R J L q p (m+1) c m
    (z.trans (map_zero _).symm)
  exact congrArg Subtype.val y

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
