import EPIPaperICommonSymmetricAJoinedTest
import EPIPaperICommonTopLine
import EPIPaperICommonLineDetection

/-! On an integral curve the top coefficient on a single nonempty chart detects the preceding kernel -/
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


variable [IsIntegral C.ideal.subscheme]
theorem top_zero_iff (n : Nonempty E.ref.domain)
    (w : Wspace C R J L q p a c (m+1)) :
    coords E.ref.affine E.ref.pair E.ref.twist w.val (Fin.last (m+1)) = 0 ↔
    projection C R J L q p a c (m+1) w = 0 := by
  rw [← project_zero E.ref.affine E.ref.good E.ref.twist w.val]
  let V := topLine (conormalBundle C.cartier) (onCurve C L) (m+1)
  let ψ := V.obj.presheaf.map E.ref.domain.leTop.op
  have i : Function.Injective ψ := line_detects V E.ref.domain.leTop n
  change ψ (projection C R J L q p a c (m+1) w) = 0 ↔ _
  exact ⟨fun h => i (h.trans (map_zero ψ.hom).symm),fun h => by rw [h]; exact map_zero ψ.hom⟩

theorem joined_iff (n : Nonempty E.ref.domain) (S : C.rows) (k : C.cls R = C.cls S) :
    Joined C E e H q p (m+1) c ↔ Wspace C S J L q p (m+1) c m = ⊥ ∧
      Disjoint H (target C E e S q p (m+1) c) := by
  have r := (row_independent C R S k J L q p (m+1) c m).1
  refine ⟨fun h => ⟨r.mp (h.previous_vanish C E e H),h.disjoint_target C E e H S k⟩,?_⟩
  intro u w b l
  have z : b.val = 0 := Submodule.disjoint_def.mp u.2 _ b.property
    ((target_mem C E e S k b.val).mpr ⟨w,l⟩)
  have x := (top_zero_iff C E n w).mp (by rw [l,z];simp [LineFrame.read])
  have i := highest_injective K (M:=conormalBundle C.cartier) R.short
    (onCurve C L) (traceIdeal C J) (mono_order p q (m+1) c) (r.mpr u.1)
  exact ⟨i (x.trans (map_zero _).symm),Subtype.ext z⟩

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
