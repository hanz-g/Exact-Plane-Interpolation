import EPIPaperIActualFiniteCleanRectangle
import EPIPaperIActualOriginalUniformSelectedRankInput
import EPIPaperICommonApplicationFiniteSlow

/-! Same physical two sheets of the chosen finite model, without
cone-eventual Prepared or FullInterval. Read the exact predecessor
and top dimensions on the original rational weighted section spaces. -/
namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
variable {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ}
variable (N : G.rows)
open EPI.Incidence.Coble.ActualTail

theorem actual_finite_read_slow {m : ℝ}
    (r : SlowData D P z) (c : (P.b:ℝ) ≤ 0.095*m)
    (b : EllipticConclusion i N D C P.a P.b.toNat z) :
    Slow i C N D P z := by
  have e (n : ℕ) : profileSize i G C D N z.num.toNat z.den P.b.toNat P.a.toNat n =
      finrank K (slowSections i N D C P.a P.b.toNat z n) :=
    by rw [← same_weights (D:=D) (C:=C) i N (weights r.contact) n]
  rw [Slow,e,e,b.predecessor,b.dimension,(actual_finite_slow_range r c).2]
  simp

open CurveEuler (HasGenus)
variable [IsIntegral G.ideal.subscheme]
variable [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
variable (u : Lift.MeetsAway C G) (b : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)

include u b in
theorem actual_finite_sheets_suffice {d m : ℤ} {M₀ : ℝ}
    (hD : D = ((d,fun _ => m):Div)) (q : Nonnegative D)
    (r : SlowData D P z) (cap : (P.b:ℝ) ≤ 0.095*M₀)
    (hx : 0 ≤ (EPI.Mixed.numbers D).x)
    (hs : EPI.Tail.Span d m P.b ∨ EPI.Tail.ShortSpan d m P.b) (hc : EPI.Period.Clean EPI.Incidence.Marked.w d m P.b)
    (h : TwoSheets i C N D P.b.toNat) : Slow i C N D P z := by
  have hb := r.contact.right
  have hB : (P.b.toNat:ℤ)=P.b := by omega
  have hs' : EPI.Tail.Span d m (P.b.toNat:ℤ) ∨
      EPI.Tail.ShortSpan d m (P.b.toNat:ℤ) := by rw [hB]; exact hs
  have hc' : EPI.Period.Clean EPI.Incidence.Marked.w d m (P.b.toNat:ℤ) := by rw [hB]; exact hc
  obtain ⟨t,k,j,L,M,_,_,_,_,_,τ₀,τ₁,e,l⟩ := h
  exact actual_finite_read_slow N r cap
    (k.actual_finite_clean_rectangle u b q hD j (actual_finite_slow_range r cap).1
      hx hs' hc' le_rfl e l)

end
end EPI.Incidence.Coble.TwoWeights.Applications
