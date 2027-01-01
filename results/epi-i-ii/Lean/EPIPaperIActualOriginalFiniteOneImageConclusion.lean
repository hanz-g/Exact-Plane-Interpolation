import EPIPaperIActualOriginalFiniteSheetsSlow
import EPIPaperIActualOriginalSingleImageConclusion
import EPIPaperICommonApplicationOnlyOneImage

/-! The finite selected original pair: the true marked elliptic test fixes
one slow row N; use only its paired actual fast test R in OneImage to
form the same original Prop.3.2 conclusion. No cone-eventual Ready or
condition on a different chosen fast image. -/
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
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
variable {X : Actual v fast f} {Y : Actual v slow s}
variable {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ}
variable {g : C.group → Coker v fast} {l : G.group → Coker v slow}
    (F : Readings i C G X s g) (S : Readings i G C Y f l)
open CurveEuler (HasGenus)
variable [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]
variable [SmoothOfRelativeDimension 1 (G.ideal.subscheme ↘ Spec (.of K))]
variable (u : Lift.MeetsAway C G) (b : HasGenus (G.ideal.subscheme ↘ Spec (.of K)) 1)

include u b in
theorem actual_finite_conclusion_of_one_image {d m : ℤ} {M₀ : ℝ}
    (hD : D = ((d,fun _ => m):Div)) (q : Nonnegative D)
    (r : SlowData D P z) (cap : (P.b:ℝ) ≤ 0.095*M₀)
    (hx : 0 ≤ (EPI.Mixed.numbers D).x)
    (hs : EPI.Tail.Span d m P.b ∨ EPI.Tail.ShortSpan d m P.b) (hc : EPI.Period.Clean EPI.Incidence.Marked.w d m P.b)
    (pr : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (h : OneImage F S D P z) :
    Disk.Conclusion v D (EPI.Mixed.residual D P) (lengthAt P z) := by
  obtain ⟨N,y,R,df,ft⟩ := h
  have sl := actual_finite_sheets_suffice N u b hD q r cap hx hs hc y
  have ha := r.contact.left
  have hb := r.contact.right
  have hA : (P.a.toNat:ℤ) = P.a := by omega
  have hB : (P.b.toNat:ℤ) = P.b := by omega
  let j := EPI.Tail.floorSum P.b (z:ℝ)
  have top : (profileSize i G C D N z.num.toNat z.den P.b.toNat P.a.toNat
      P.b.toNat : ℤ) ≤ pair (TwoWeights.remainder D P.a.toNat P.b.toNat) slow -
      slowLoss D P.a.toNat P.b.toNat j := by
    rw [hA,hB]
    exact sl.2.le
  have t : FastTest F S R N D (TwoWeights.remainder D P.a.toNat P.b.toNat)
      z.den z.num.toNat P.a.toNat P.b.toNat (fastLoss D P.a.toNat j) := by
    rw [hA]
    exact ft
  exact actual_by_single_slow_image F S R N pr nf ns q.1 (by omega) (by omega)
    z.den_pos r.contact.numerator.1 j df sl.1 top t

end
end EPI.Incidence.Coble.TwoWeights.Applications
