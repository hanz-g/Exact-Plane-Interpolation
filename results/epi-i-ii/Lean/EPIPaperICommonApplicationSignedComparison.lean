import EPIPaperICommonApplicationTwoChecks

/-! I, §11. Keep signed residual dimensions in the linked upper bound at all degrees. -/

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
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable {A : MarkedRows v f s}
variable (N : A.G.rows)

section
/-! Linked comparison without the extraneous degree cutoff in the intermediate range. -/
/-- Use the signed surface dimension, so a residual of negative degree
contributes zero, including when the truncated polynomial degree would be zero. -/
def signedTarget (v : Ten → K × K) (T : Div) (ef es ts : ℤ) :=
  max (h0 v (T-fast) : ℤ) ((h0 v (T-slow) : ℤ) + ts - (ef+es))

/-- The upper bound of §11 before applying either residual budget. Neither
the residual system nor its two restrictions need have nonnegative degree. -/
theorem MarkedRows.signed_contact (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (r : SlowData D P z)
    (h : EllipticConclusion A.i N D A.C P.a P.b.toNat z) (q : A.smallFastTest N D P z) :
    ThroughArc v D (lengthAt P z) (signedTarget v (EPI.Mixed.residual D P)
      (fastNeed D P z) (slowNeed D P z) (pair (EPI.Mixed.residual D P) slow)) := by
  let _ := A.integralF
  let _ := A.integralS
  obtain ⟨h₁,h₂⟩ := read_contact N r h
  obtain ⟨R,h₃,h₄⟩ := A.small_fast_rank N q
  have a : 0 < P.a.toNat := by have := r.contact.left; omega
  have b : 0 < P.b.toNat := by have := r.contact.right; omega
  obtain ⟨W,o,l⟩ := arc_after A.F A.S R N A.prescribed z.den_pos r.contact.numerator.1
  obtain ⟨i,g⟩ := l.sharp A.F A.S R N nf ns d a b h₄
  refine ⟨W,o,i,fun w hw => ?_⟩
  have k := g w hw
  change _ ≤ _ + max ((h0 v (EPI.Mixed.residual D P - fast):ℤ) + _)
    ((h0 v (EPI.Mixed.residual D P - slow):ℤ) + _ - _) at k
  unfold MarkedRows.fastPrevious at h₃
  rw [h₁,h₂,h₃,Int.natCast_zero,zero_add,add_zero] at k
  unfold signedTarget
  refine k.trans (max_le_max le_rfl ?_)
  omega
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
