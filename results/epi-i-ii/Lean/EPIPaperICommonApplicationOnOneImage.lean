import EPIPaperICommonApplicationOnePair

/-! Only the image selected by the actual slow row occurs in this proof of exactness on a single arc. -/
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
variable {g : C.group → Coker v fast} {l : G.group → Coker v slow}
    (F : Readings i C G X s g) (S : Readings i G C Y f l)
    (R : C.rows) (N : G.rows)
variable [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]

def lengthAt (P : Powers) (z : ℚ) := max (z.den*P.a.toNat) (z.num.toNat*P.b.toNat)

theorem exact_pair (u : Lift.Prescribed F S) (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (r : Ready v D P z) (h : Paired F S R N D P z) :
    ExactOnDisk v D (lengthAt P z) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
  have a : 0 < P.a.toNat := by have := r.contact.left; omega
  have b : 0 < P.b.toNat := by have := r.contact.right; omega
  obtain ⟨W,o,l⟩ := arc_after F S R N u z.den_pos r.contact.numerator.1
  obtain ⟨e,g⟩ := l.sharp F S R N nf ns d a b h₄
  refine ThroughArc.optimal ?_ d (ready_upper r)
  refine ⟨W,o,e,fun w t => ?_⟩
  have k := g w t
  change _ ≤ _ + max ((h0 v (EPI.Mixed.residual D P - fast):ℤ) + _)
    ((h0 v (EPI.Mixed.residual D P - slow):ℤ) + _ - _) at k
  rw [h₁,h₂,h₃,Int.natCast_zero,zero_add,add_zero,
    h0_eq (sub_nonneg.mpr r.degree.1),h0_eq (sub_nonneg.mpr r.degree.2)] at k
  unfold Target
  refine k.trans (max_le_max le_rfl ?_)
  omega


end
end EPI.Incidence.Coble.TwoWeights.Applications
