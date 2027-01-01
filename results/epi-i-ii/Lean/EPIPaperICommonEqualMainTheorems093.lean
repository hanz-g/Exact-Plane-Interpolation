import EPIPaperICommonFastModelOnTheChosenPair
import EPIPaperICommonEqualPaperLiftTargets

/-! Theorems A and B. The common marked model supplies the homogeneous and varied upper estimates. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.EqualRay
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image hiding pull
open EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]

open EPI.Incidence.Coble.ExceptionalWeight EPI.Incidence.Coble.ExceptionalLine
open EPI.Incidence.Coble.RadialChart EPI.Incidence.Coble.PlaneBlowup
open MvPolynomial
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.ProjCoordinates (space inclusion coords dehom)
open EPI.Incidence.Coble.LineScheme (pull opposite)
open EPI.Incidence.Coble.FiberEquation (oldLine)
open EPI.Incidence.Coble.Hypersurface (principal)
open EPI.Incidence.Coble.MarkLine (Points)
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s}

open EPI.Incidence.Coble.ProjCoordinates (single)
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.FastCurve

open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.Torsion EPI.Leading EPI.PolynomialJet
open EPI.Incidence.Coble.FiberEquation (center)
open EPI.Incidence.Coble.MarkLine (directionMap linear)

open EPI.Incidence.Coble.ModifiedCentre (Old seam swiftStrict gentleStrict)
variable [CharZero K] [IsAlgClosed K]
variable {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ BlowCenter.Surface W}
open EPI.Incidence.Coble.CenterMeet
open EPI.Incidence.Coble.RulingPoint (Diagram)

open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftJoin gentleJoin)

open EPI.Incidence.Coble.Thickness (SmoothingData diskMap)

open EPI.Incidence.Coble.CurveEuler


open EPI.Incidence.Coble.SectionCurve (Numerical)

open EPI.Incidence.Coble.MarkedSmooth (MarkedConclusion marked_conclusion marked_base deformations)
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K} {μ : Geometric K}


open TwoWeights.Applications EPI.Directional SmoothingWithArcs

open ActualSecondGeometry EPI.Elliptic.MarkedCubic
open Thickness (baseMap)
attribute [local instance] Hartogs.over baseLaurent geometricAlgebraic
open TwoWeights.Lift (CentralAtlas)
universe w
open EPI.Mixed EPI.Elliptic EPI.Mixed.Effective
variable {D : Div} {B : Powers} {z : ℚ} {A : MarkedRows v f s}
open BiranII EPI.Quartet.Criteria EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.CurveField
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.MarkedSlice
open TwoWeights TwoWeights.Disk
variable {j : Row} {x : Site} {r : ℝ} {q : TenOrders} {d : ℕ}
variable {V₀ : Cover T (μ • s)}
variable (H : LocalModel e v f s P T) (a₀ : FullPair (s:=s) (μ:=μ) P V₀ W)
  (l : A.fixedFast)
open EPI.Elliptic.FiniteMark FirstNormalNativeConductor
variable (n₀ : μ ≠ 0)

open ActualTail EPI.Moment.Rotation
variable {n : ℕ}
variable (c : Classified V₀ P y W)

section
/-! Prove both lifts on the common marked model, without assuming an upper estimate. -/
open EPI.FastChain.EqualRay (subdivision)

include H a₀ n₀ c in
theorem equal_lifts_093 : EqualLifts093 A := by
  intro d n b r
  obtain ⟨t,u⟩ := select_093 H b r
  obtain ⟨S⟩ := subdivision t
  exact ⟨t,S,u,FastModel.equal_degenerates n₀ c a₀ S⟩

include H a₀ n₀ c in
theorem mixed_lifts_093 {N : A.G.rows} (h : A.G.cls N ≠ 0) : MixedLifts093 A N := by
  intro j q b r d u w
  obtain ⟨σ,_,m⟩ := angular_contacts H a₀ n₀ h b r
  obtain ⟨B,o⟩ := m d u w
  obtain ⟨z,_,p⟩ := o 0
  obtain ⟨C,hC⟩ := selected_chains p.tested
  exact ⟨σ,B,z,C,p,hC,FastModel.varied_degenerates n₀ c a₀ p.plane
    (lt_trans p.fastNeed_pos p.fastNeed_lt) C⟩
end

section
/-! Both critical upper bounds, with the chosen marked model internal to the proof. -/
open EPI.Incidence.Coble.GeometricNef

/-- The homogeneous upper bound, including every multiplicity in the critical
strip. This uses the homogeneous choice alone. -/
theorem strip_upper_093 : EPI.Ten.Nagata.StripUpper := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,_,h,A,_,_,l,_⟩ :=
    central_marked_rows EPI.Incidence.Marked.loc
  exact homogeneous_upper_093 H h l n (equal_lifts_093 H h n c).bounds

/-- For each required cap the nonconstant upper bound is unconditional.
The slow and fast tests use one row on the same marked model. -/
theorem mixed_strip_093 (j : Row) : MixedStrip j := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,_,h,A,_,_,l,_⟩ :=
    central_marked_rows EPI.Incidence.Marked.loc
  obtain ⟨N,r,_⟩ := A.rigid_slow (on_smoothing H)
  exact mixed_from_bounds_093 H h l (mixed_lifts_093 H h n c r).bounds j
end

section
/-! The two main statements with only the marking hypothesis, and existence of a common marking. -/
open EPI.Incidence.Coble.GeometricNef
variable {L : Type w} [Field L] {p : Ten → L × L}

/-- Theorem A for all nonnegative degrees and multiplicities, including
the square evaluation isomorphism. No varied tests are needed. -/
theorem theoremA (g : EPI.Ten.VeryGeneral p) : TheoremOneOne p :=
  theoremA093 g strip_upper_093

/-- Theorem B with the two closed radii, the integral norm clause, the
norm-to-mean implication, and strict nefness including the boundary. -/
theorem theoremB [Infinite L] (g : EPI.Ten.VeryGeneral p) : TheoremB093 g :=
  theoremB093 g mixed_strip_093 strip_upper_093

/-- The same ten points work for all degrees and weights at once. -/
theorem simultaneous (L : Type w) [Field L] [CharZero L] [Uncountable L] :
    ∃ (p : Ten → L × L) (g : EPI.Ten.VeryGeneral p), TheoremOneOne p ∧ TheoremB093 g := by
  obtain ⟨p,g⟩ := EPI.Ten.very_general L
  exact ⟨p,g,theoremA g,theoremB g⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.EqualRay
