import EPIPaperICommonGermChosenContacts

/-! The remaining graph comparison suffices for both radii. -/

namespace EPI.Incidence.Coble.AlgebraicGerm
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

section
/-! Choose the surface and one nonsplit extension before all multiplicities, degrees, powers and requested denominators. -/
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

/-- The same row already gives the ordered labels, both elliptic ranks, strict
jet inequalities and the residual estimate, including the endpoints. -/
structure FiniteContacts (A : MarkedRows v f s) (N : A.G.rows) : Prop where
  nonsplit : A.nonsplit N
  angular : ∀ j q, InCap j q → Varied q → AngularContacts A N q
  absolute : ∀ (q : TenOrders) (d : ℕ), Effective.Ten.Fixed (signed q) d →
    average q ≤ 2000000 → Varied q → AbsoluteContacts A N q d

include H a₀ n₀ in
theorem finite_contacts (A : MarkedRows v f s) : ∃ N, FiniteContacts A N := by
  obtain ⟨N,b,_⟩ := A.rigid_slow (on_smoothing H)
  exact ⟨N,(A.nonsplit_iff _).mpr b,fun _ _ => angular_contacts H a₀ n₀ b,
    fun _ _ => absolute_contacts H a₀ n₀ b⟩

/-- Only a fast comparison on the contacts being used is requested. -/
def GraphOnContacts (A : MarkedRows v f s) (N : A.G.rows) :=
  ∀ D B, ∃ L : ℕ, ∀ z : ℚ, L < z.den → AtContact A N D B z →
    A.graphRestriction D B z Slots.positions

variable {N : A.G.rows}

include H a₀ l in
theorem strip_from_graph (h : FiniteContacts A N) (g : GraphOnContacts A N)
    (j : Row) : MixedStrip j := by
  intro q b n d u w
  obtain ⟨σ,_,p⟩ := h.angular j q b n
  obtain ⟨B,t⟩ := p d u w
  obtain ⟨L,c⟩ := g (planeData (q ∘ σ) d) B
  obtain ⟨z,y,a⟩ := t L
  exact upper_of_exact (contact_exact H a₀ l a (c z y a))

include H a₀ l in
theorem absolute_from_graph (h : FiniteContacts A N) (g : GraphOnContacts A N)
    (n : Varied q) (u : 500000 ≤ d) (r : gap q d ≤ 0.0816) :
    Formula q d := by
  rcases Nat.eq_zero_or_pos (genericDim q (d+1)) with e|e
  · exact formula_of_empty e
  have s := strip_from_graph H a₀ l h g .large
  have t := s.fixed e u r
  rcases le_or_gt (average q) 2000000 with k|k
  · obtain ⟨σ,_,B,t'⟩ := h.absolute q d t k n
    obtain ⟨L,c⟩ := g (planeData (q ∘ σ) d) B
    obtain ⟨z,y,a⟩ := t' L
    exact exact_formula (contact_exact H a₀ l a (c z y a))
  have m : (2000000:ℝ) < Effective.Ten.mean (signed q) := by rwa [(actual_scale q).2.1]
  have p : (1581139:ℝ) ≤ d := by
    have v := mul_lt_mul_of_pos_right EPI.Tail.root_bounds.1 (show 0 < Effective.Ten.mean (signed q) by linarith only [m])
    linarith only [m,v,t.above]
  apply s.gap_mixed n (by omega) (fun _ => by exact_mod_cast p)
  norm_num [Row.rho]
  linarith only [r,p]
end

section
/-! One algebraic specialization and one nonsplit row, ordered before either choice of radius. -/
open EPI.Mixed EPI.Elliptic EPI.Mixed.Effective
variable {D : Div} {B : Powers} {z : ℚ} {A : MarkedRows v f s}
open BiranII EPI.Quartet.Criteria EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.CurveField
open EPI.Incidence.Coble.IntegralSpecialization EPI.Incidence.Coble.MarkedSlice
open TwoWeights TwoWeights.Disk
variable {j : Row} {x : Site} {r : ℝ} {q : TenOrders} {d : ℕ}
variable {V₀ : Cover T (μ • s)}
open EPI.Elliptic.FiniteMark FirstNormalNativeConductor

theorem ordered_model (e : FieldOfDefinition →+* K) :
    ∃ v f s P T, LocalModel e v f s P T ∧
    ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
      Classified V P y W ∧ AlgebraicMarking e v y W ∧
      FullPair (s:=s) (μ:=μ) P V W ∧
      ∃ A : MarkedRows v f s, A.fixedFast ∧ ∃ N : A.G.rows,
        FiniteContacts A N ∧ (GraphOnContacts A N →
          (∀ j, MixedStrip j) ∧ (∀ q, Varied q → ∀ d : ℕ,
            500000 ≤ d → gap q d ≤ 0.0816 → Formula q d)) := by
  obtain ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,_,_,l,_⟩ := effective_model e
  obtain ⟨N,b⟩ := finite_contacts H h n A
  exact ⟨v,f,s,P,T,H,μ,n,V,y,W,c,t,h,A,l,N,b,
    fun g => ⟨strip_from_graph H h l b g,fun _ a _ d j => absolute_from_graph H h l b g a d j⟩⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm
