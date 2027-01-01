import EPIPaperIRulingAvoid

/-! Off the plain locus, the radial coordinate is zero. Thus the exceptional points lie on every required unpunctured chart. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.ValuedArc
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.ActualSecondGeometry
universe u
variable {K : Type u} [Field K]
variable {e : FieldOfDefinition →+* K}
variable {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {V : Cover T s} {W : Ten → Fin 2 → PowerSeries K}
variable {t : central e ⟶ Surface W}

open EPI.Incidence.Coble.FiberEquation EPI.Incidence.Coble.Hypersurface
open EPI.Incidence.Coble.ExceptionalWeight
attribute [local instance 2100] Field.toCommRing

open EPI.Incidence.Coble.PlaneOverlap EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.NodeLocal
open EPI.Incidence.Coble.SeamFlat
open EPI.Incidence.Coble.RadialChart hiding principal
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Smoothing

open EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}


open EPI.Incidence.Coble.ModifiedCentre (Presentation swiftStrict gentleStrict)
open EPI.Incidence.Coble.SpecialUnion (oldIdeal swiftBridge gentleBridge)
open EPI.Incidence.Coble.SplitSections (excluded omitted)
variable {a : FiberEquation.Complete V W}
variable {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem radius_zero {j : Ten} (d : Separated W) (L : ProjectiveMarks.Window W j)
    (i : Fin 2) (y : SpecOf (RingOf L i)) (z : Fin 2 → K)
    (l : RadialChart.entry d L i y ∉ Set.range (plain W)) (k : within L i y = chartPoint z) :
    z 0 = 0 := by
  have g : RadialChart.entry d L i y ∈ (BlowCenter.exceptional W).support := by
    rw [BlowCenter.exceptional,support_comap]
    by_contra r
    apply l
    change RadialChart.entry d L i y ∈ (plain W).opensRange
    rw [plain_range]
    exact r
  have v : y ∈ ((BlowCenter.exceptional W).comap (RadialChart.entry d L i)).support := by
    rw [support_comap]
    exact g
  rw [entry_exceptional] at v
  have a : y ∉ PrimeSpectrum.basicOpen (radius L i) := by
    rw [← Saturation.open_spec]
    exact fun h => h v
  have m : MvPolynomial.X 0 ∈ (within L i y).asIdeal := by
    by_contra q
    exact a q
  rw [k] at m
  change ProjectiveRows.closed (MvPolynomial.eval z) (MvPolynomial.X 0) = 0 at m
  rwa [ProjectiveRows.closed_X,MvPolynomial.eval_X] at m

end
end EPI.Incidence.Coble.RulingPoint
