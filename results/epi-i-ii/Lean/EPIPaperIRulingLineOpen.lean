import EPIPaperIRulingDirections

/-! The four line contacts avoid all marked fibers, including the exceptional over the distinguished first point. -/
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

open EPI.Incidence.Coble.PlaneBase (ofRing)
open EPI.Incidence.Coble.CenterMeet (residue)
variable {j : Ten} {z : Fin 2 → K} {i : Fin 2}

open EPI.Incidence.Coble.OldNodes (factor star plane fast slow)
open EPI.Incidence.Coble.ModifiedCentre (seam Old)
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.FiberEquation (center)
variable {x : SpecOf K ⟶ (FiberEquation.center V).subscheme}

theorem line_clear (d : Separated (specialList e)) {u : (FiberEquation.center V).subscheme}
    (l : u ∈ (factor V 0).support) :
    (FiberEquation.center V).subschemeι u ∉ (BlowCenter.exceptional (specialList e)).support := by
  have v (j : Ten) : (ExceptionalWeight.point (specialList e) j).comap
      (FiberEquation.center V).subschemeι ⊔ factor V 0 = ⊤ := by
    rcases cases_index j with rfl|⟨k,rfl⟩
    · exact OldNodes.clean V d
    rw [← OldNodes.pair_factor]
    exact OldNodes.apart V d (index_ne k)
  intro g
  rw [BlowCenter.exceptional,support_comap] at g
  change down (specialList e) ((FiberEquation.center V).subschemeι u) ∈ ((centre (specialList e)).support : Set (ProjectiveMarks.Plane K)) at g
  rw [ProjectiveMarks.support d,Set.mem_iUnion] at g
  obtain ⟨j,m⟩ := g
  have w : u ∈ ((ExceptionalWeight.point (specialList e) j).comap
      (FiberEquation.center V).subschemeι).support := by
    rw [ExceptionalWeight.point,support_comap,support_comap]
    have q := subset_closure m
    rw [← Scheme.Hom.support_ker] at q
    exact q
  have s := disjoint_iff.mp (sup_eq_top_iff_disjoint_support.mp (v j))
  have both : u ∈ ((ExceptionalWeight.point (specialList e) j).comap
      (FiberEquation.center V).subschemeι).support ⊓ (factor V 0).support := ⟨w,l⟩
  rw [s] at both
  exact both

theorem line_lift (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t)
    (l : x (star K) ∈ (factor V 0).support) :
    ∃ y : SpecOf K ⟶ (outside W).toScheme, y ≫ plain W = (x ≫ (FiberEquation.center V).subschemeι) ≫ t := by
  let z := (x ≫ (FiberEquation.center V).subschemeι) ≫ t
  have u : z (IsLocalRing.closedPoint K) ∈ Set.range (plain W) := by
    have r := line_clear h.apart l
    rw [← h.exceptional,BlowCenter.exceptional,support_comap,support_comap] at r
    change z _ ∈ (plain W).opensRange
    rw [plain_range,show IsLocalRing.closedPoint K = star K from Subsingleton.elim _ _]
    exact r
  have q := local_range z (plain W) u
  exact ⟨IsOpenImmersion.lift _ _ q,IsOpenImmersion.lift_fac _ _ q⟩

end
end EPI.Incidence.Coble.RulingPoint
