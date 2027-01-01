import EPIPaperIModifiedBranches

/-! Pull both proper transforms to the actual projective seam. Every point of the old fast part lies on a unique old branch, including along the seam. -/
namespace EPI.Incidence.Coble.ModifiedCentre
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

open EPI.Incidence.Coble.ModifiedChart EPI.Incidence.Coble.SeamAffine
variable {Y : Scheme.{u}} {F : Expansion K 11} {E : Expansion K 1}
variable {p : Y ⟶ BlowCenter.Surface W} {q : Y ⟶ SpecOf (Polys (PowerSeries K))}

variable [CharZero K] [IsAlgClosed K]
variable (a : FiberEquation.Complete V W)
    (h : Over W PowerSeries.constantCoeff (specialList e) t)

theorem Old.unique {a : FiberEquation.Complete V W} {h : Over W PowerSeries.constantCoeff (specialList e) t}
    (o : Old a h) (x : BlowBase.central e) :
    alphaActualSecondOldLift a h x ∈ (swiftStrict V t).support ↔
      ∃! j, x ∈ (branch e j).support := by
  change x ∈ ((swiftStrict V t).support.preimage (alphaActualSecondOldLift a h).continuous :
    Set (BlowBase.central e)) ↔ _
  rw [← support_comap,o.1,← product_branches,coe_support_prod,Set.mem_iUnion]
  constructor
  · rintro ⟨j,z⟩
    refine ⟨j,z,?_⟩
    intro k b
    by_contra n
    have u : (branch e k).support ⊓ (branch e j).support = ⊥ :=
      disjoint_iff.mp (disjoint_branches h.apart n)
    have w : x ∈ (branch e k).support ⊓ (branch e j).support := ⟨b,z⟩
    rw [u] at w
    exact w
  exact ExistsUnique.exists

abbrev seam := (center V).subschemeι ≫ alphaActualSecondOldLift a h

theorem Old.seam_ideals {a : FiberEquation.Complete V W}
    {h : Over W PowerSeries.constantCoeff (specialList e) t} (o : Old a h) :
    (swiftStrict V t).comap (seam a h) =
        ∏ j, (branch e j).comap (center V).subschemeι ∧
    (gentleStrict V t).comap (seam a h) =
        (ExceptionalWeight.point (specialList e) 0).comap (center V).subschemeι := by
  rw [seam,comap_comp,comap_comp (gentleStrict _ _),o.1,o.2,← product_branches,comap_prod]
  exact ⟨rfl,rfl⟩

end
end EPI.Incidence.Coble.ModifiedCentre
