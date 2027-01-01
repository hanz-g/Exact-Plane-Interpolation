import EPIPaperIThicknessModified

/-! Verify the two decompositions and product hypotheses simultaneously, using the original parameter. -/
namespace EPI.Incidence.Coble.Thickness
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

open EPI.Incidence.Coble.SpecialNode (fastLabel)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup)}

open EPI.Incidence.Coble.SpecialUnion (swiftJoin gentleJoin swiftPiece gentlePiece)
variable (o : Old a h)

open EPI.Incidence.Coble.OldNodes (CopiesOf inj)
open EPI.Incidence.Coble.SpecialUnion (special)
variable {θ : (FiberEquation.center V).subscheme ⟶ (alphaActualSecondCenter V t).blowup}


open EPI.Incidence.Coble.RulingPoint (Diagram SwiftSections)

open EPI.Incidence.Coble.TwoBranches
variable (d : ModifiedFamily.Simultaneous a h)

abbrev diskMap (V : Cover T s) (t : BlowBase.central e ⟶ BlowCenter.Surface W) :=
  alphaActualSecondProjection V t ≫ BlowCenter.family W

theorem total_time (a : FiberEquation.Complete V W)
    (h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t) :
    (Hypersurface.principal (PowerSeries.X : PowerSeries K)).comap (diskMap V t) =
      oldIdeal a h * alphaActualSecondExceptionalIdeal V t := by
  have : Flat (BlowCenter.family W) :=
    RadialChart.flat_surface (ProjectiveMarks.lifted a.family.changes)
  have : IsClosedImmersion (PlaneBase.ofRing (PowerSeries.constantCoeff (R:=K))) :=
    IsClosedImmersion.spec_of_surjective _ PowerSeries.constantCoeff_surj
  rw [oldIdeal,alpha_actual_second_total_coefficient_ideal_product a h,
    ker_eq_comap_of_isPullback _ h.square,ModifiedCentre.special_kernel,← comap_comp]

include o d in
theorem families (r : CurveField.Rational V) (g : Diagram a h ψ θ) :
    Thickness.Family (diskMap V t) (swiftStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) ∧
    Thickness.Family (diskMap V t) (gentleStrict V t) (oldIdeal a h)
      (alphaActualSecondExceptionalIdeal V t) := by
  obtain ⟨p,q⟩ := old_lines a h
  obtain ⟨u,w⟩ := new_lines r g
  obtain ⟨i,j⟩ := crossings o
  obtain ⟨l,f⟩ := subscheme_map d.fast
  obtain ⟨m,b⟩ := subscheme_map d.slow
  refine ⟨⟨l,f,total_time a h,?_,u,?_⟩,⟨m,b,total_time a h,?_,w,?_⟩⟩
  · rwa [SpecialUnion.swift_old o]
  · rw [SpecialUnion.swift_old o]
    exact i
  · rwa [SpecialUnion.gentle_old o]
  · rw [SpecialUnion.gentle_old o]
    exact j

end
end EPI.Incidence.Coble.Thickness
