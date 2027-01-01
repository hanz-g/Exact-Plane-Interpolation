import EPIPaperIModifiedOld

/-! Distinct exceptional summands on the old marked surface are comaximal. The test is local on the original marked atlas. -/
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

variable {A : Type u} [CommRing A] {U : Ten → Fin 2 → A}

theorem disjoint_points (d : Separated U) {j k : Ten} (n : j ≠ k) :
    ExceptionalWeight.point U j ⊔ ExceptionalWeight.point U k = ⊤ := by
  apply ExceptionalWeight.compare d
  · rw [comap_sup,ExceptionalWeight.off d,one_eq_top,top_sup_eq,comap_top]
  intro l L i
  rw [comap_sup,comap_top]
  by_cases h : l = k
  · subst l
    rw [ExceptionalWeight.other d L i n,one_eq_top,top_sup_eq]
  rw [ExceptionalWeight.other d L i (Ne.symm h),one_eq_top,sup_top_eq]

theorem misses_iff {X Z : Scheme.{u}} (E : X.IdealSheafData)
    (f : Z ⟶ X) [IsClosedImmersion f] :
    E ⊔ f.ker = ⊤ ↔ E.comap f = ⊤ := by
  constructor
  · intro t
    have h := congrArg (fun I : X.IdealSheafData => I.comap f) t
    simpa only [comap_sup,Scheme.Hom.comap_ker_self,sup_bot_eq,comap_top] using h
  intro t
  rw [← map_comap_of_isClosedImmersion,t,map_top]

end
end EPI.Incidence.Coble.ModifiedCentre
