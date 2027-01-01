import EPIPaperIModifiedMatched

/-! Divide out the exceptional multiplicity after reducing to the closed fibre. Only the product identity is needed on each open, without identifying any lifted base change of its coordinates. -/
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

section
variable {X Y Z : Scheme.{u}}

theorem cancel_closed (s : Z ⟶ X) [IsClosedImmersion s]
    {A C G : X.IdealSheafData}
    (c : (A.comap s).IsEffectiveCartier) (h : s.ker ≤ C)
    (a : A * C ⊔ s.ker = A * G ⊔ s.ker) : C = G ⊔ s.ker := by
  have w : (A.comap s) * C.comap s = (A.comap s) * G.comap s := by
    simpa only [comap_sup,comap_mul,Scheme.Hom.comap_ker_self,sup_bot_eq] using
      congrArg (fun N : X.IdealSheafData => N.comap s) a
  have l := congrArg (fun N : Z.IdealSheafData => N.map s) (c.mul_left_cancel w)
  simpa only [map_comap_of_isClosedImmersion,sup_eq_left.mpr h] using l

theorem recover (s : Z ⟶ X) [IsClosedImmersion s] (p : Y ⟶ X) [Flat p]
    {A C F : X.IdealSheafData} (G : Y.IdealSheafData)
    (c : (A.comap s).IsEffectiveCartier) (h : s.ker ≤ C)
    (b : F.comap s = A.comap s * C.comap s)
    (a : F.comap p ⊔ s.ker.comap p = A.comap p * G ⊔ s.ker.comap p) :
    C.comap p = G ⊔ s.ker.comap p := by
  have w : F ⊔ s.ker = A * C ⊔ s.ker := by
    rw [← map_comap_of_isClosedImmersion,← map_comap_of_isClosedImmersion,comap_mul,b]
  let j := pullback.fst p s
  have k : j.ker = s.ker.comap p := ker_fst_of_isClosedImmersion _ _
  have d : ((A.comap p).comap j).IsEffectiveCartier := by
    rw [← comap_comp,show j ≫ p = pullback.snd p s ≫ s from pullback.condition,comap_comp]
    exact c.comap _
  rw [← k]
  apply cancel_closed j d (k.le.trans (comap_mono _ h))
  rw [k,← a,← comap_mul,← comap_sup,← comap_sup,w]
end

end
end EPI.Incidence.Coble.ModifiedCentre
