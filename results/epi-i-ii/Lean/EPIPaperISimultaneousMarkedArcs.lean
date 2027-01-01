import EPI.MarkedSliceResult
import EPI.ImplicitSeriesInverse

/-! I, end of §2. Arbitrary formal arcs in the normal coordinates of one
four-mark slice. The incidence equations have invertible derivative. The
actual maximal-minor ideals are computed over the whole DVR, without any
nilpotence assumption. -/
namespace EPI.Incidence.Coble.MarkedSlice
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet Module
open Image Bridge EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
open PowerSeries
variable {K : Type*} [Field K] {v : Ten → K × K} {f p : R K}
variable {H : Germ.Chart} {k : Ten × Fin 2} {S : Columns K}
variable {y : Axes (PowerSeries K)} {W : Variables → PowerSeries K}

theorem Adapted.series_target (h : Adapted v f p H k S) (t : y.small constantCoeff) :
    constantCoeff ∘ demand v f p H k S C y =
      Implicit.run (extended H k) 0 (coordinates v f p) := by
  have z := mulVec_map constantCoeff (S.left.map C) y.fast
  have u := mulVec_map constantCoeff (S.right.map C) y.slow
  rw [t.1,mulVec_zero] at z
  rw [t.2.1,mulVec_zero] at u
  rw [extended_read,Germ.read,fast_coordinates _ _ (mem_sections.mp h.fast_mem).1,
    slow_coordinates _ _ (mem_sections.mp h.slow_mem).1,marks_coordinates,
    tests_zero h.fast_mem,tests_zero h.slow_mem]
  funext i
  rcases i with _|i
  · change constantCoeff (C (position v k) + y.along) = position v k
    rw [map_add,constantCoeff_C,t.2.2,add_zero]
  rcases i with i|i|i
  · exact congrFun z i
  · exact congrFun u i
  exact constantCoeff_C _

def FormalLift (v : Ten → K × K) (f p : R K) (H : Germ.Chart)
    (k : Ten × Fin 2) (S : Columns K) (y : Axes (PowerSeries K))
    (W : Variables → PowerSeries K) : Prop :=
  constantCoeff ∘ W = coordinates v f p ∧ Represents v f p H k S constantCoeff C W y

theorem Adapted.formal_lift (h : Adapted v f p H k S) (t : y.small constantCoeff) :
    ∃! W, FormalLift v f p H k S y W := by
  obtain ⟨W,r,e⟩ := Implicit.prescribe _ _ h.regular.2.2 (h.series_target t)
  have a : ∀ z : Variables → PowerSeries K,
      Implicit.run (extended H k) X z = Implicit.run (extended H k) 0 z := by
    intro z
    rw [extended_read,extended_read]
  refine ⟨W,⟨e,(demand_iff e).mp ((a W).symm.trans r)⟩,?_⟩
  rintro W' ⟨e',g⟩
  exact Implicit.series_unique h.regular.2.1 e e'
    ((a W').trans (((demand_iff e').mpr g).trans r.symm))

theorem series_unit (x : PowerSeries K) (h : constantCoeff x ≠ 0) : IsUnit x :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

theorem FormalLift.ideals (l : FormalLift v f p H k S y W)
    (h : Adapted v f p H k S) :
    (universalJump fast).map (evaluateFamily (marksOf W)) = Ideal.span (Set.range y.fast) ∧
    (universalJump slow).map (evaluateFamily (marksOf W)) = Ideal.span (Set.range y.slow) := by
  rw [jump_eq,jump_eq]
  exact ⟨l.2.left.ideal (h.left.lift constantCoeff_C series_unit l.2.based.1)
    (series_unit _ (by rw [constantCoeff_C]; exact h.pivots.1)),
    l.2.right.ideal (h.right.lift constantCoeff_C series_unit l.2.based.1)
    (series_unit _ (by rw [constantCoeff_C]; exact h.pivots.2))⟩

end
end EPI.Incidence.Coble.MarkedSlice
