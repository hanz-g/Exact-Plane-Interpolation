import EPIPaperIModifiedOff

/-! The old closed fibre and the geometric generic fibre are disjoint, also on the marked surface. -/
namespace EPI.Incidence.Coble.ModifiedFamily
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

attribute [local instance 2100] Field.toCommRing
open EPI.Incidence.Coble.FiberEquation

theorem distinct (x : SpecOf (Geometric K)) (y : SpecOf K) :
    PlaneBase.ofRing (genericMap K) x ≠ PlaneBase.ofRing (PowerSeries.constantCoeff (R := K)) y := by
  intro h
  change PrimeSpectrum (Geometric K) at x
  change PrimeSpectrum K at y
  change PrimeSpectrum.comap (genericMap K) x = PrimeSpectrum.comap PowerSeries.constantCoeff y at h
  have u : PowerSeries.X ∈ (PrimeSpectrum.comap (genericMap K) x).asIdeal := by
    rw [h,PrimeSpectrum.comap_asIdeal,Ideal.mem_comap,PowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  have n : (genericMap K) PowerSeries.X ≠ 0 := by
    rw [← map_zero (genericMap K)]
    exact (generic_inj K).ne PowerSeries.X_ne_zero
  exact Ideal.notMem_of_isUnit (PrimeSpectrum.asIdeal x) (isUnit_iff_ne_zero.mpr n) u

theorem avoids (V : Cover T s) (h : Over W PowerSeries.constantCoeff (specialList e) t)
    {g : Surface (coordsOf v) ⟶ Surface W} (a : Over W (genericMap K) (coordsOf v) g)
    (x : Surface (coordsOf v)) : g x ∉ (alphaActualSecondCenter V t).support := by
  have := alpha_actual_old_fibre_closed h
  let i := (FiberEquation.center V).subschemeι
  suffices g x ∉ (↑(i ≫ t).ker.support : Set (Surface W)) from this
  rw [Scheme.Hom.support_ker,(IsClosedImmersion.isClosedEmbedding (i ≫ t)).isClosed_range.closure_eq]
  rintro ⟨y,hy⟩
  apply distinct (family (coordsOf v) x) (family (specialList e) (i y))
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,← a.square.w,← h.square.w,
    Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,← hy,Scheme.Hom.comp_apply]
  rfl

end
end EPI.Incidence.Coble.ModifiedFamily
