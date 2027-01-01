import EPIPaperIBlowupDivisor

/-! Inside the native surface chart, removing the parameter torsion requires only the single exponent m. The strict curve is t-regular. -/
namespace EPI.Incidence.Coble.ModifiedChart
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.Seam EPI.Incidence.Coble.ReesChange
open EPI.Incidence.Coble.SeamFlat EPI.Incidence.Coble.SeamAffine
open EPI.Incidence.Coble.Reconstruct EPI.Incidence.Coble.Overlap
open EPI.Incidence.Coble.NodeLocal EPI.Incidence.Coble.LocalDisk
open Polynomial
variable {K : Type*} [Field K] {m : ℕ} {S : Expansion K m} {i : Face}
variable {A B : Type*} [CommRing A] [CommRing B] {x y : A}

theorem native_saturation (a : Entire S) (i : Face) (z : SurfaceChart S i) :
    restrictCurve S i z = 0 ↔ ∃ n : ℕ, surfacePull S i (whole S) ∣
      (surfacePull S i (stepOnPlane K)) ^ n * z := by
  obtain ⟨q⟩ := square a i
  obtain ⟨v,rfl⟩ := q.ambient.surjective z
  rw [q.compatible,map_eq_zero_iff _ q.strict.injective,cut_saturation a,
    ← q.ambient_map,← q.ambient_map]
  simp only [← map_pow,← map_mul,map_dvd_iff]

theorem native_exponent (a : Entire S) (i : Face) (z : SurfaceChart S i) :
    restrictCurve S i z = 0 ↔ surfacePull S i (whole S) ∣
      (surfacePull S i (stepOnPlane K)) ^ m * z := by
  obtain ⟨q⟩ := square a i
  obtain ⟨v,rfl⟩ := q.ambient.surjective z
  rw [q.compatible,map_eq_zero_iff _ q.strict.injective,cut_sat a,
    ← q.ambient_map,← q.ambient_map,← map_pow q.ambient,← map_mul q.ambient,map_dvd_iff]

theorem native_step (a : Entire S) (i : Face) :
    IsRegular (curvePull S i (stepOnPlane K)) := by
  obtain ⟨q⟩ := square a i
  rw [← q.strict_map]
  exact regular_transport (A:=Curve S i) (B:=CurveChart S i) q.strict (a.regular_step i)

theorem colon (a : Entire S) (i : Face) :
    (restrictCurve S i).ker = Submodule.colon
      (Ideal.span {surfacePull S i (whole S)})
      (↑(Ideal.span {(surfacePull S i (stepOnPlane K)) ^ m}) : Set (SurfaceChart S i)) := by
  ext z
  rw [RingHom.mem_ker,native_exponent a,Ideal.mem_colon_span_singleton,
    Ideal.mem_span_singleton,mul_comm]

end
end EPI.Incidence.Coble.ModifiedChart
