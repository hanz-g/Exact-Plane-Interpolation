import EPIPaperIBlowupSquare

/-! On the native blowup the strict curve is an effective Cartier divisor and the original equation has the prescribed exceptional factor. -/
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

theorem regular_transport (F : A ≃+* B) {a : A} (h : IsRegular a) : IsRegular (F a) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro b c w
  obtain ⟨r,rfl⟩ := F.surjective b
  obtain ⟨s,rfl⟩ := F.surjective c
  dsimp only at w
  rw [← map_mul,← map_mul] at w
  exact congrArg F (h.left (F.injective w))

def Square.equation (q : Square S i) := q.ambient (onFace i S (divisor i S))

theorem Square.kernel (q : Square S i) (a : Entire S) :
    (restrictCurve S i).ker = Ideal.span {q.equation} := by
  ext z
  obtain ⟨b,rfl⟩ := q.ambient.surjective z
  rw [RingHom.mem_ker,q.compatible,map_eq_zero_iff _ q.strict.injective,
    Ideal.mem_span_singleton,Square.equation,map_dvd_iff,cut_zero a.base]

theorem Square.factor (q : Square S i) :
    surfacePull S i (whole S) = (surfacePull S i (scale i S)) ^ m * q.equation := by
  rw [← q.ambient_map,← q.ambient_map,Square.equation,← map_pow,← map_mul]
  exact congrArg q.ambient (surface_factor S i)

theorem Square.onto (q : Square S i) : Function.Surjective (restrictCurve S i) := by
  intro x
  obtain ⟨z,rfl⟩ := q.strict.surjective x
  obtain ⟨b,rfl⟩ := cut_surj S i z
  exact ⟨_,q.compatible b⟩

theorem cartier_native (a : Entire S) (i : Face) :
    Function.Surjective (restrictCurve S i) ∧
    ∃ d, IsRegular d ∧ (restrictCurve S i).ker = Ideal.span {d} ∧
      surfacePull S i (whole S) = (surfacePull S i (scale i S)) ^ m * d := by
  obtain ⟨q⟩ := square a i
  exact ⟨q.onto,q.equation,regular_transport (A:=Surface i S) (B:=SurfaceChart S i) q.ambient (cartier a.base a.leading i),
    q.kernel a,q.factor⟩

end
end EPI.Incidence.Coble.ModifiedChart
