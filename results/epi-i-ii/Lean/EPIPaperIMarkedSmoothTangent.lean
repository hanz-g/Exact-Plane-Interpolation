import EPIPaperIMarkedSmoothRows

/-! Tangent velocities are detected by the original ideal, without passage to its radical. -/
namespace EPI.Incidence.Coble.MarkedSmooth
noncomputable section
set_option autoImplicit false
open IsLocalRing MarkedSlice
open scoped KaehlerDifferential
variable {K P Q : Type*} [Field K] [CommRing P] [CommRing Q] {ι κ : Type*}

attribute [local instance] RingHom.ker_isPrime

open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Cusp EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve EPI.Incidence.Coble.Germ
open EPIOneMarkedRees EPI.PolynomialJet
open Image Bridge EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {v : Ten → K × K} {f p : R K} {a : Div} {d : ℕ}

def Tangent (v : Ten → K × K) (J : Ideal (Ambient K)) (w : Motion K) :=
  J ≤ RingHom.ker (varied v w)

theorem Rows.tangent {J : Ideal (Ambient K)} {x : Motion K → ι → K}
    (h : Rows v J x) (w : Motion K) : Tangent v J w ↔ x w = 0 := by
  obtain ⟨g,p,e⟩ := h
  have q : (RingHom.ker (move v w)).comap (enter v) = RingHom.ker (varied v w) := by
    ext a
    rw [Ideal.mem_comap,RingHom.mem_ker,move_in,RingHom.mem_ker]
  rw [Tangent,← q,← Ideal.map_le_iff_le_comap]
  change extend (atMarks v) J ≤ _ ↔ _
  rw [p,Ideal.span_le]
  constructor
  · intro m
    funext i
    have r := show move v w (g i) = 0 from m ⟨i,rfl⟩
    exact congrArg TrivSqZeroExt.snd ((e w i).symm.trans r)
  intro m
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,RingHom.mem_ker,e,m]
  rfl

end
end EPI.Incidence.Coble.MarkedSmooth
