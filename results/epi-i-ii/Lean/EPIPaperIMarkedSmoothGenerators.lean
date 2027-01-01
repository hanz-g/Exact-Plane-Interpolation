import EPIPaperIMarkedSmoothReadPanel

/-! Scheme-theoretic local equations for the whole maximal-minor ideal, including its nilpotent tests. -/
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

variable {i : CoeffCol a} {M : Complement K a d}
variable {z : CoeffCol a → Base v} {t : Fin d → Base v}

theorem generators (h : Panel v a i M) (m : f ∈ sections v a)
    (c : pack _ f i ≠ 0) : Rows v (locus K a) (sense h f) := by
  have k := h.lift (origin_c v) (fun x => unit (atMarks v) x (atMarks_surj v)) (base_point v)
  obtain ⟨z,t,p⟩ := resolve k.2 (algebraMap K (Base v) (pack _ f i))
  exact ⟨t,(local_locus v a).trans (p.ideal k ((isUnit_iff_ne_zero.mpr c).map _)),
    read_panel h m p⟩

end
end EPI.Incidence.Coble.MarkedSmooth
