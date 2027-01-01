import EPIPaperIMarkedSmoothGenerators
import EPIPaperIMarkedSmoothTangent

/-! The two local determinantal systems have precisely the marked differentials as their normal coordinates. -/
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

variable {H : Germ.Chart} {k : Ten × Fin 2} {S : Columns K}

theorem tangent_iff {i : CoeffCol a} {M : Complement K a d}
    (h : Panel v a i M) (m : f ∈ sections v a) (c : pack _ f i ≠ 0) (w : Motion K) :
    Tangent v (locus K a) w ↔ Transverse.differential v a f w = 0 := by
  rw [(generators h m c).tangent,← sense_eq h]
  exact ⟨fun z => by rw [z,map_zero],fun r => h.basis.1 (r.trans (map_zero _).symm)⟩

theorem equations (h : Adapted v f p H k S) :
    Rows v (locus K fast) (sense h.left f) ∧ Rows v (locus K slow) (sense h.right p) :=
  ⟨generators h.left h.fast_mem h.pivots.1,generators h.right h.slow_mem h.pivots.2⟩

theorem simultaneous (h : Adapted v f p H k S) (m : Function.Surjective (jointMap v f p))
    (x : Fin 10 → K) (y : Fin 1 → K) :
    ∃ w, sense h.left f w = x ∧ sense h.right p w = y := by
  obtain ⟨w,g⟩ := m (classes v S.left x,classes v S.right y)
  exact ⟨w,h.left.basis.1 ((sense_eq _ _ _).trans (congrArg Prod.fst g)),
    h.right.basis.1 ((sense_eq _ _ _).trans (congrArg Prod.snd g))⟩

end
end EPI.Incidence.Coble.MarkedSmooth
