import EPIPaperIMarkedSmoothSite
import EPIPaperIMarkedSmoothRows

/-! The first coefficients of the local determinantal generators are the marked obstruction classes in a cokernel basis. -/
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

def sense (h : Panel v a i M) (f : R K) : Motion K →ₗ[K] (Fin d → K) :=
  (LinearEquiv.ofBijective (classes v M) h.basis).symm.toLinearMap.comp
    (Transverse.differential v a f)

theorem sense_eq (h : Panel v a i M) (f : R K) (w : Motion K) :
    classes v M (sense h f w) = Transverse.differential v a f w :=
  (LinearEquiv.ofBijective (classes v M) h.basis).apply_symm_apply _

theorem read_panel (h : Panel v a i M) (m : f ∈ sections v a)
    (u : Resolved (family v) i (M.map (algebraMap K (Base v)))
      (algebraMap K (Base v) (pack _ f i)) z t) (w : Motion K) (j : Fin d) :
    move v w (t j) = eps (sense h f w j) := by
  have q := u.map (move v w)
  have e : (M.map (algebraMap K (Base v))).map (move v w) = M.map (liftK K) := by
    apply Matrix.ext
    exact fun r l => move_c (v:=v) w (M r l)
  rw [e,move_c] at q
  have b := h.first m (moving_base v w) q
  rw [moving_speed,← sense_eq h] at b
  have r := h.residue (dual_thick K) (moving_base v w) (rows_zero m) q
  exact TrivSqZeroExt.ext (congrFun r.2 j) (congrFun (h.basis.1 b).symm j)

end
end EPI.Incidence.Coble.MarkedSmooth
