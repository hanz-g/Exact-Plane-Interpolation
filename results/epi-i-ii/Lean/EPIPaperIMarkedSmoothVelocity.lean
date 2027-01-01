import EPIPaperIMarkedSmoothMarks

/-! Every velocity of the ten points induces a homomorphism from the actual local coordinate ring. -/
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

def varied (v : Ten → K × K) (w : Motion K) : Ambient K →+* D K :=
  MvPolynomial.eval₂Hom (liftK K) (fun i => jet (position v i) (w i.1 i.2))

theorem varied_red (v : Ten → K × K) (w : Motion K) (a : Ambient K) :
    (varied v w a).fst = atMarks v a := by
  have q : (red K).comp (varied v w) = atMarks v := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,varied,MvPolynomial.eval₂Hom_C,atMarks,MvPolynomial.eval_C]
      rfl
    intro x
    rw [RingHom.comp_apply,varied,MvPolynomial.eval₂Hom_X',atMarks,MvPolynomial.eval_X]
    rfl
  exact DFunLike.congr_fun q a

def move (v : Ten → K × K) (w : Motion K) : Base v →+* D K :=
  (lift_motion (atMarks v) _ (varied_red v w)).choose

theorem move_in (w : Motion K) (a : Ambient K) : move v w (enter v a) = varied v w a :=
  (lift_motion (atMarks v) _ (varied_red v w)).choose_spec.1 _

theorem move_red (w : Motion K) (a : Base v) : (move v w a).fst = origin v a :=
  (lift_motion (atMarks v) _ (varied_red v w)).choose_spec.2 _

theorem move_x (w : Motion K) (j : Ten × Fin 2) :
    move v w (enter v (MvPolynomial.X j)) = jet (position v j) (w j.1 j.2) := by
  rw [move_in,varied,MvPolynomial.eval₂Hom_X']

theorem move_c (w : Motion K) (x : K) :
    move v w (algebraMap K (Base v) x) = liftK K x :=
  (move_in (v:=v) w (MvPolynomial.C x)).trans (MvPolynomial.eval₂Hom_C ..)

end
end EPI.Incidence.Coble.MarkedSmooth
