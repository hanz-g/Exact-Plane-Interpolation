import EPIPaperIMarkedSmoothVelocity

/-! The local family specializes to the given marks and its dual reduction has the prescribed velocity. -/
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

theorem origin_c (v : Ten → K × K) (x : K) :
    origin v (algebraMap K (Base v) x) = x :=
  (value_map (atMarks v) (MvPolynomial.C x)).trans (MvPolynomial.eval_C _)

theorem moving_base (v : Ten → K × K) (w : Motion K) :
    reduceMarks (red K) (reduceMarks (move v w) (family v)) = v := by
  apply Eq.trans _ (base_point v)
  funext i
  exact Prod.ext (move_red _ _) (move_red _ _)

theorem moving_speed (v : Ten → K × K) (w : Motion K) :
    velocity (reduceMarks (move v w) (family v)) = w := by
  funext i j
  fin_cases j
  · exact congrArg TrivSqZeroExt.snd (move_x (v:=v) w (i,0))
  · exact congrArg TrivSqZeroExt.snd (move_x (v:=v) w (i,1))

end
end EPI.Incidence.Coble.MarkedSmooth
