import EPIOrderOneMore

/-! Remove just the order-n displacement of the marks. -/
namespace EPI.Incidence.Coble.ArcDifference
open EPI.Incidence.Marked hiding X
open Transverse PowerSeries Cusp Seam Smoothing FastCurve Germ
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal MarkedSlice
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K] {n : ℕ} {a : Div}
variable {v : Ten → K × K} {f : Bin K}

variable {b : Ten → PowerSeries K × PowerSeries K} {z : CoeffCol a → PowerSeries K}

def adjust (n : ℕ) (p : PowerSeries K) (x : K) : pairs K n :=
  ⟨(p-X^n*C x,p),by
    change X^n ∣ p - (p-X^n*C x)
    rw [sub_sub_cancel]
    exact dvd_mul_right _ _⟩

def changePair (n : ℕ) (b : Ten → PowerSeries K × PowerSeries K)
    (w : Motion K) : Ten → pairs K n × pairs K n :=
  fun i => (adjust n (b i).1 (w i 0),adjust n (b i).2 (w i 1))

def back (n : ℕ) (b : Ten → PowerSeries K × PowerSeries K) (w : Motion K) :=
  reduceMarks (left K n) (changePair n b w)

def same (n : ℕ) (p : PowerSeries K) : pairs K n :=
  ⟨(p,p),show X^n ∣ p - p by rw [sub_self]; exact dvd_zero _⟩

theorem adjust_snd (hn : 0 < n) (p : PowerSeries K) (x : K) :
    (tangent K hn (adjust n p x)).snd = x := by
  change coeff n (p - (p-X^n*C x)) = _
  rw [sub_sub_cancel,scale,constantCoeff_C]

theorem actual_velocity (hn : 0 < n) (w : Motion K) :
    velocity (reduceMarks (tangent K hn) (changePair n b w)) = w := by
  funext i j
  fin_cases j
  · exact adjust_snd hn _ _
  · exact adjust_snd hn _ _

theorem back_centre (hn : 0 < n) (w : Motion K) :
    reduceMarks constantCoeff (back n b w) = reduceMarks constantCoeff b := by
  funext i
  exact Prod.ext (centre hn (changePair n b w i).1).symm (centre hn (changePair n b w i).2).symm

theorem back_through (w : Motion K) (h : Through (a:=a) n b z) :
    Through (a:=a) n (back n b w) z := by
  let t := jetRows a (changePair n b w) (same n ∘ z)
  intro j
  have e := agreement (t j)
  change X^n ∣ (right K n ∘ t) j - (left K n ∘ t) j at e
  unfold t at e
  rw [jetRows_map,jetRows_map] at e
  exact (dvd_sub_right (h j)).mp e

theorem correct (hn : 0 < n) (hb : reduceMarks constantCoeff b = v)
    (hz : Seam.unpack (constantCoeff ∘ z) = f)
    (h : Through (a:=a) n b z) (w : Motion K) :
    Repairs (a:=a) n (back n b w) z ↔ leadingClass v a n b z = differential v a f w := by
  have c := (back_centre (b:=b) hn w).trans hb
  have d := difference (a:=a) hn (changePair n b w) (same n ∘ z) c hz
  rw [actual_velocity] at d
  change leadingClass v a n b z - leadingClass v a n (back n b w) z = _ at d
  rw [one_more c (back_through w h),← d]
  exact ⟨fun e => by rw [e,sub_zero],fun e => by
    rw [eq_sub_iff_add_eq,add_eq_left] at e
    exact e⟩

end
end EPI.Incidence.Coble.ArcDifference
