import EPI.SmoothVariation

/-! The global differential at every old point is the jet of the coefficient variation plus the directional derivative in the point velocity. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {z : Input → K} {dx : Motion K}

variable {j' : R L} {v' : Ten → L × L} {u' : Fin 2 → L} {w' : Levels → R L}
variable {dy : Levels → R K}


variable {dj : R K} {dw dg : Levels → R K} {a : Div}


def changeTest (v : Ten → K × K) (a : Div) (f p : R K) (dx : Motion K) :=
  localJets v a (Normal.derivative f p dx)

theorem test_formula (v : Ten → K × K) (a : Div) (f : R K) :
    tests a v f = jetMap v a f := by
  funext i
  rw [tests,atPoint_eq]
  rfl

theorem test_lead (h : Function.Injective σ) (v : Ten → K × K) (a : Div)
    (f p : R K) (dx : Motion K) (i : Row (ordersOf a)) :
    Lead (seriesArc h) (tests a v f i) (changeTest v a f p dx i)
      (tests a (linearArc σ v dx) (ray σ f p) i) := by
  rw [test_formula,test_formula]
  exact ray_developed h f p _ _ _ (line_motion h v dx i.1) (slot i.2)

def changes (s : Data K) (dx : Motion K) (dj : R K) (dw : Levels → R K) : Old → K :=
  Sum.elim (changeTest s.sites J s.sextic dj dx) (fun r =>
    changeTest s.sites (Seam.layer (r.1.val+1) 0) (s.layers r.1.succ) (dw r.1.succ) dx r.2)

theorem old_derivative (h : Function.Injective σ)
    (t : Tangent (seriesArc h) s (adjust σ s dx dj dw dg) z) :
    horizontal s z = changes s dx dj dw := by
  funext i
  apply lead_unique (t.old i)
  rcases i with i|⟨i,k⟩
  · exact test_lead h s.sites J s.sextic dj dx i
  exact test_lead h s.sites (Seam.layer (i.val+1) 0) _ _ dx k

theorem still (v : Ten → K × K) (a : Div) (f p : R K) :
    changeTest v a f p 0 = jetMap v a p := by
  funext i
  have e : Normal.derivative f p 0 i.1 = p := by simp [Normal.derivative,direction]
  change jetMap v a (Normal.derivative f p 0 i.1) i = _
  rw [e]

end
end EPI.Incidence.Coble.Smoothing
