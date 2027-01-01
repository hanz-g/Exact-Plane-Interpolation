import EPI.NormalArcSeries

/-! An honest marked arc with arbitrary prescribed velocity, obtained from straight paths of the ten points. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

variable {d m n : ℕ} {P : K × K} {Q : L × L} {U : Vec K}

variable {σ : PowerSeries K →+* L}

variable {u : Motion K} {x dx : K} {h : Function.Injective σ}
open EPIShared.ActualAtSitesMatrix Module

def path (σ : PowerSeries K →+* L) (x dx : K) : L :=
  σ (PowerSeries.C x + PowerSeries.X * PowerSeries.C dx)

theorem path_lead (h : Function.Injective σ) (x dx : K) :
    Lead (seriesArc h) x dx (path σ x dx) := by
  refine ⟨PowerSeries.C x + PowerSeries.X * PowerSeries.C dx,?_,rfl⟩
  change jet (PowerSeries.constantCoeff _) (PowerSeries.coeff (0+1) _) = _
  simp

def linearArc (σ : PowerSeries K →+* L) (v : Ten → K × K) (u : Motion K) : Ten → L × L :=
  fun i => (path σ (v i).1 (u i 0),path σ (v i).2 (u i 1))

theorem line_motion (h : Function.Injective σ) (v : Ten → K × K) (u : Motion K) :
    ArcMotion (seriesArc h) v (linearArc σ v u) u := by
  intro i j
  fin_cases j
  · exact path_lead h _ _
  · exact path_lead h _ _

def FixedNine (u : Motion K) : Prop := ∀ i, i ≠ 0 → u i = 0

theorem fixed_nine (σ : PowerSeries K →+* L) (v : Ten → K × K) (s : FixedNine u)
    {i : Ten} (t : i ≠ 0) : linearArc σ v u i = extendPoints (σ.comp PowerSeries.C) v i := by
  simp [linearArc,path,s i t,extendPoints]

end
end EPI.Incidence.Coble.Normal
