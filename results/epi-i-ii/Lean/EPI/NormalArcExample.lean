import EPI.NormalArcExclusion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The chosen complex sample with an explicit geometric Laurent-series generic field. The other nine markings remain constant. -/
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

variable {j ℓ : R K} {F : H 3 K}

variable [CharZero K] [IsAlgClosed K] {A : Arc p}

abbrev Geometric (K : Type*) [Field K] := AlgebraicClosure (Laurent K)

def genericMap (K : Type*) [Field K] : PowerSeries K →+* Geometric K :=
  (algebraMap (Laurent K) (Geometric K)).comp (algebraMap (PowerSeries K) (Laurent K))

theorem generic_inj (K : Type*) [Field K] : Function.Injective (genericMap K) :=
  (algebraMap (Laurent K) (Geometric K)).injective.comp (laurent_inj K)

def standard (K : Type*) [Field K] : Place (PowerSeries K) K (Geometric K) :=
  seriesPlace (generic_inj K)

theorem geometric (e : FieldOfDefinition →+* K) :
    ∃ w u, FixedNine u ∧ ArcMotion (seriesArc (generic_inj K)) (site (point e)) w u ∧
      CuspFiber (standard K) (point e) w := by
  obtain ⟨u,b,h⟩ := one_moving e (generic_inj K)
  exact ⟨_,u,b,line_motion _ _ _,h⟩

theorem complex :
    ∃ w u, FixedNine u ∧ ArcMotion (seriesArc (generic_inj ℂ)) (site (marked ℂ)) w u ∧
      CuspFiber (standard ℂ) (marked ℂ) w :=
  geometric _

end
end EPI.Incidence.Coble.Normal
