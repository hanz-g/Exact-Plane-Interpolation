import EPI.SmoothSeries

/-! Pass to any extension of the Laurent field. The actual displacement has the chosen first coefficient and the lifted equation meets all the simultaneous jet conditions. -/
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


variable {y : Input → PowerSeries K}

def displacement (σ : PowerSeries K →+* L) (y : Input → PowerSeries K) :=
  move (σ PowerSeries.X) (generic σ y).velocity

def marks (σ : PowerSeries K →+* L) (y : Input → PowerSeries K) :=
  Function.update (generic σ y).sites 0 (displacement σ y)

theorem first_displacement {z : K} {c : L} (a : Function.Injective σ)
    (l : Related (seriesPlace a) z c) :
    Lead (seriesArc a) 0 z (σ PowerSeries.X * c) := by
  obtain ⟨p,h,rfl⟩ := l
  refine ⟨PowerSeries.X * p,?_,map_mul _ _ _⟩
  change jet (PowerSeries.constantCoeff _) (PowerSeries.coeff (0+1) _) = _
  rw [map_mul,PowerSeries.constantCoeff_X,zero_mul,PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]
  exact congrArg (jet 0) h

theorem Solution.velocity (t : Solution s y) (k : Bounded s) (a : Function.Injective σ) (i) :
    Lead (seriesArc a) 0 (s.velocity i) (markCoordinate (displacement σ y) i) := by
  rw [displacement,move_coord]
  exact first_displacement a ((t.specializes k a).velocity i)

theorem Solution.lifted (t : Solution (base x j u w g) y) (k : Center x j u w g)
    (a : Function.Injective σ) :
    let q := generic σ y
    Lifted (seriesPlace a) x j w q.sites (displacement σ y) (σ PowerSeries.X)
      q.sextic (secant (σ PowerSeries.X) q.velocity q.sextic) q.layers q.aux := by
  intro q
  have h := t.specializes k.bound a
  have d : Bounded q := decode_bound _
  obtain ⟨l,b⟩ := (total_zero _ _).mp (t.satisfies σ)
  exact ⟨k.line,h.marks,d.origin,⟨PowerSeries.X,PowerSeries.constantCoeff_X,rfl⟩,h.equation,
    member d l,h.layers,layers_member d l,displaced _ _ _,(near_zero d _).mp b⟩

theorem Solution.curves [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    (t : Solution (base (point e) j u w g) y) (k : Center (point e) j u w g)
    (a : Function.Injective σ) (b : Actual (site (point e)) J j)
    (l : Aligned (point e) (direction u j)) :
    Effective (marks σ y) fast ∧ CuspFiber (seriesPlace a) (point e) (marks σ y) :=
  (t.lifted k a).fiber (arc:=seriesArc a) (U:=u) b (t.velocity k.bound a) l

end
end EPI.Incidence.Coble.Smoothing
