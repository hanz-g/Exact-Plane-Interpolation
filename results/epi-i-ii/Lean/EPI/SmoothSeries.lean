import EPI.SmoothJacobian

/-! Actual power series solutions. Both the full integral polynomial equations and the original coefficient data are retained under specialization. -/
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


structure Solution (s : Data K) (y : Input → PowerSeries K) : Prop where
  center : PowerSeries.constantCoeff ∘ y = encode s
  equations : Implicit.run Smoothing.equations PowerSeries.X y = 0

theorem solve [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction u (affine F)))
    (b : Seed (point e) w r) (k : Center (point e) (affine F) u w g) :
    ∃ y, Solution (base (point e) (affine F) u w g) y := by
  obtain ⟨y,t,h⟩ := (smooth e l a b k).solve
  exact ⟨y,h,t⟩

variable {y : Input → PowerSeries K}

def generic (σ : PowerSeries K →+* L) (y : Input → PowerSeries K) := decode (σ ∘ y)

theorem Solution.specializes (t : Solution s y) (k : Bounded s)
    (a : Function.Injective σ) : Specializes (seriesPlace a) s (generic σ y) := by
  have v : (decode y).map PowerSeries.constantCoeff = s := by
    rw [decode_map,t.center,k.recover]
  have u : generic σ y = (decode y).map σ := (decode_map σ y).symm
  rw [u,← v]
  exact ⟨fun i => ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩,Deform.poly_from (seriesPlace a) _,
    fun _ => ⟨_,rfl,rfl⟩,fun _ => Deform.poly_from (seriesPlace a) _,
    fun _ => Deform.poly_from (seriesPlace a) _⟩

theorem Solution.satisfies (t : Solution s y) (σ : PowerSeries K →+* L) :
    (generic σ y).total (σ PowerSeries.X) = 0 := by
  rw [generic,← Smoothing.evaluate,← Implicit.run_map,t.equations]
  funext i
  simp

theorem Solution.integral (t : Solution s y) : (decode y).total PowerSeries.X = 0 :=
  (Smoothing.evaluate y PowerSeries.X).symm.trans t.equations

end
end EPI.Incidence.Coble.Smoothing
