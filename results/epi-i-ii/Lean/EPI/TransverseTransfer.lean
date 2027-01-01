import EPI.TransverseRemoving

/-! Transfer a prescribed old sextic obstruction to the actual slow obstruction. Changes of the first mark have no contribution. -/
namespace EPI.Incidence.Coble.Transverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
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
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {X₀ z : Input → K} {dx : Motion K} {w₀ : Ten → D K × D K}
variable {s' : Data (D K)} {Y : Output → K}
variable {Q : Bin A} {W G : Levels → Bin A}
variable {D₀ : Ten → Bin A}
open Deform
variable {p' : Bin (D K)}
variable {v₁ : Ten → K × K} {v' v₁' : Ten → L × L}
variable {q' j' : R L} {α : K} {dx' : Motion K}
variable {B₀ : LocalData K}

theorem velocity_plus (f p : R K) (c : K) (dx : Motion K) :
    velocityData (f + c • p) dx = velocityData f dx + c • velocityData p dx := by
  funext i
  change direction (dx i) (f + c • p) = direction (dx i) f + c • direction (dx i) p
  rw [smul_eq_C_mul,smul_eq_C_mul]
  have b : direction (dx i) (C c*p) = C c*direction (dx i) p := by
    rw [direction_mul]
    simp [direction]
  rw [← b]
  simp [direction,mul_add,sum_add_distrib]

theorem velocity_nine (k : Actual v nine q) (u : KeepNine dx dx') (j : R K) :
    differential v slow j dx' = differential v slow j dx := by
  change Normal.obstruction v slow (velocityData j dx') = Normal.obstruction v slow (velocityData j dx)
  rw [← sub_eq_zero,← map_sub]
  apply repair k (p:=0) (by simp)
  intro i d
  change 0 - (direction (dx' i) j - direction (dx i) j) ∈ _
  rw [u i d,sub_self,sub_zero]
  exact Ideal.zero_mem _

theorem transfer (k : Actual v₁ nine q) (t : Full v₁ nine)
    (d : SameNine v v₁) (u : KeepNine dx dx') (c : K)
    (r : differential v J j dx = Normal.obstruction v J B₀) :
    differential v₁ slow (j + c • (q*q)) dx' = Normal.obstruction v₁ slow B₀ := by
  rw [velocity_nine k u]
  change Normal.obstruction v₁ slow (velocityData (j + c • (q*q)) dx) = _
  rw [velocity_plus,map_add,map_smul]
  have e : Normal.obstruction v₁ slow (velocityData (q*q) dx) = 0 := square_absorbed k t dx
  rw [e,smul_zero,add_zero,← sub_eq_zero,← map_sub]
  apply ignore_first k d
  rw [map_sub,sub_eq_zero]
  exact r

theorem slow_kernel (k : Actual v₁ nine q) (t : Full v₁ nine)
    (d : SameNine v v₁) (u : KeepNine dx dx') (c : K) (r : Realize v J j dx 0) :
    differential v₁ slow (j + c • (q*q)) dx' = 0 := by
  have l : differential v J j dx = Normal.obstruction v J 0 := by
    rw [r.obstruct,map_zero,map_zero]
  rw [transfer k t d u c l,map_zero]

end
end EPI.Incidence.Coble.Transverse
