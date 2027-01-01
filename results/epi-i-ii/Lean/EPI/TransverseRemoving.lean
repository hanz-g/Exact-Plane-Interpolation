import EPI.TransverseObstruction

/-! For the slow obstruction all first-site conditions can be removed by the cubic square. The velocity of the cubic square itself is always absorbed. -/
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

theorem repair (k : Actual v nine q) (d : p.totalDegree ≤ 6)
    (r : ∀ i, i ≠ 0 → p - B₀ i ∈ markedIdeal (v i) ^ 2) :
    Normal.obstruction v slow B₀ = 0 := by
  obtain ⟨c,b⟩ := cancel_first (away_square k) (p - B₀ 0)
  apply obstruct_iff.mpr
  refine ⟨p + c • (q*q),?_,fun i => ?_⟩
  · rw [mem_restrictTotalDegree]
    exact plus_square k d c
  rw [add_sub_right_comm]
  by_cases h : i = 0
  · subst i
    exact b
  rw [show ordersOf slow i = 2 by simp [ordersOf,slow,systemClass,h],smul_eq_C_mul]
  exact Ideal.add_mem _ (r i h) (Ideal.mul_mem_left _ _ (square_order k h))

theorem ignore_first (k : Actual v₁ nine q) (d : SameNine v v₁)
    (r : Normal.obstruction v J B₀ = 0) :
    Normal.obstruction v₁ slow B₀ = 0 := by
  obtain ⟨p,b,u⟩ := obstruct_iff.mp r
  rw [mem_restrictTotalDegree] at b
  exact repair k (p:=p) b (fun i a => by rw [d i a];exact u i)

theorem square_absorbed (k : Actual v nine q) (t : Full v nine) (dx : Motion K) :
    differential v slow (q*q) dx = 0 := by
  obtain ⟨p,b,r⟩ := full_fill t (velocityData q dx)
  rw [mem_restrictTotalDegree] at b
  have y : (q*p).totalDegree ≤ 6 := (totalDegree_mul _ _).trans
    (show q.totalDegree + p.totalDegree ≤ 3+3 from Nat.add_le_add (mem_sections.mp k.mem).1 b)
  change Normal.obstruction v slow (velocityData (q*q) dx) = 0
  apply repair k (p:=q*p+q*p) ((totalDegree_add _ _).trans (max_le y y))
  intro i a
  have h : ordersOf nine i = 1 := by simp [nine,ordersOf,systemClass,a]
  have g := (mem_sections.mp k.mem).2 i
  have l := r i
  rw [h] at g l
  have z : q*(p-velocityData q dx i) ∈ markedIdeal (v i) ^ 2 := by
    rw [pow_two]
    rw [pow_one] at g l
    exact Ideal.mul_mem_mul g l
  change q*p+q*p - direction (dx i) (q*q) ∈ _
  rw [direction_mul,add_sub_add_comm,← mul_sub]
  exact Ideal.add_mem _ z z

end
end EPI.Incidence.Coble.Transverse
