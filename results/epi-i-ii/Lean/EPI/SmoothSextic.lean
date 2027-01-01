import EPI.SmoothAssign

/-! First prescribe the ten values and the first two partials using a quartic. Then use the nine invertible Hessians to prescribe the two remaining partials at each of the other marks. -/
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


theorem correct_jet {P : K × K} {r : R K} (h : SplitPolar P j)
    (l : j ∈ markedIdeal P ^ 2) (t : p - r ∈ markedIdeal P ^ 1) :
    ∃ a, p + direction a j - r ∈ markedIdeal P ^ 2 := by
  have z : r-p ∈ markedIdeal P ^ 1 := by simpa only [neg_sub] using Submodule.neg_mem _ t
  obtain ⟨a,b⟩ := realizes h l z
  change r - p - direction a j ∈ markedIdeal P ^ 2 at b
  refine ⟨a,?_⟩
  rw [show p + direction a j - r = -(r - p - direction a j) by ring]
  exact Submodule.neg_mem _ b

theorem assign_marks [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (r : LocalData K) :
    ∃ (p : R K) (dx : Motion K), p.totalDegree ≤ 4 ∧ dx 0 = 0 ∧
      ∀ i, p + direction (dx i) (affine F) - r i ∈ markedIdeal (site (point e) i) ^ 2 := by
  obtain ⟨p,h,q⟩ := full_fill (quartic_full e) r
  rw [mem_restrictTotalDegree] at h
  have b := (affine_sextic e l).1
  have k (i : Ten) : ∃ a : Fin 2 → K, (i = 0 → a = 0) ∧
      p + direction a (affine F) - r i ∈ markedIdeal (site (point e) i) ^ 2 := by
    by_cases z : i = 0
    · subst i
      refine ⟨0,fun _ => rfl,?_⟩
      rw [show direction 0 (affine F) = 0 by simp [direction],add_zero]
      exact q 0
    have d : p - r i ∈ markedIdeal (site (point e) i) ^ 1 := by
      simpa [ordersOf,Cusp.quartic,systemClass,z] using q i
    obtain ⟨a,y⟩ := correct_jet (split_polar e l i) (b.order i).1 d
    exact ⟨a,fun j => (z j).elim,y⟩
  choose dx t u using k
  exact ⟨p,dx,h,t 0 rfl,u⟩

theorem prescribe_sextic [CharZero K] [IsAlgClosed K] (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (y : SexticRows → K) :
    ∃ (p : R K) (dx : Motion K), p.totalDegree ≤ 4 ∧ dx 0 = 0 ∧
      changeTest (site (point e)) J (affine F) p dx = y := by
  obtain ⟨r,rfl⟩ := local_onto (site (point e)) J y
  obtain ⟨p,dx,h,t,q⟩ := assign_marks e l r
  exact ⟨p,dx,h,t,jets_same q⟩

end
end EPI.Incidence.Coble.Smoothing
