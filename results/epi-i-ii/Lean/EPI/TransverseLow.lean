import EPI.TransverseGeneric

/-! Vanishing conditions at the translated origin, over any commutative ring. This keeps the full infinitesimal first-order information. -/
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

def Low (n : ℕ) (P : Bin A) := ∀ d : Fin 2 →₀ ℕ, d.degree < n → P.coeff d = 0

theorem low_eq (P : Bin A) (n : ℕ) : Low n P ↔ pack n P = 0 := by
  constructor
  · intro t
    funext i
    exact t (slot i) (by rw [slot_degree];exact i.1.isLt)
  intro t d h
  obtain ⟨i,rfl⟩ := slot_exists h
  exact congrFun t i

theorem Low.relax (t : Low n P) (l : m ≤ n) : Low m P :=
  fun d k => t d (k.trans_le l)

theorem Low.mul (t : Low m P) (u : Low n Q) : Low (m+n) (P*Q) := by
  intro d l
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ a
  have y : i+j = d := Finset.mem_antidiagonal.mp a
  subst d
  rw [map_add] at l
  by_cases b : i.degree < m
  · exact mul_eq_zero_of_left (t i b) _
  exact mul_eq_zero_of_right _ (u j (by omega))

theorem Low.pow (t : Low m P) (n : ℕ) : Low (m*n) (P^n) := by
  induction n with
  | zero => simp [Low]
  | succ n r =>
    rw [pow_succ,mul_add,mul_one]
    exact r.mul t

theorem Low.summed {w : ι → Bin A} (s : Finset ι)
    (t : ∀ i, Low n (w i)) : Low n (∑ i ∈ s, w i) := by
  intro d k
  rw [coeff_sum]
  exact sum_eq_zero (fun i _ => t i d k)

end
end EPI.Incidence.Coble.Transverse
