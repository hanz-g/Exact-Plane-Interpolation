import EPI.TransverseCubic

/-! Write the displaced slow equation as the old sextic plus a multiple of the square of the nine-point cubic. The same correction works on first-order residuals. -/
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

theorem cancel_first (t : away v (q*q)) (f : R K) :
    ∃ c : K, f + c • (q*q) ∈ markedIdeal (v 0) ^ 1 := by
  refine ⟨-(eval (markCoordinate (v 0)) f / eval (markCoordinate (v 0)) (q*q)),mem_one.mpr ?_⟩
  rw [map_add,smul_eq_C_mul,map_mul,eval_C,neg_mul,div_mul_cancel₀ _ t,add_neg_cancel]

theorem square_order (t : Actual v nine q) {i : Ten} (a : i ≠ 0) :
    q*q ∈ markedIdeal (v i) ^ 2 := by
  have b := (mem_sections.mp (square_away t).1).2 i
  simpa [ordersOf,twiceNine,systemClass,a] using b

theorem square_degree (t : Actual v nine q) : (q*q).totalDegree ≤ 6 :=
  (mem_sections.mp (square_away t).1).1

theorem plus_square (t : Actual v nine q) (h : p.totalDegree ≤ 6) (c : K) :
    (p + c • (q*q)).totalDegree ≤ 6 := by
  rw [smul_eq_C_mul]
  apply (totalDegree_add _ _).trans
  refine max_le h ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C,zero_add]
  exact square_degree t

theorem slow_form (d : SameNine v v₁) (a : j ∈ sections v J) (b : j ≠ 0)
    (t : Actual v₁ nine q) (l : away v (q*q)) :
    ∃ c : K, j + c • (q*q) ∈ sections v₁ slow ∧ j + c • (q*q) ≠ 0 := by
  obtain ⟨c,u⟩ := cancel_first (away_square t) j
  refine ⟨c,mem_sections.mpr ⟨plus_square t (mem_sections.mp a).1 c,fun i => ?_⟩,sub_square a b l c⟩
  by_cases e : i = 0
  · subst i
    exact u
  have k : j ∈ markedIdeal (v₁ i) ^ 2 := by rw [d i e];exact (mem_sections.mp a).2 i
  rw [show ordersOf slow i = 2 by simp [ordersOf,slow,systemClass,e],smul_eq_C_mul]
  exact Ideal.add_mem _ k (Ideal.mul_mem_left _ _ (square_order t e))

end
end EPI.Incidence.Coble.Transverse
