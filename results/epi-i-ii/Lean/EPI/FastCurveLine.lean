import EPI.FastCurveFactors

/-! The coordinate line has order one at the distinguished point and misses the remaining nine nodes. -/
namespace EPI.Incidence.Coble.FastCurve
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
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
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}

theorem coordinate_ne (e : FieldOfDefinition →+* K) (i : Ten) (l : i ≠ 0) :
    (site (point e) i).1 ≠ 0 := by
  apply div_ne_zero _ (chart e i)
  change Term.atPoint (point e) (pointTerms (ordered i) 1) ≠ 0
  cases r : ordered i with
  | none => exact (l (reordered.injective r)).elim
  | some j => exact ((opens e).chart j).1

theorem coordinate_order : ExactOrder ((0,0) : K × K) (X 0) 1 := by
  refine ⟨homogeneous_at_zero (isHomogeneous_X _ _),?_⟩
  intro t
  have l := low t (Finsupp.single 0 1) (by simp)
  rw [unshift,coeff_X_same] at l
  exact one_ne_zero l

theorem coordinate_actual (e : FieldOfDefinition →+* K) :
    Actual (site (point e)) (systemClass 1 1 0) (X 0) := by
  refine ⟨X_ne_zero _,by simp [systemClass],fun i => ?_,fun i => ?_⟩
  · simp [systemClass];split <;> decide
  by_cases l : i = 0
  · subst i
    rw [first_site]
    exact coordinate_order
  simp only [systemClass,ordersOf,ite_eq_right l,Int.toNat_natCast]
  exact ⟨by simp,by rw [mem_one,eval_X];exact coordinate_ne e i l⟩

end
end EPI.Incidence.Coble.FastCurve
