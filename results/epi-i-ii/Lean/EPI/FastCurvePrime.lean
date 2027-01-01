import EPI.FastCurveEquality

/-! The generic degree-67 equation is prime with precisely the prescribed ten orders. This also excludes hidden exceptional components and degree loss at infinity. -/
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
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {y : Input → PowerSeries K} {a : Div} {h₀ : K} {p₀ : K × K}
variable {v' : Ten → L × L} {f' p' j' : R L} {a' : Div}
variable {b₀ : ℕ} {c₀ : K} {c' : L} {p₁ : L × L}
variable {S : Finset (Fin 9)} {δ : ℕ}
variable {i : Fin 9} {z : Pairs}
variable {W : Fin (m+1) → R K} {W' : Fin (m+1) → R L}
variable {b' : R L} {b₁ : R K}

variable {k : ℕ} {H₀ : H 3 K}
variable {Z : Fin (m+1) → R K} {α β : Seam.Rat K}
variable {Z' : Fin (m+1) → R L} {Q : Fin (m+1) → R K} {Q' : Fin (m+1) → R L}
variable {v₀ : Ten → Geometric K × Geometric K}
variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] [IsAlgClosed K] in
theorem actual_prime (c : Component v a) (l : 1 < a.1) (h : h0 v a = 1)
    (b : f ∈ sections v a) (z : f ≠ 0) : Actual v a f ∧ Prime f := by
  cases c with
  | atInfinity => exact (lt_irrefl (1:ℤ) l).elim
  | exceptional i => exact ((show ¬ (1:ℤ) < 0 by decide) l).elim
  | curve p q => exact actual_of_one h p q b z

theorem integral {j' f' g : R (Geometric K)}
    (u : Setup (seriesArc (generic_inj K)) e F v₀ j' f f')
    (h : h0 v₀ fast = 1) (b : g ∈ sections v₀ fast)
    (t : Coeff (standard K) (X 0 * (affine F)^11) g) : Coble.Integral v₀ fast := by
  refine ⟨h0_positive.mp (by rw [h];decide),?_,?_⟩
  · intro q
    exact (show (67:ℤ) ≠ 0 by decide) (congrArg Prod.fst q)
  intro a a' i r z
  rcases pieces u.marks h b t (affine_sextic e u.equation).2 i r z with l|l
  · exact Or.inl (u.no_split i r z l)
  exact Or.inr (u.no_split r i (z.trans (add_comm _ _)) l)

theorem prime (e : FieldOfDefinition →+* K)
    (l : Equation (point e) F) (a : Aligned (point e) (direction u (affine F)))
    (b : Center (point e) (affine F) u w g)
    (t : Solution (base (point e) (affine F) u w g) y) :
    Actual (marks (genericMap K) y) fast (fastForm (genericMap K) y) ∧
      Prime (fastForm (genericMap K) y) := by
  have h := (Rigidity.one e l a b (generic_inj K) t).1
  have z := t.joint b (generic_inj K) (affine_sextic e l).1 a
  have r := integral (solution_setup t b l a (generic_inj K)) h z.section_mem z.special
  exact actual_prime r.component (by decide) h z.section_mem z.nonzero

end
end EPI.Incidence.Coble.FastCurve
