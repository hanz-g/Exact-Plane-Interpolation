import EPI.FastCurvePieces
import EPI.FastCurveLine

/-! Each of the nine old nodes can lose one multiplicity on precisely one side of a hypothetical decomposition. -/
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
variable {S : Finset (Fin 9)} {δ : ℕ}

def indexOf (i : Fin 9) : Ten := (Equiv.ofBijective ordered reordered).symm (some i)

theorem ordered_index (i : Fin 9) : ordered (indexOf i) = some i :=
  (Equiv.ofBijective ordered reordered).apply_symm_apply _

theorem index_ne (i : Fin 9) : indexOf i ≠ 0 := by
  intro s
  have e := ordered_index i
  rw [s] at e
  contradiction

theorem cases_index (i : Ten) : i = 0 ∨ ∃ k, i = indexOf k := by
  cases e : ordered i with
  | none => exact Or.inl (reordered.injective e)
  | some j => exact Or.inr ⟨j,reordered.injective (e.trans (ordered_index j).symm)⟩

structure Shape (a : Div) (m δ : ℕ) (S : Finset (Fin 9)) : Prop where
  degree : a.1 = 6*(m:ℤ) + δ
  first : a.2 0 = 2*(m:ℤ) + δ
  other : ∀ i, a.2 (indexOf i) = 2*(m:ℤ) - (if i ∈ S then 1 else 0)

theorem Shape.empty (b : Shape a 0 0 ∅) : a = 0 := by
  refine Prod.ext (by simpa using b.degree) (funext fun i => ?_)
  rcases cases_index i with rfl|⟨k,rfl⟩
  · simpa using b.first
  simpa using b.other k

theorem special_bound (t : MarkedPair π v v') (l : SpecializesTo π v' a f)
    (g : Effective v' a) (y : Actual v a' f) :
    a'.1 ≤ a.1 ∧ ∀ i, a.2 i ≤ a'.2 i := by
  obtain ⟨_,b,h⟩ := l
  obtain ⟨c,r⟩ := mem_sections.mp (reduce_mem h t b)
  refine ⟨by rw [← y.degree];have := g.1;omega,fun i => ?_⟩
  have h := (y.order i).le (r i)
  unfold ordersOf at h
  have := y.positive i
  omega

end
end EPI.Incidence.Coble.FastCurve
