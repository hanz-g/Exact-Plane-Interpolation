import EPI.QuartetPower
import EPI.Four
import EPI.NineGrowth

/-! The order-m four-point system in the actual jet model, in all cutoffs. -/
namespace EPI.Quartet
open EPIOneMarkedRees EPI.PolynomialJet EPI.MarkedCenter EPI.PlaneLine BiranII
open MvPolynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {a b c d : K × K} {m : ℕ} {f g : R K}

open EPIShared.ActualAtSitesMatrix LinearMap

def sites (a b c d : K × K) : Fin 4 → K × K := ![a,b,c,d]
def orders (m : ℕ) : Fin 4 → ℕ := fun _ => m

theorem fits_iff : Fits a b c d m f ↔ ∀ i, f ∈ markedIdeal (sites a b c d i) ^ orders m i := by
  constructor
  · intro h i
    fin_cases i
    · exact h.one
    · exact h.two
    · exact h.three
    · exact h.four
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩

theorem length_eq (m : ℕ) : jetLength (orders m) = 4*tri m := by
  simp [jetLength,orders]

theorem length_low (m : ℕ) : jetLength (orders m) = tri (2*m) + m := by
  rw [length_eq]
  nlinarith [tri_double m,tri_double (2*m)]

theorem length_high (m : ℕ) : tri (2*m+1) = jetLength (orders m) + (m+1) := by
  rw [length_low,tri_step]
  omega

theorem threshold (m : ℕ) : BiranII.critical (jetLength (orders m)) (2*m) := by
  constructor
  · exact (length_low m).symm ▸ Nat.le_add_right _ _
  · rw [length_high];omega

theorem gap {ι : Type*} [Fintype ι] {n : ι → ℕ} {p : ι → K × K} {k : ℕ}
    (small : ∀ g : R K, (∀ i, g ∈ markedIdeal (p i) ^ n i) → g.totalDegree < k → g = 0)
    (hk : tri k ≤ jetLength n) : planeExact n p k := by
  apply planeExact_of_injective _ hk
  cases k with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ k =>
    apply ker_eq_bot.mp
    rw [ker_eq_bot']
    intro x hx
    apply polynomial_injective K (k+1)
    rw [map_zero]
    exact small _ ((atSites_iff_ideal x n p).mp hx) (Nat.lt_succ_of_le (polynomial_degree x))

theorem lower (h : General a b c d) (m : ℕ) : planeExact (orders m) (sites a b c d) (2*m) :=
  gap (fun _ u bnd => below h (fits_iff.mpr u) bnd) (threshold m).1

theorem span_le (h : General a b c d) (m : ℕ) :
    system (orders m) (sites a b c d) (2*m) ≤ range (binary (P a b c d) (Q a b c d) m) := by
  intro g hg
  obtain ⟨bnd,u⟩ := (mem_system ..).mp hg
  obtain ⟨s,e⟩ := expand h (fits_iff.mpr u) bnd
  exact ⟨s,e.symm⟩

theorem span_rank (h : General a b c d) (m : ℕ) :
    finrank K (range (binary (P a b c d) (Q a b c d) m)) = m+1 := by
  rw [finrank_range_of_inj (independent h m)]
  simp

theorem upper (h : General a b c d) (m : ℕ) : planeExact (orders m) (sites a b c d) (2*m+1) := by
  apply le_antisymm _ (space_lower _ _ _)
  rw [← system_dimension,length_high,Nat.add_sub_cancel_left,← span_rank h m]
  exact Submodule.finrank_mono (span_le h m)

theorem all_degrees (h : General a b c d) (m : ℕ) :
    ∀ k, planeExact (orders m) (sites a b c d) k :=
  (all_cutoffs_iff (threshold m)).mpr ⟨lower h m,fun _ => upper h m⟩

theorem span_eq (h : General a b c d) (m : ℕ) :
    system (orders m) (sites a b c d) (2*m) = range (binary (P a b c d) (Q a b c d) m) := by
  apply Submodule.eq_of_le_of_finrank_le (span_le h m)
  rw [span_rank h,system_dimension,upper h m,length_high,Nat.add_sub_cancel_left]

theorem trace (h : General a b c d) (m : ℕ) :
    Function.Injective (traceAt (orders m) (sites a b c d) (2*m)) ∧
    finrank K (range (traceAt (orders m) (sites a b c d) (2*m))) = m+1 ∧
    codim (range (traceAt (orders m) (sites a b c d) (2*m))) = m := by
  have z := critical_trace (threshold m) (lower h m) (upper h m)
  rw [length_high,Nat.add_sub_cancel_left,length_low,Nat.add_sub_cancel_left] at z
  exact z

end
end EPI.Quartet
