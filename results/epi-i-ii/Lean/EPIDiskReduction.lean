import EPIPaperITwoConsecutiveKernels
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Identify the literal Hasse kernel over the truncated disk with the
finite coefficient space, preserving the residue. -/
namespace EPI.Incidence.Coble.TwoWeights.Disk
open EPI.Incidence.Coble.Normal PowerSeries Module
noncomputable section
set_option autoImplicit false
universe u
variable {K : Type u} [Field K]
open EPI.Incidence.Marked hiding X
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam MarkedSlice IntegralSpecialization
variable {D : Div} {b : Ten → PowerSeries K × PowerSeries K} {w : ℕ}

abbrev idealOf (K : Type u) [Field K] (w : ℕ) :=
  Ideal.span {(X : PowerSeries K)^(w+1)}

abbrev Base (K : Type u) [Field K] (w : ℕ) := PowerSeries K ⧸ idealOf K w

abbrev cut (K : Type u) [Field K] (w : ℕ) : PowerSeries K →+* Base K w :=
  Ideal.Quotient.mk (idealOf K w)

abbrev marks (b : Ten → PowerSeries K × PowerSeries K) (w : ℕ) :=
  reduceMarks (cut K w) b

theorem cut_zero (p : PowerSeries K) :
    cut K w p = 0 ↔ X^(w+1) ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def reduce (K : Type u) [Field K] (D : Div) (w : ℕ) :
    (CoeffCol D → PowerSeries K) →ₗ[K] (CoeffCol D → Base K w) :=
  LinearMap.pi fun i => (Ideal.Quotient.mkₐ K (idealOf K w)).toLinearMap.comp (LinearMap.proj i)

theorem projection (z : CoeffCol D → PowerSeries K) :
    reduce K D w z ∈ LinearMap.ker (jetRows D (marks b w)) ↔ z ∈ approxSpace D b w := by
  rw [LinearMap.mem_ker]
  change jetRows D (reduceMarks (cut K w) b) (cut K w ∘ z) = 0 ↔ _
  rw [← jetRows_map,funext_iff]
  exact forall_congr' fun _ => cut_zero _

theorem cut_eq (z u : CoeffCol D → PowerSeries K) :
    reduce K D w z = reduce K D w u ↔ packRows K D w z = packRows K D w u := by
  rw [← sub_eq_zero,← map_sub,← sub_eq_zero (a:=packRows K D w z),← map_sub]
  rw [rows_zero,funext_iff]
  constructor
  · intro h
    choose r hr using fun i => (cut_zero (w:=w) ((z-u) i)).mp (h i)
    exact ⟨r,funext hr⟩
  · rintro ⟨r,hr⟩ i
    rw [hr]
    exact (cut_zero _).mpr (dvd_mul_right _ _)

end
end EPI.Incidence.Coble.TwoWeights.Disk
