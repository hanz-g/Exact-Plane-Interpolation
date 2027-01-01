import EPI.UpperSlope
import EPI.StrictWeights
import EPI.RayOpen

/-! One marking for all weights, all degrees and all specialization
arguments. The cone and strict weighted inequality work on this same marking. -/
namespace EPI.Ten
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m k : ℕ} {n : Fin 10 → ℕ}

structure VeryGeneral (p : Fin 10 → K × K) : Prop where
  inj : Function.Injective p
  minimum : ∀ (n : Fin 10 → ℕ) (D : ℕ), planeDim n p D = genericDim n D

theorem very_general (K : Type*) [Field K] [CharZero K] [Uncountable K] :
    ∃ p : Fin 10 → K × K, VeryGeneral p := by
  obtain ⟨p,i,g⟩ := minimum_all (K:=K) (ι:=Fin 10)
  exact ⟨p,i,g⟩

def Sections (n : Fin 10 → ℕ) (p : Fin 10 → K × K) (d N : ℕ) : Prop :=
  planeDim n p (d+1) = N ∧
    (letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
     finrank K (boundedSections n p d) = N)

namespace VeryGeneral
variable (a : VeryGeneral p)
include a

theorem sections {N : ℕ} (h : planeDim n p (d+1) = N) : Sections n p d N :=
  ⟨h,(bounded_dimension n p d a.inj).trans h⟩

theorem verified {N : ℕ} (b : Verified N) (h : m ≤ N) (d : ℕ) :
    OnTen K d m p (χ d m).toNat := by
  apply on_ten K a.inj
  refine (a.minimum (orders m) (d+1)).trans ?_
  rw [χ_pospart,← length_eq,genericDim_eq_iff]
  exact b m h _

theorem upper (h : 721*m+38 ≤ 228*d) : OnTen K d m p (χ d m).toNat :=
  on_ten K a.inj ((a.minimum (orders m) _).trans (Upper.cone h))

omit a in
theorem onto (e : OnTen K d m p (χ d m).toNat) (g : 0 ≤ χ d m)
    (l : n ≤ orders m) : Function.Surjective (atSites n p (d+1)) := by
  rw [χ_nat] at g
  exact lower_onto l p le_rfl (space_onto _ _ _ (by rw [length_eq];omega) (Five.at_cutoff e))

theorem upper_onto (h : 721*m+38 ≤ 228*d) (l : n ≤ orders m) :
    Function.Surjective (atSites n p (d+1)) :=
  onto (a.upper h) (Upper.cone_positive h) l

theorem upper_mixed (h : 721*m+38 ≤ 228*d) (l : n ≤ orders m) :
    Sections n p d (tri (d+1) - jetLength n) :=
  a.sections (planeExact_of_surjective (a.upper_onto h l))

theorem lower_mixed (nz : ∑ i, n i ≠ 0) (gap : 721*d ≤ 228 * ∑ i, n i) :
    Sections n p d 0 :=
  a.sections ((a.minimum n (d+1)).trans (PlaneProduct.weighted_closed n nz gap))

theorem total_lt (hd : 0 < d) (h : 0 < planeDim n p (d+1)) : 228 * ∑ i, n i < 721*d := by
  by_contra! g
  exact h.ne' (a.lower_mixed (by omega) g).1

end VeryGeneral

end
end EPI.Ten
