import EPI.OrderDrop
import EPI.StripIntervals
import EPI.DirectSections
import EPI.TenSmall
import EPI.Pell

/-! Simultaneous interpolation on the strip and propagation in degree. The
only square boundary outside the strip has multiplicity one. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩
open EPIShared.ActualAtSitesMatrix BiranII EPI.TenSmall EPI.Roster.Direct
variable {K : Type*} [Field K] {p : Fin 10 → K × K} {lo hi d m : ℕ}

theorem strip_of_square (hm : 1 < m) (hs : χ d m = 0) : Strip d m := by
  have h4 : (4 : ℤ) ≤ m := by
    by_contra! h
    have t := Sextic.small (Int.natCast_nonneg d) (Int.natCast_nonneg m) hs (by omega)
    omega
  have e := χ_twice d m
  rw [hs] at e
  have v : 3*(d : ℤ)+2 < 10*m := by
    by_contra! h
    have a := mul_le_mul (show 10*(m : ℤ)+1 ≤ 3*(d+1) by omega)
      (show 10*(m : ℤ)+4 ≤ 3*(d+2) by omega) (by omega) (by omega)
    nlinarith [mul_nonneg (show 0 ≤ (m : ℤ) by omega) (show 0 ≤ (m : ℤ)-4 by omega)]
  exact ⟨by omega,by omega,by nlinarith,by nlinarith⟩

theorem Interval.open_set (t : Interval lo hi) (K : Type*) [Field K] [CharZero K] :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      ∀ d m : ℕ, lo ≤ m → m < hi → Strip d m → OnTen K d m p (χ d m).toNat := by
  classical
  let D (a : Fin hi) : ℕ := if h : ∃ D : ℕ, Strip D a.val then h.choose + 1 else 0
  obtain ⟨P,hP,e⟩ := minimum_open (K := K) (fun a : Fin hi => orders a.val) D
  refine ⟨P,hP,fun p hp => ⟨(e p hp).1,fun d m hm hu hs => on_ten K (e p hp).1 ?_⟩⟩
  have ex : ∃ D : ℕ, Strip D m := ⟨d,hs⟩
  have u : D ⟨m,hu⟩ = d+1 := by
    change (if h : ∃ D : ℕ, Strip D m then h.choose + 1 else 0) = _
    rw [dite_eq_left ex,show ex.choose = d from Int.ofNat_injective (ex.choose_spec.unique hs)]
  have b := (e p hp).2 ⟨m,hu⟩
  rw [u] at b
  exact b.trans ((t m hm hu).eq hs)

theorem at_cutoff (e : OnTen K d m p (χ d m).toNat) :
    planeExact (orders m) p (d+1) := by
  rw [planeExact,length_eq,← χ_pospart]
  exact e.1

/-- Directions in which the same tested jet map controls another degree. -/
def Persists (d m D : ℕ) : Prop :=
  (D ≤ d ∧ χ d m ≤ 0) ∨ (d ≤ D ∧ 0 ≤ χ d m)

/-- Arbitrary weights may be raised in the injective case or lowered in
the surjective case, while the degree moves in the opposite direction. -/
def Extends (d m D : ℕ) (n : Fin 10 → ℕ) : Prop :=
  (D ≤ d ∧ χ d m ≤ 0 ∧ orders m ≤ n) ∨ (d ≤ D ∧ 0 ≤ χ d m ∧ n ≤ orders m)

theorem extend_mixed (e : OnTen K d m p (χ d m).toNat)
    {D : ℕ} {n : Fin 10 → ℕ} (h : Extends d m D n) : planeExact n p (D+1) := by
  have b := at_cutoff e
  rcases h with ⟨le,h,ord⟩|⟨le,h,ord⟩
  · rw [χ_nat] at h
    have j : tri (d+1) ≤ jetLength (orders m) := by rw [length_eq];omega
    have s := (space_empty _ p _).mp (b.trans (Nat.sub_eq_zero_of_le j))
    exact Orders.higher_exact ord p (Nat.succ_le_succ le) s
  · rw [χ_nat] at h
    have j : jetLength (orders m) ≤ tri (d+1) := by rw [length_eq];omega
    exact Orders.lower_exact ord p (Nat.succ_le_succ le) (space_onto _ p _ j b)

theorem propagate (inj : Function.Injective p) (e : OnTen K d m p (χ d m).toNat)
    {D : ℕ} (h : Persists d m D) : OnTen K D m p (χ D m).toNat := by
  apply on_ten K inj
  rw [χ_pospart,← length_eq]
  apply extend_mixed e
  rcases h with ⟨le,h⟩|⟨le,h⟩
  · exact Or.inl ⟨le,h,le_rfl⟩
  exact Or.inr ⟨le,h,le_rfl⟩

structure RangeFacts (hi : ℕ) (p : Fin 10 → K × K) : Prop where
  inj : Function.Injective p
  strip : ∀ d m : ℕ, m < hi → Strip d m → OnTen K d m p (χ d m).toNat
  persists : ∀ d m D : ℕ, m < hi → Strip d m → Persists d m D → OnTen K D m p (χ D m).toNat
  square : ∀ d m : ℕ, m < hi → χ d m = 0 →
    Function.Bijective (atSites (orders m) p (d+1)) ∧
      ∀ D, OnTen K D m p (χ D m).toNat

theorem Interval.facts (t : Interval 1 hi) (K : Type*) [Field K] [CharZero K] :
    principalGood (RangeFacts (K := K) hi) := by
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  obtain ⟨P,hP,e⟩ := common_open (K := K) (ι := Fin 10) (t.open_set K) (TenSmall.one_open K)
  refine ⟨P,hP,fun p hp => ?_⟩
  obtain ⟨⟨inj,b⟩,_,a⟩ := e p hp
  have c (d m : ℕ) (lt : m < hi) (z : Strip d m) := b d m (by have := z.2.1;omega) lt z
  refine ⟨inj,c,fun d m D lt z => propagate inj (c d m lt z),?_⟩
  intro d m lt hs
  have h : OnTen K d m p (χ d m).toNat := by
    by_cases g : 1 < m
    · exact c d m lt (strip_of_square g hs)
    apply on_ten K inj
    rw [χ_pospart]
    exact (a m (by omega) d).1
  refine ⟨bijective_of_square (at_cutoff h) ?_,fun D => propagate inj h ?_⟩
  · rw [length_eq]
    rw [χ_nat] at hs
    omega
  · unfold Persists
    omega

end
end EPI.Roster.Five
