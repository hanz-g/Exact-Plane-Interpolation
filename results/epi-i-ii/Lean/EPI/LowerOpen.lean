import EPI.LowerWindow
import EPI.StripApplication

/-! Vanishing below the strip for unequal orders after symmetrization.
A single principal open also supports all the uniform tests in the window. -/
namespace EPI.Roster.Five
open EPI.Sextic EPI.Sextic.Sample EPI.Roster.Rect Matrix Module LinearMap
noncomputable section
set_option autoImplicit false
local instance : Fact (Nat.Prime 1021) := ⟨prime⟩

open EPIShared.ActualAtSitesMatrix BiranII EPI.TenSmall EPI.Roster.Direct
open EPI.MarkedCenter EPI.ChartExtension
namespace Below
variable {M d m : ℕ}

theorem Complete.weighted (h : Complete M) (n : Fin 10 → ℕ)
    (hs : ∑ i, n i ≤ M) (g : 10*d^2 < (∑ i, n i)^2) :
    genericDim n (d+1) = 0 := by
  by_contra! e
  have w := PlaneProduct.symmetrize (Nat.pos_of_ne_zero e)
  rw [Fintype.card_fin,h _ _ hs (by nlinarith)] at w
  exact (Nat.lt_irrefl 0) w

variable {K : Type*} [Field K] {p : Fin 10 → K × K}

structure Window (M : ℕ) (p : Fin 10 → K × K) : Prop where
  inj : Function.Injective p
  minimum : ∀ n : Fin 10 → ℕ, ∀ d : ℕ, (∀ i, n i ≤ M) → d ≤ 4*M →
    planeDim n p (d+1) = genericDim n (d+1)

theorem window_open (K : Type*) [Field K] [CharZero K] (M : ℕ) :
    principalGood (Window (K := K) M) := by
  let α := (Fin 10 → Fin (M+1)) × Fin (4*M+1)
  let n (x : α) (i : Fin 10) := (x.1 i).val
  let D (x : α) := x.2.val + 1
  obtain ⟨P,hP,e⟩ := minimum_open (K := K) n D
  refine ⟨P,hP,fun p hp => ⟨(e p hp).1,fun a d b c => ?_⟩⟩
  exact (e p hp).2 ((fun i => ⟨a i,Nat.lt_succ_of_le (b i)⟩),⟨d,Nat.lt_succ_of_le c⟩)

theorem Window.uniform (v : Window M p) (h : Complete M) (hm : m ≤ M) (g : d^2 < 10*m^2) :
    OnTen K d m p 0 := by
  have a : d ≤ 4*M := by
    by_contra! l
    nlinarith [Nat.pow_le_pow_left l.le 2,Nat.pow_le_pow_left hm 2]
  exact on_ten K v.inj ((v.minimum _ _ (fun _ => hm) a).trans (h d m hm g))

theorem Window.weighted (v : Window M p) (h : Complete M) (n : Fin 10 → ℕ)
    (hs : ∑ i, n i ≤ M) (g : 10*d^2 < (∑ i, n i)^2) : planeDim n p (d+1) = 0 := by
  have a : d ≤ 4*M := by
    by_contra! l
    nlinarith [Nat.pow_le_pow_left l.le 2,Nat.pow_le_pow_left hs 2]
  have b (i : Fin 10) : n i ≤ M :=
    (Finset.single_le_sum (f:=n) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs
  exact (v.minimum n _ b a).trans (h.weighted n hs g)

end Below


namespace Below
open EPIShared.ActualAtSitesMatrix BiranII EPI.TenSmall EPI.Roster.Direct
open EPI.MarkedCenter EPI.ChartExtension
variable {M d m : ℕ} {K : Type*} [Field K] {p : Fin 10 → K × K}

/-- The weights can be balanced by any finite family of relabelings. -/
theorem Complete.balanced (h : Complete M) {α : Type*} [Fintype α]
    (n : Fin 10 → ℕ) (σ : α → Equiv.Perm (Fin 10)) (bal : ∀ j, ∑ i, n (σ i j) = m)
    (hm : m ≤ M) (g : (Fintype.card α * d)^2 < 10*m^2) : genericDim n (d+1) = 0 := by
  by_contra! e
  have b : ∀ i, 0 < genericDim (n ∘ σ i) (d+1) := by
    intro i
    rw [genericDim_rename]
    exact Nat.pos_of_ne_zero e
  have t := PlaneProduct.generic_product _ (fun _ => d) b
  have z : (fun j => ∑ i, (n ∘ σ i) j) = orders m := funext bal
  rw [z,Finset.sum_const,Finset.card_univ,smul_eq_mul] at t
  exact t.ne' (h _ _ hm g)

theorem Window.mixed (v : Window M p) (h : Complete M) (n : Fin 10 → ℕ)
    (hs : ∑ i, n i ≤ M) (g : 10*d^2 < (∑ i, n i)^2)
    {n' : Fin 10 → ℕ} (a : n ≤ n') :
    Function.Injective (atSites n' p (d+1)) ∧
      (letI := SheafSection.scalars (sheaf n' p) (coefficient (center p)) K
       finrank K (boundedSections n' p d) = 0) := by
  have u := Orders.higher_injective a p le_rfl
    ((space_empty _ p _).mp (v.weighted h n hs g))
  exact ⟨u,(bounded_dimension _ p d v.inj).trans ((space_empty _ _ _).mpr u)⟩

theorem with_strip {N : ℕ} (h : Interval 1 N) (K : Type*) [Field K] [CharZero K] (M : ℕ) :
    principalGood fun p : Fin 10 → K × K => Window M p ∧ RangeFacts N p := by
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  exact common_open (window_open K M) (h.facts K)

end Below

end
end EPI.Roster.Five
