import EPI.UpperPropagation

/-! All three parts of the degree axis give one interpolation theorem
on a single nonempty principal open. The interval parameters are
independent, to allow separate verification of the three ranges. -/
namespace EPI.Uniform
open EPI.Sextic EPI.Roster EPI.Roster.Direct EPI.TenSmall
open EPIShared.ActualAtSitesMatrix BiranII Module EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536

variable {K : Type*} [Field K] {p : Fin 10 → K × K}
variable {d m N R S T M : ℕ}

structure Facts (N : ℕ) (p : Fin 10 → K × K) : Prop where
  inj : Function.Injective p
  dimensions : ∀ m, m ≤ N → ∀ d : ℕ, OnTen K d m p (χ d m).toNat

theorem top_unreached (g : (d+3)^2 < 10*(m+1)^2) (hm : m < M) : d ≤ 4*M := by
  by_contra! h
  nlinarith [Nat.pow_le_pow_left (show m+1 ≤ M by omega) 2,
    Nat.pow_le_pow_left h.le 2,Nat.zero_le d,Nat.zero_le (M^2)]

theorem combine (lo : Five.Below.Complete R) (middle : Five.Interval 1 S)
    (top : Upper.Interval 0 T) (a : Five.Below.Window M p)
    (r : m ≤ R) (s : m < S) (t : m < T) (h : m < M) (d : ℕ) :
    OnTen K d m p (χ d m).toNat := by
  rcases lt_or_gt_of_ne (Upper.nonsquare (d+3) (m+1) (by omega)) with u|u
  · apply on_ten K a.inj
    refine (a.minimum (orders m) d (fun _ => h.le) (top_unreached u h)).trans ?_
    refine le_antisymm ?_ (ten_lower d m)
    by_cases z : m = 0
    · obtain ⟨_,⟨x,hx⟩,b⟩ := Ten.certified_open ℚ
      rw [χ_pospart]
      exact (genericDim_le _ x _).trans_eq ((b x hx).2 m (by omega) d).1
    rcases lt_or_gt_of_ne (Upper.nonsquare d m (by omega)) with v|v
    · rw [lo d m r v]
      exact Nat.zero_le _
    exact middle m (by omega) s d ⟨by omega,by omega,by exact_mod_cast v,by exact_mod_cast u⟩
  exact Upper.all_above (top m (Nat.zero_le _) t) a h u

theorem common (lo : Five.Below.Complete R) (middle : Five.Interval 1 S)
    (top : Upper.Interval 0 T) (r : N ≤ R) (s : N < S) (t : N < T)
    (K : Type*) [Field K] [CharZero K] : principalGood (Facts (K:=K) N) := by
  obtain ⟨P,hP,h⟩ := Five.Below.window_open K (N+1)
  refine ⟨P,hP,fun p hp => ⟨(h p hp).inj,fun m hm =>
    combine lo middle top (h p hp) (hm.trans r) (hm.trans_lt s) (hm.trans_lt t)
      (Nat.lt_succ_of_le hm)⟩⟩

theorem Facts.exact (a : Facts N p) (hm : m ≤ N) (d : ℕ) :
    planeExact (orders m) p (d+1) := Five.at_cutoff (a.dimensions m hm d)

theorem verified (h : principalGood (Facts (K:=ℚ) N)) : Ten.Verified N := by
  obtain ⟨_,⟨p,hp⟩,b⟩ := h
  intro m hm d
  cases d with
  | zero => exact Blocks.zero_test _
  | succ k => exact primeTest_of_planeExact ((b p hp).exact hm k)

end
end EPI.Uniform
