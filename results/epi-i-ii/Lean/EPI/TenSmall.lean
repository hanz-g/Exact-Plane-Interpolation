import EPI.Six
import EPI.PrincipalFamily
import Mathlib.Tactic.IntervalCases
import EPI.Cert.P10M1D4
import EPI.Cert.P10M2D7
import EPI.Cert.P10M2D8
import EPI.Cert.P10M3D10
import EPI.Cert.P10M3D11
import EPI.Cert.P10M4D13
import EPI.Cert.P10M4D14
import EPI.Cert.P10M5D16
import EPI.Cert.P10M5D17
import EPI.Cert.P10M7D23
import EPI.Cert.P10M7D24
import EPI.Cert.P10M8D26
import EPI.Cert.P10M8D27
import EPI.Cert.P10M9D29
import EPI.Cert.P10M9D30
import EPI.Cert.P10M10D32
import EPI.Cert.P10M10D33
import EPI.Cert.P10M11D35
import EPI.Cert.P10M11D36
import EPI.Cert.P10M12D39

/-! Concrete ten-point interpolation in all degrees for orders 0 through 12. The marking of
Paper I, Appendix A.3, is shared by all the certificates, including the two square matrices of
sizes 210 and 780. No determinant assumption is an input. A single integral polynomial controls
the entire family. -/
namespace EPI.TenSmall
open BiranII EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
universe u

abbrev z := Hasse.marks 10 Hasse.ten
abbrev orders (m : ℕ) : Fin 10 → ℕ := fun _ => m
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem length_eq (m : ℕ) : jetLength (orders m) = 10 * tri m := by
  simp [jetLength,orders]

private theorem adjacent {m : ℕ} (k : ℕ) (hk : critical (10 * tri m) k)
    (lo : planeExact (orders m) (atIntegers (ZMod 17) z) k)
    (up : planeExact (orders m) (atIntegers (ZMod 17) z) (k+1)) (d : ℕ) :
    planeExact (orders m) (atIntegers (ZMod 17) z) d := by
  rw [← length_eq] at hk
  exact (all_cutoffs_iff hk).mpr ⟨lo,fun _ => up⟩ d

private theorem square_cutoff {m : ℕ} (k : ℕ) (hs : tri k = 10 * tri m)
    (lo : planeExact (orders m) (atIntegers (ZMod 17) z) k) (d : ℕ) :
    planeExact (orders m) (atIntegers (ZMod 17) z) d := by
  rw [← length_eq] at hs
  have hc : critical (jetLength (orders m)) k :=
    ⟨hs.le,by rw [tri_step,hs]; omega⟩
  exact (all_cutoffs_iff hc).mpr ⟨lo,fun bad => (hs.not_lt bad).elim⟩ d

theorem modular_distinct : Function.Injective (atIntegers (ZMod 17) z) := by
  intro i j h
  have e := congrArg Prod.fst h
  change ((i.val : ℤ) : ZMod 17) = ((j.val : ℤ) : ZMod 17) at e
  rw [Int.cast_natCast,Int.cast_natCast] at e
  have t := congrArg ZMod.val e
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (show i.val < 17 by omega),
    Nat.mod_eq_of_lt (show j.val < 17 by omega)] at t
  exact Fin.ext t

theorem modular (m : ℕ) (hm : m ≤ 12) (d : ℕ) :
    planeExact (orders m) (atIntegers (ZMod 17) z) d := by
  interval_cases m
  · rw [planeExact_iff_rank,length_eq]
    simp [tri]
  · exact square_cutoff 4 (by decide) Cert.P10M1D4.verified d
  · exact adjacent 7 (by exact ⟨by decide,by decide⟩)
      Cert.P10M2D7.verified Cert.P10M2D8.verified d
  · exact adjacent 10 (by exact ⟨by decide,by decide⟩)
      Cert.P10M3D10.verified Cert.P10M3D11.verified d
  · exact adjacent 13 (by exact ⟨by decide,by decide⟩)
      Cert.P10M4D13.verified Cert.P10M4D14.verified d
  · exact adjacent 16 (by exact ⟨by decide,by decide⟩)
      Cert.P10M5D16.verified Cert.P10M5D17.verified d
  · exact square_cutoff 20 (by decide) Six.modular d
  · exact adjacent 23 (by exact ⟨by decide,by decide⟩)
      Cert.P10M7D23.verified Cert.P10M7D24.verified d
  · exact adjacent 26 (by exact ⟨by decide,by decide⟩)
      Cert.P10M8D26.verified Cert.P10M8D27.verified d
  · exact adjacent 29 (by exact ⟨by decide,by decide⟩)
      Cert.P10M9D29.verified Cert.P10M9D30.verified d
  · exact adjacent 32 (by exact ⟨by decide,by decide⟩)
      Cert.P10M10D32.verified Cert.P10M10D33.verified d
  · exact adjacent 35 (by exact ⟨by decide,by decide⟩)
      Cert.P10M11D35.verified Cert.P10M11D36.verified d
  · exact square_cutoff 39 (by decide) Cert.P10M12D39.verified d

variable {K : Type*} [Field K]

def Conclusion (p : Fin 10 → K × K) : Prop :=
  Function.Injective p ∧ ∀ m : ℕ, m ≤ 12 → ∀ D : ℕ,
    planeDim (orders m) p (D+1) = tri (D+1) - 10 * tri m ∧
    ((2*D+3)^2 + 9 = 10*(2*m+1)^2 → Function.Bijective (atSites (orders m) p (D+1)))

theorem of_cutoffs {p : Fin 10 → K × K} (hp : Function.Injective p)
    (h : ∀ m : ℕ, m ≤ 12 → ∀ d : ℕ, planeExact (orders m) p d) : Conclusion p := by
  refine ⟨hp,fun m hm D => ⟨?_,fun pell => ?_⟩⟩
  · rw [← length_eq]
    exact h m hm (D+1)
  · apply bijective_of_square (h m hm (D+1))
    rw [length_eq]
    nlinarith [tri_double (D+1),tri_double m]

theorem twelve_modular : Function.Bijective (atSites (orders 12) (atIntegers (ZMod 17) z) 39) :=
  bijective_of_square (modular 12 le_rfl 39) (by rw [length_eq]; decide)

/-- The open contains the displayed ten points modulo 17. In particular
the same ten integer points are in it after every characteristic-zero cast. -/
theorem integral_open :
    ∃ P : MvPolynomial (Fin 10 × Bool) ℤ,
      specialize (atIntegers (ZMod 17) z) P ≠ 0 ∧
      (∀ (L : Type u) [Field L] [CharZero L], specialize (atIntegers L z) P ≠ 0) ∧
      ∀ (L : Type u) [Field L] (q : Fin 10 → L × L), specialize q P ≠ 0 → Conclusion q := by
  obtain ⟨P,hP,he⟩ := integral_all_through.{u} modular_distinct
    (fun i : Fin 13 => orders i.val) (fun i => modular i.val (by omega))
  refine ⟨P,hP,fun L _ _ => specialize_ne_zero_of_reduction L hP,fun L _ q hq => ?_⟩
  exact of_cutoffs (he L q hq).1 (fun m hm => (he L q hq).2 ⟨m,Nat.lt_succ_of_le hm⟩)

variable (K) [CharZero K]

theorem at_original (m : ℕ) (hm : m ≤ 12) (d : ℕ) :
    planeExact (orders m) (atIntegers K z) d :=
  planeExact_atIntegers_of_reduction K (modular m hm d)

theorem twelve_bijective : Function.Bijective (atSites (orders 12) (atIntegers K z) 39) :=
  bijective_of_square (at_original K 12 le_rfl 39) (by rw [length_eq]; decide)

theorem one_open : principalGood (Conclusion (K := K)) := by
  obtain ⟨P,_,hP,he⟩ := integral_open
  exact ⟨MvPolynomial.map (Int.castRingHom K) P,⟨_,hP K⟩,he K⟩

theorem all_generic (m : ℕ) (hm : m ≤ 12) (d : ℕ) : genericExact K (orders m) d :=
  generic_of_one _ _ _ (at_original K m hm d)

theorem witness (m : ℕ) (hm : m ≤ 12) : PaperOneEndpoints.CriticalWitnesses K (orders m) := by
  obtain ⟨k,hk⟩ := critical_exists (jetLength (orders m))
  exact (criticalWitnesses_iff_prime hk).mpr
    ⟨primeTest_of_planeExact (modular m hm k),
      fun _ => primeTest_of_planeExact (modular m hm (k+1))⟩

/-- No outer order 40 test is needed. -/
theorem replace_thirtynine {α : Type*} [Fintype α] (m : α → ℕ) (D : ℕ)
    (h : genericExact K (Sum.elim m (fun _ : Unit => 39)) (D+1)) :
    genericExact K (Sum.elim m (orders 12)) (D+1) := by
  have hs : tri 39 = jetLength (orders 12) := by rw [length_eq]; decide
  have hc : critical (jetLength (orders 12)) 39 :=
    ⟨hs.le,by rw [tri_step,hs]; omega⟩
  exact generic_replacement m _ D hc (all_generic K _ le_rfl _) (all_generic K _ le_rfl _) h
    (fun bad => (hs.not_lt bad).elim)

end
end EPI.TenSmall
