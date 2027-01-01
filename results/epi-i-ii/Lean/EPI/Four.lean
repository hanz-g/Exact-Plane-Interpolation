import EPI.Cert.P4M2D4
import EPI.Cert.P4M2D5
import BiranIIRestriction
import BiranIISeamLift

/-!
Paper II §1, four double points. Compute the leading trace on the actual
kernel of the two layers, including the codimension on the attaching line.
-/
namespace EPI
open BiranII LinearMap Module EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false

section Trace
variable {K ι : Type*} [Field K] [Fintype ι] {n : ι → ℕ} {q : ι → K × K} {k : ℕ}

abbrev traceAt (n : ι → ℕ) (q : ι → K × K) (k : ℕ) :=
  topTrace (atSites n q k) (layerAt n q k)

theorem critical_trace (hc : critical (jetLength n) k)
    (lo : planeExact n q k) (up : planeExact n q (k+1)) :
    Function.Injective (traceAt n q k) ∧
    finrank K (range (traceAt n q k)) = tri (k+1) - jetLength n ∧
    codim (range (traceAt n q k)) = jetLength n - tri k := by
  have inj : Function.Injective (traceAt n q k) :=
    topTrace_injective _ _ ((space_empty _ _ _).mp (lo.trans (Nat.sub_eq_zero_of_le hc.1)))
  have eq := bubble_dimension _ _ (bubble_onto n q (space_onto n q _ hc.2.le up))
  rw [target_dimension] at eq
  have dim : finrank K (range (traceAt n q k)) = tri (k+1) - jetLength n := by
    rw [LinearMap.finrank_range_of_inj inj]
    omega
  refine ⟨inj,dim,?_⟩
  have hL : finrank K (Layer K k) = k+1 := by simp [Layer]
  rw [codim,hL,dim,tri_step]
  obtain ⟨a,b⟩ := hc
  rw [tri_step] at b
  omega
end Trace

namespace Four
abbrev orders : Fin 4 → ℕ := fun _ => 2
abbrev z := Hasse.marks 4 Hasse.four
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem length_eq : jetLength orders = 12 := by
  rw [show orders = Hasse.orders 4 (fun _ => 2) by rfl,Hasse.uniform_length]
  decide

theorem critical4 : critical (jetLength orders) 4 := by
  rw [length_eq]
  exact ⟨by decide,by decide⟩

theorem tests : CriticalPrime orders 4 :=
  ⟨primeTest_of_planeExact Cert.P4M2D4.verified,fun _ =>
    primeTest_of_planeExact Cert.P4M2D5.verified⟩

theorem modular_all (d : ℕ) : planeExact orders (atIntegers (ZMod 17) z) d :=
  (all_cutoffs_iff critical4).mpr
    ⟨Cert.P4M2D4.verified,fun _ => Cert.P4M2D5.verified⟩ d

variable (K : Type*) [Field K] [CharZero K]

theorem at_square (d : ℕ) : planeExact orders (atIntegers K z) d :=
  planeExact_atIntegers_of_reduction K (modular_all d)

theorem distinct : Function.Injective (atIntegers K z) := by
  intro i j he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  change (((i.val%2 : ℕ) : ℤ) : K) = (((j.val%2 : ℕ) : ℤ) : K) at h₁
  change (((i.val/2 : ℕ) : ℤ) : K) = (((j.val/2 : ℕ) : ℤ) : K) at h₂
  have a : i.val%2 = j.val%2 := by exact_mod_cast h₁
  have b : i.val/2 = j.val/2 := by exact_mod_cast h₂
  exact Fin.ext (by omega)

theorem guide :
    let q := atIntegers K z
    Function.Injective q ∧
    planeDim orders q 4 = 0 ∧ planeDim orders q 5 = 3 ∧
    Subsingleton (bubbleCokernel orders q 4) ∧
    Function.Injective (traceAt orders q 4) ∧
    finrank K (range (traceAt orders q 4)) = 3 ∧
    codim (range (traceAt orders q 4)) = 2 := by
  have lo := at_square K 4
  have up := at_square K 5
  obtain ⟨inj,dim,co⟩ := critical_trace critical4 lo up
  rw [length_eq] at dim co
  exact ⟨distinct K,lo.trans (Nat.sub_eq_zero_of_le critical4.1),
    up.trans (by rw [length_eq]; decide),
    (bubble_coker_iff _ _ _ critical4).mpr up,inj,dim.trans (by decide),co.trans (by decide)⟩

/-- The two distinct outer tests are retained in the positive remainder case. -/
theorem replace {α : Type*} [Fintype α] (m : α → ℕ) (D : ℕ)
    (lo : genericExact K (Sum.elim m (fun _ : Unit => 4)) (D+1))
    (up : genericExact K (Sum.elim m (fun _ : Unit => 5)) (D+1)) :
    genericExact K (Sum.elim m orders) (D+1) :=
  generic_replacement m orders D critical4 (generic_all_cutoffs critical4 tests 4)
    (generic_all_cutoffs critical4 tests 5) lo (fun _ => up)

theorem replace_fixed {α : Type*} [Fintype α] (m : α → ℕ)
    (r : α → K × K) (p : K × K) (D : ℕ)
    (lo : centerExact m r p (D+1) 4) (up : centerExact m r p (D+1) 5) :
    genericExact K (Sum.elim m orders) (D+1) :=
  finite_replacement m r p orders _ D (distinct K) critical4 (guide K).2.1
    (at_square K 5) lo (fun _ => up)
end Four
end
end EPI
