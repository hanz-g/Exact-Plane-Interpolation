import EPI.DirectInstances
import EPI.ActualTen

/-! Return the numerical result to a single nonempty principal open set
of actual ordered ten-point configurations and the bounded Rees sections. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
open BiranII EPI.Sextic EPIShared.ActualAtSitesMatrix Module
open EPI.MarkedCenter EPI.ChartExtension
variable (K : Type*) [Field K] [CharZero K]

def OnTen (d m : ℕ) (p : Fin 10 → K × K) (n : ℕ) : Prop :=
  planeDim (fun _ => m) p (d+1) = n ∧
   (letI := SheafSection.scalars (sheaf (fun _ => m) p) (coefficient (center p)) K
    finrank K (boundedSections (fun _ => m) p d) = n)

omit [CharZero K] in
theorem on_ten {d m n : ℕ} {p : Fin 10 → K × K} (inj : Function.Injective p)
    (h : planeDim (fun _ => m) p (d+1) = n) : OnTen K d m p n :=
  ⟨h,(bounded_dimension _ p d inj).trans h⟩

theorem double_open :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      OnTen K 13326 4214 p 1078 ∧ Function.Surjective
        (atSites (fun _ => 4214) p 13327) := by
  obtain ⟨P,hP,e⟩ := double_generic K
  refine ⟨P,hP,fun p hp => ⟨(e p hp).1,?_,?_⟩⟩
  · apply on_ten K (e p hp).1
    have a := (e p hp).2
    rw [planeExact,TenSmall.length_eq,double_numbers.1,double_numbers.2.1] at a
    exact a
  exact space_onto _ _ _ (by rw [TenSmall.length_eq,double_numbers.1,double_numbers.2.1];decide)
    (e p hp).2

theorem height_zero_open :
    principalGood fun p : Fin 10 → K × K => Function.Injective p ∧
      ∀ d m : ℕ, Strip d m → h d m = 0 → OnTen K d m p (χ d m).toNat := by
  let n (v : Fin 156 × Fin 50) := fun _ : Fin 10 => v.2.val
  let D (v : Fin 156 × Fin 50) := v.1.val+1
  obtain ⟨P,hP,e⟩ := minimum_open (K := K) n D
  refine ⟨P,hP,fun p hp => ⟨(e p hp).1,fun d m a hh => on_ten K (e p hp).1 ?_⟩⟩
  have b : d < 156 ∧ m < 50 := by
    have z := a.h_zero hh
    omega
  exact ((e p hp).2 (⟨d,b.1⟩,⟨m,b.2⟩)).trans (height_zero_dimension a hh)

end
end EPI.Roster.Direct
