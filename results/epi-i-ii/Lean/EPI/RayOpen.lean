import EPI.FirstRay
import EPI.DirectSections

/-! One principal open set handles the two distinguished multiples,
all lowerings at any of the ten ordered sites, and every degree at
order 2107. The linear isomorphism uses the original plane map. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
open Module EPIShared.ActualAtSitesMatrix BiranII EPI.TenSmall EPI.Orders
open EPI.MarkedCenter EPI.ChartExtension
variable {K : Type*} [Field K] {p : Fin 10 → K × K}

def squareIso (he : planeExact (orders 2107) p 6664) :
    Lower K 6664 ≃ₗ[K] Targets K (orders 2107) :=
  LinearEquiv.ofBijective _ (Ten.first_ray_iff.mpr he)

theorem square_all (he : planeExact (orders 2107) p 6664) :
    ∀ d, planeExact (orders 2107) p d := by
  have e : tri 6664 = jetLength (orders 2107) := by
    rw [length_eq,Sextic.ray_size.1,Sextic.ray_size.2]
  have b : critical (jetLength (orders 2107)) 6664 := by
    rw [critical,← e,tri_step 6664]
    omega
  exact (all_cutoffs_iff b).mpr ⟨he,fun h => False.elim (h.ne e)⟩

def Dropped (p : Fin 10 → K × K) (i : Fin 10) : Prop :=
  let n := lowerAt (orders 2107) i 2106
  planeDim n p 6664 = 2107 ∧
    (letI := SheafSection.scalars (sheaf n p) (coefficient (center p)) K
     finrank K (boundedSections n p 6663) = 2107)

structure RayFacts (p : Fin 10 → K × K) : Prop where
  inj : Function.Injective p
  first : Function.Bijective (atSites (orders 2107) p 6664)
  first_all : ∀ D, OnTen K D 2107 p (tri (D+1) - 10*tri 2107)
  drop : ∀ i, Dropped p i
  second : OnTen K 13326 4214 p 1078
  second_onto : Function.Surjective (atSites (fun _ => 4214) p 13327)

theorem ray_open (K : Type*) [Field K] [CharZero K] :
    principalGood (RayFacts (K := K)) := by
  obtain ⟨P,hP,e⟩ := common_open (Five.single_generic K) (double_open K)
  refine ⟨P,hP,fun p hp => ?_⟩
  obtain ⟨⟨inj,h⟩,_,h₂,o₂⟩ := e p hp
  refine ⟨inj,?_,?_,?_,?_,?_⟩
  · exact Ten.first_ray_iff.mpr h
  · intro D
    apply on_ten K inj
    rw [← length_eq]
    exact square_all h _
  · intro i
    have b := Ten.ray_drop h i
    exact ⟨b,(bounded_dimension _ p 6663 inj).trans b⟩
  · exact h₂
  exact o₂

theorem ray_exists (K : Type*) [Field K] [CharZero K] :
    ∃ p : Fin 10 → K × K, RayFacts p := by
  obtain ⟨_,⟨p,hp⟩,g⟩ := ray_open K
  exact ⟨p,g p hp⟩

end
end EPI.Roster.Direct
