import EPI.NormalTangent
import EPI.CobleFixed
import EPI.RigidityCoker

/-! Paper I, Section 2. Cubic interpolation proves the tangent space calculation at every irreducible ten-nodal sextic. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Marked EPI.Incidence.Coble.Normal
open EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Module MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K}

section
/-! Ten distinct nodes force cubic interpolation and rigidity for any irreducible sextic. -/
variable [IsAlgClosed K] (d : Function.Injective v) (s : Actual v J f) (p : Prime f)
include d s p

theorem rigid : h0 v J = 1 := by
  have h : pair J J < 0 := by simp [pair,J]
  rw [s.fixed d p h,sub_self,h0_zero]

theorem cubic_zero : h0 v (-canonical) = 0 := by
  have h : pair (-canonical) J < 0 := by simp [pair,J,canonical]
  rw [s.fixed d p h,h0_negative (by decide)]

theorem cubic_values (u : LocalData K) :
    ∃ g ∈ Cusp.ambient K 3, ∀ i, g - u i ∈ markedIdeal (v i) ^ 1 := by
  have t := coker_rank v (-canonical) (by decide)
  have r : BiranII.jetLength (ordersOf (-canonical)) = 10 := by
    simp [BiranII.jetLength,ordersOf,canonical,BiranII.tri]
  rw [cubic_zero d s p,r,show BiranII.tri ((-canonical).1.toNat+1) = 10 by decide] at t
  have z : finrank K (Coker v (-canonical)) = 0 := by omega
  have : Subsingleton (Coker v (-canonical)) := (finrank_eq_zero_iff_of_free K _).mp z
  exact (obstruct_iff (v:=v) (a:=-canonical) (u:=u)).mp (Subsingleton.elim _ _)
end

section
/-! Velocity surjectivity on an arbitrary ten-nodal sextic. -/
variable [IsAlgClosed K] (d : Function.Injective v) (s : Actual v J f) (p : Prime f)
include d s p
open EPI.Incidence.Coble.Cusp

/-- Correct the ten values by one cubic. The remaining twenty
linear coefficients are independent at ordinary double points. -/
theorem velocity_surjective (nodes : ∀ i, SplitPolar (v i) f) :
    Function.Surjective (Normal.normal v f) := by
  intro x
  obtain ⟨u,rfl⟩ := Rigidity.obstruction_onto v J x
  obtain ⟨g,hg,h⟩ := cubic_values d s p u
  have m (i : Ten) : u i - g ∈ markedIdeal (v i) ^ 1 := by
    rw [← neg_sub]; exact Submodule.neg_mem _ (h i)
  choose w b using fun i => Normal.realizes (nodes i) (s.order i).1 (m i)
  refine ⟨w,?_⟩
  change obstruction v J (velocityData f w) = _
  rw [← sub_eq_zero,← map_sub,obstruct_iff]
  refine ⟨-g,(ambient _ _).neg_mem ?_,fun i => ?_⟩
  · change g ∈ ambient K 6
    rw [mem_restrictTotalDegree] at hg ⊢
    exact hg.trans (by decide)
  · change -g - (directional f (w i) - u i) ∈ markedIdeal (v i) ^ 2
    rw [show -g - (directional f (w i) - u i) = (u i - g) - directional f (w i) by abel]
    exact b i
end

section
/-! The normal quotient has dimension three and the lifting kernel has dimension seventeen. -/
variable [IsAlgClosed K] (d : Function.Injective v) (s : Actual v J f) (p : Prime f)
include d s p

theorem normal_dimension : finrank K (Coker v J) = 3 := by
  have t := coker_rank v J (by decide)
  rw [rigid d s p,j_rows,show BiranII.tri (J.1.toNat+1) = 28 by decide] at t
  omega

theorem normal_space (nodes : ∀ i, SplitPolar (v i) f) :
    finrank K (Motion K) = 20 ∧
    finrank K (LinearMap.range (Normal.normal v f)) = 3 ∧
    finrank K (LinearMap.ker (Normal.normal v f)) = 17 ∧
    (∀ w : Motion K, w ∈ LinearMap.ker (Normal.normal v f) ↔ sexticLift v f w) := by
  have a : finrank K (Motion K) = 20 := by
    unfold Motion Vec
    rw [finrank_pi_fintype]
    simp
  have b := (Normal.normal v f).finrank_range_add_finrank_ker
  refine ⟨a,?_,?_,fun _ => sextic_iff.symm⟩
  · rw [LinearMap.range_eq_top.mpr (velocity_surjective d s p nodes),finrank_top,normal_dimension d s p]
  · rw [a,LinearMap.range_eq_top.mpr (velocity_surjective d s p nodes),finrank_top,normal_dimension d s p] at b
    omega
end

end
end EPI.Incidence.Coble.NormalPencil
