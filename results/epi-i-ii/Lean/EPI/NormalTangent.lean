import EPI.NormalVelocity

/-! The twenty marked velocity coordinates map onto the three-dimensional normal space. The seventeen-dimensional kernel consists exactly of the directions admitting a first-order sextic lift. -/
namespace EPI.Incidence.Coble.Normal
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Cusp
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {f : R K} {x : Point K}

open Image
variable {F : H 3 K}

open Module
variable {e : FieldOfDefinition →+* K} {d m n : ℕ} {a : Div}

variable {i : Fin 9} {j : Ten} {b : Branch} {Q U : H 2 K}

variable {P : K × K} {U W : Fin 2 → K}

variable {u : LocalData K}

variable [CharZero K] [IsAlgClosed K]

def normal (v : Ten → K × K) (f : R K) : Motion K →ₗ[K] Coker v J :=
  (obstruction v J).comp (velocityData f)

theorem normal_surjective (e : FieldOfDefinition →+* K) (z : Equation (point e) F) :
    Function.Surjective (normal (site (point e)) (affine F)) := by
  intro t
  obtain ⟨u,l⟩ := normal_onto e t
  obtain ⟨w,y⟩ := velocity_congr e z u.property
  exact ⟨w,y.trans l⟩

theorem normal_rank (e : FieldOfDefinition →+* K) (z : Equation (point e) F) :
    finrank K (LinearMap.range (normal (site (point e)) (affine F))) = 3 ∧
    finrank K (LinearMap.ker (normal (site (point e)) (affine F))) = 17 := by
  have h := (normal (site (point e)) (affine F)).finrank_range_add_finrank_ker
  have a : finrank K (Motion K) = 20 := by
    unfold Motion Vec
    rw [finrank_pi_fintype]
    simp
  rw [LinearMap.range_eq_top.mpr (normal_surjective e z),finrank_top,j_dim] at h ⊢
  rw [a] at h
  exact ⟨rfl,by omega⟩

def sexticLift (v : Ten → K × K) (f : R K) (w : Motion K) :=
  ∃ g : R K, g.totalDegree ≤ 6 ∧
    ∀ i, g + direction (w i) f ∈ markedIdeal (v i)^2

omit [CharZero K] [IsAlgClosed K] in
theorem sextic_iff {w : Motion K} : sexticLift v f w ↔ normal v f w = 0 := by
  rw [normal,LinearMap.comp_apply,obstruct_iff]
  constructor
  · rintro ⟨g,t,b⟩
    refine ⟨-g,(ambient K 6).neg_mem (by rw [mem_restrictTotalDegree];exact t),fun i => ?_⟩
    change -g - direction (w i) f ∈ markedIdeal (v i)^2
    rw [show -g - direction (w i) f = -(g + direction (w i) f) by abel]
    exact Submodule.neg_mem _ (b i)
  · rintro ⟨g,t,b⟩
    refine ⟨-g,?_,fun i => ?_⟩
    · have j := (ambient K 6).neg_mem t
      rwa [mem_restrictTotalDegree] at j
    rw [show -g + direction (w i) f = -(g - direction (w i) f) by abel]
    exact Submodule.neg_mem _ (b i)

end
end EPI.Incidence.Coble.Normal
