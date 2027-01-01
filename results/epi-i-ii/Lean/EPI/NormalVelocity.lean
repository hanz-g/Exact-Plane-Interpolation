import EPI.NormalHessian

/-! The velocity term in the differential of the sextic jet map. Each representative vanishing in value is attained independently to first order at all ten nodes. -/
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

abbrev Motion (K : Type*) := Ten → Vec K

def velocityData (f : R K) : Motion K →ₗ[K] LocalData K where
  toFun w i := directional f (w i)
  map_add' w q := by funext i; simp
  map_smul' c w := by funext i; simp

theorem velocity_one (U : Vec K) (h : f ∈ markedIdeal P ^ 2) :
    directional f U ∈ markedIdeal P ^ 1 := by
  rw [mem_one]
  change eval (markCoordinate P) (direction U f) = _
  rw [direction_at,diff_zero (mem_two.mp h).2,LinearMap.zero_apply]

theorem realizes (t : SplitPolar P f) (h : f ∈ markedIdeal P ^ 2)
    {g : R K} (k : g ∈ markedIdeal P ^ 1) :
    ∃ U, g - directional f U ∈ markedIdeal P ^ 2 := by
  obtain ⟨U,b⟩ := t.nonsingular.2 (Image.diff (markCoordinate P) g)
  change Image.diff (markCoordinate P) (directional f U) = _ at b
  refine ⟨U,mem_two.mpr ⟨?_,fun i => ?_⟩⟩
  · rw [map_sub,mem_one.mp k,mem_one.mp (velocity_one U h),sub_self]
  rw [map_sub,map_sub,sub_eq_zero,← diff_at_basis,← diff_at_basis,b]

theorem velocity_moving (h : Actual v J f) (w : Motion K) : velocityData f w ∈ moving v :=
  fun i => velocity_one (w i) (h.order i).1

theorem velocity_congr (e : FieldOfDefinition →+* K) [CharZero K] [IsAlgClosed K]
    (z : Equation (point e) F) (k : u ∈ moving (site (point e))) :
    ∃ w : Motion K, obstruction (site (point e)) J (velocityData (affine F) w) =
      obstruction (site (point e)) J u := by
  have h := (affine_sextic e z).1
  choose w b using fun i => realizes (split_polar e z i) (h.order i).1 (k i)
  refine ⟨w,?_⟩
  rw [← sub_eq_zero,← map_sub,obstruct_iff]
  refine ⟨0,(ambient _ _).zero_mem,fun i => ?_⟩
  rw [Pi.sub_apply,zero_sub,neg_sub]
  exact b i

end
end EPI.Incidence.Coble.Normal
