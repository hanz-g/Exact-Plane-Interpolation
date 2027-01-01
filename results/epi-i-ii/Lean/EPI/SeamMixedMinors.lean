import EPI.SeamMixedFaithful

/-! Coordinate-free test of projective equality for primitive vectors of any length. -/
namespace EPI.Incidence.Coble.MixedInverse
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPIOneMarkedRees EPI.PolynomialJet Image MvPolynomial
open EPI.Incidence.Coble.NormalBase
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable {e : FieldOfDefinition →+* K} {x : Point K} {j : Ten} {n : Node}
variable {p : K × K} {F G : H 3 K} {d : ℕ} {Q : Quartics (point e)}
variable {u v w : Fin 2 → A} {P R : Fin 3 → A} {a b c : A} {i k : Fin 2}

variable {r₀ : ℕ} {x y : Fin r₀ → A}

theorem Proportional.map (l : Proportional x y) (σ : A →+* B) :
    Proportional (σ ∘ x) (σ ∘ y) := by
  obtain ⟨a,g,h⟩ := l
  refine ⟨σ a,g.map σ,funext fun i => ?_⟩
  rw [h,Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul]
  rfl

theorem by_minors (l : Ideal.span (Set.range x) = ⊤) (r : Ideal.span (Set.range y) = ⊤)
    (t : ∀ i j, x i*y j = x j*y i) : Proportional x y := by
  obtain ⟨c,h⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : A) ∈ Ideal.span (Set.range y) by rw [r];exact Submodule.mem_top)
  let a := ∑ j, c j*x j
  have d : x = a • y := by
    funext i
    calc
      x i = x i * ∑ j, c j * y j := by rw [h,mul_one]
      _ = a * y i := by
        unfold a
        rw [mul_sum,sum_mul]
        apply sum_congr rfl
        intro j _
        linear_combination c j * t i j
      _ = _ := rfl
  obtain ⟨v,k⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show (1 : A) ∈ Ideal.span (Set.range x) by rw [l];exact Submodule.mem_top)
  refine ⟨a,IsUnit.of_mul_eq_one (∑ j, v j * y j) ?_,d⟩
  rw [← k,d,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]

theorem ray_coprime (i : Fin 2) (a : A) :
    IsCoprime (PlaneBlowup.ray i a 0) (PlaneBlowup.ray i a 1) := by
  fin_cases i
  · exact ⟨1,0,by simp [PlaneBlowup.ray]⟩
  exact ⟨0,1,by simp [PlaneBlowup.ray]⟩
end
end EPI.Incidence.Coble.MixedInverse
