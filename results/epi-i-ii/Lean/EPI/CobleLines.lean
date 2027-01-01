import EPI.CobleGenerated

/-! The pencil of lines through any one of the marked points generates its class, including along the exceptional curve over the chosen point. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

variable {f g : R K} {z : Div}

open EPI.Leading

def lineClass (i : Ten) : Div := (1,fun j => if j=i then 1 else 0)

theorem line_bound (i : Ten) : Nonnegative (lineClass i) :=
  ⟨by change (0:ℤ) ≤ 1;decide,fun j => by simp [lineClass];split <;> decide⟩

theorem line_member (v : Ten → K × K) (i : Ten) (j : Fin 2) :
    markedGenerator (v i) j ∈ sections v (lineClass i) := by
  refine mem_sections.mpr ⟨(mem_sections.mp
    (linear_mem (v:=v) j (markCoordinate (v i) j))).1,fun k => ?_⟩
  by_cases e : k = i
  · subst k
    simpa [ordersOf,lineClass] using markedGenerator_mem (v i) j
  simp [ordersOf,lineClass,e]

omit [Field K] in
theorem mark_injective : Function.Injective (markCoordinate (K:=K)) :=
  fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)

theorem top_coordinate (i : Fin 2) : top 1 (X i : R K) = X i :=
  homogeneousComponent_eq_self (isHomogeneous_X ..)

theorem Generated.line (h : Function.Injective v) (i : Ten) : Generated v (lineClass i) := by
  refine ⟨line_bound i,fun P => ?_⟩
  cases P with
  | ordinary x m =>
    obtain ⟨j,d⟩ := Function.ne_iff.mp (m i)
    exact ⟨_,line_member v i j,by simpa [value,markedGenerator] using sub_ne_zero.mpr d⟩
  | infinity x m =>
    obtain ⟨j,d⟩ := m
    refine ⟨_,line_member v i j,?_⟩
    change eval x (top 1 (X j - C (markCoordinate (v i) j))) ≠ 0
    rw [map_sub,top_coordinate,show top 1 (C (markCoordinate (v i) j) : R K) = 0 from
      homogeneousComponent_eq_zero _ _ (by simp),sub_zero,eval_X]
    exact d
  | above k x m =>
    by_cases e : k = i
    · subst k
      obtain ⟨j,d⟩ := m
      refine ⟨_,line_member v i j,?_⟩
      simpa [value,ordersOf,lineClass,markedGenerator,shift_X,shift_C,top_coordinate] using d
    have s : markCoordinate (v k) ≠ markCoordinate (v i) :=
      fun r => e (h (mark_injective r))
    obtain ⟨j,d⟩ := Function.ne_iff.mp s
    refine ⟨_,line_member v i j,?_⟩
    simp only [value,ordersOf,lineClass,ite_eq_right e,Int.toNat_zero,top,homogeneousComponent_zero,
      (first_coeff _ _ 0).1,eval_C]
    simpa [markedGenerator] using sub_ne_zero.mpr d

end
end EPI.Incidence.Coble
