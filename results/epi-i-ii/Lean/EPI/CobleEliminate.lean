import EPI.CobleReduced

/-! Division-free column elimination over the quadratic residue ring. A successful computation proves injectivity over the actual ring, by induction on the number of columns. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked

def nonvanishing (a : k) : Bool := !(a.re.val == 0 && a.im.val == 0)

theorem nonvanishing_ne {a : k} (h : nonvanishing a = true) : a ≠ 0 := by
  intro e
  simp [nonvanishing,e] at h

theorem residue_unit {a : k} (h : nonvanishing a = true) : IsUnit a :=
  QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (isUnit_iff_ne_zero.mpr (mt norm_zero (nonvanishing_ne h)))

def clear {n : ℕ} (p r : Fin (n+1) → k) (i : Fin n) : k :=
  p 0*r i.succ - r 0*p i.succ

def pivots : (n : ℕ) → List (Fin n → k) → Bool
  | 0, _ => true
  | n+1, rows =>
    match rows.find? (fun r => nonvanishing (r 0)) with
    | none => false
    | some p => pivots n (rows.map (clear p))

theorem clear_dot {n : ℕ} (p r u : Fin (n+1) → k) :
    clear p r ⬝ᵥ (u ∘ Fin.succ) = p 0 * (r ⬝ᵥ u) - r 0 * (p ⬝ᵥ u) := by
  simp only [dotProduct,Fin.sum_univ_succ (f:=fun i => r i * u i),
    Fin.sum_univ_succ (f:=fun i => p i * u i),clear,Function.comp_apply,sub_mul,
    sum_sub_distrib,mul_assoc,← mul_sum]
  ring

theorem pivots_sound {n : ℕ} (rows : List (Fin n → k)) (h : pivots n rows = true)
    (u : Fin n → k) (e : ∀ r ∈ rows, r ⬝ᵥ u = 0) : u = 0 := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [pivots] at h
    split at h
    · contradiction
    rename_i p a
    have y : nonvanishing (p 0) = true := List.find?_some (p:=fun r : Fin (n+1) → k => nonvanishing (r 0)) a
    have l := residue_unit y
    have t := e p (List.mem_of_find?_eq_some a)
    have b : u ∘ Fin.succ = 0 := by
      apply ih _ h
      intro r q
      obtain ⟨v,f,rfl⟩ := List.mem_map.mp q
      rw [clear_dot,t,e v f,mul_zero,mul_zero,sub_zero]
    have d (i : Fin n) : u i.succ = 0 := congrFun b i
    rw [dotProduct,Fin.sum_univ_succ] at t
    simp only [d,mul_zero,sum_const_zero,add_zero] at t
    funext i
    cases i using Fin.cases
    · exact l.mul_right_inj.mp (t.trans (mul_zero _).symm)
    exact d _

theorem pivots_det {n : ℕ} {M : Matrix (Fin n) (Fin n) k}
    (h : pivots n (List.ofFn M.row) = true) : M.det ≠ 0 := by
  have t : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u a
    apply pivots_sound _ h
    intro r q
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp q
    exact congrFun a i
  have d := nonsingular_iff_det_mem_nonZeroDivisors.mp
    (Nonsingular.of_linearIndependent_col (mulVec_injective_iff.mp t))
  exact nonZeroDivisors.ne_zero d

end
end EPI.Incidence.Coble
