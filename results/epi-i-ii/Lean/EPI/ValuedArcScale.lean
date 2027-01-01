import EPI.ValuedArcProjective

/-! Dividing out the prescribed power of the displacement specializes to the initial homogeneous component, even if the prescribed order is not exact. -/
namespace EPI.Incidence.Coble.ValuedArc
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ι : Type*} {n : ℕ}
variable {π : Place A K L} {τ : Place B K L} {a b : K} {x y : L}
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {u v w : Fin n → K} {U V W : Fin n → L} {c : L}
variable {f r : H n K} {g s : H n L} {q : R K} {q' : R L}
variable {p : K × K} {p' : L × L}
variable {d : ℕ} {F : H 3 K} {G : H 3 L} {P : Fin 3 → K} {P' : Fin 3 → L}
variable {e : FieldOfDefinition →+* K}
open EPI.Leading
variable {z : Fin 2 → K} {Z : Fin 2 → L} {j : R K} {j' : R L} {h : L}

theorem scaled_value (t : Coeff π q q') (x : At π z Z) (b : q' ∈ markedIdeal (0,0) ^ d)
    (a : Related π 0 h) (k : h ≠ 0) :
    Related π (eval z (top d q)) (eval (h • Z) q' / h ^ d) := by
  have r (i : ℕ) :
      Related π (if i = d then eval z (top d q) else 0) (eval (h • Z) (top i q') / h^d) := by
    rcases lt_or_ge i d with w|w
    · have v := lower_zero b w
      rw [unshift] at v
      rw [ite_eq_right w.ne,v,map_zero,zero_div]
      exact .zero _
    rw [(homogeneousComponent_isHomogeneous i q').eval_smul,
      mul_div_right_comm,div_eq_mul_inv,← pow_sub₀ _ k w]
    have l := (a.pow (i-d)).mul ((t.top_pair i).eval_pair x)
    by_cases y : i = d
    · subst i
      simpa only [ite_true,tsub_self,pow_zero,one_mul] using l
    rw [zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne w (Ne.symm y))),zero_mul] at l
    rw [ite_eq_right y]
    exact l
  have g := Related.sum (Finset.range (q'.totalDegree+1)) fun i _ => r i
  rw [← Finset.sum_div,← map_sum,sum_homogeneousComponent] at g
  by_cases m : d ≤ q'.totalDegree
  · rwa [sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le m))] at g
  have k := (t.top_pair d).eval_pair x
  have y : eval z (top d q) = 0 :=
    specializes_zero k (by rw [top,homogeneousComponent_eq_zero _ _ (by omega),map_zero])
  rw [y]
  simpa [y] using g

end
end EPI.Incidence.Coble.ValuedArc
