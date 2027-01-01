import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Paper II, Proposition 4.5: a rational nonnegative unit direction has genuine integral
primitive plane degree and orders, and the orders alone admit a Bézout combination equal to one.
The square identity gives the last conclusion: every common divisor of the orders divides the
plane degree. Consequently every integral order list on the ray is an integral multiple. -/
namespace BiranII
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem original_rational_unit_primitive_orders
    {n : ℕ} (w : Fin n → ℝ) (hW : ∀ i, 0 ≤ w i)
    (hIso : (∑ i,(w i)^2) = 1)
    (hRat : ∀ i, ∃ q : ℚ, w i = (q : ℝ)) :
    ∃ (d : ℤ) (m c : Fin n → ℤ), 0 < d ∧ (∀ i, 0 ≤ m i) ∧
      (∀ i, (m i : ℝ) = (d : ℝ)*w i) ∧
      d*d = (∑ i,m i*m i) ∧ (∑ i,m i*c i) = 1 := by
  classical
  choose q hq using hRat
  let D : ℕ := ∏ i,(q i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  let M (i : Fin n) : ℤ := (q i).num * ((D/(q i).den : ℕ) : ℤ)
  have hM (i : Fin n) : (M i : ℝ) = (D : ℝ)*w i := by
    have hDvd : (q i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    have hDiv : (q i).den * (D/(q i).den) = D := Nat.mul_div_cancel' hDvd
    have hDivR : ((q i).den : ℝ)*((D/(q i).den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast hDiv
    have hDen : ((q i).den : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (q i).pos)
    have hQuot : ((D/(q i).den : ℕ) : ℝ) = (D : ℝ)/((q i).den : ℝ) :=
      (eq_div_iff hDen).mpr ((mul_comm _ _).trans hDivR)
    change (((q i).num * ((D/(q i).den : ℕ) : ℤ) : ℤ) : ℝ) = (D : ℝ)*w i
    rw [Int.cast_mul,Int.cast_natCast,hQuot,hq i,Rat.cast_def]
    ring
  let f : Fin (n+1) → ℤ := Fin.cases (D : ℤ) M
  let g : ℤ := (Finset.univ : Finset (Fin (n+1))).gcd f
  have hgNorm : normalize g = g := Finset.normalize_gcd
  have hgNonneg : 0 ≤ g :=
    (abs_nonneg g).trans_eq ((Int.abs_eq_normalize g).trans hgNorm)
  have hgNe : g ≠ 0 := by
    intro hg
    have hAll : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), f i = 0 :=
      Finset.gcd_eq_zero_iff.mp hg
    have h := hAll 0 (Finset.mem_univ 0)
    change (D : ℤ) = 0 at h
    have hDNe : (D : ℤ) ≠ 0 := by exact_mod_cast hDpos.ne'
    exact hDNe h
  have hgPos : 0 < g := lt_of_le_of_ne hgNonneg hgNe.symm
  obtain ⟨u,hu,hugcd⟩ := Finset.extract_gcd
    (s := (Finset.univ : Finset (Fin (n+1)))) f ⟨0,Finset.mem_univ 0⟩
  let d : ℤ := u 0
  let m (i : Fin n) : ℤ := u i.succ
  have hDF : (D : ℤ) = g*d := hu 0 (Finset.mem_univ 0)
  have hMF (i : Fin n) : M i = g*m i := hu i.succ (Finset.mem_univ i.succ)
  have hDposZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hDpos
  have hd : 0 < d := by
    by_contra h
    have hBad := mul_nonpos_of_nonneg_of_nonpos hgNonneg (le_of_not_gt h)
    rw [← hDF] at hBad
    omega
  have hgReal : (g : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hgPos)
  have hdReal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hDFR : (D : ℝ) = (g : ℝ)*(d : ℝ) := by exact_mod_cast hDF
  have hmReal (i : Fin n) : (m i : ℝ) = (d : ℝ)*w i := by
    have hMFR : (M i : ℝ) = (g : ℝ)*(m i : ℝ) := by exact_mod_cast hMF i
    apply mul_left_cancel₀ hgReal
    rw [← hMFR,hM,hDFR]
    ring
  have hmNonneg (i : Fin n) : 0 ≤ m i := by
    have h : (0 : ℝ) ≤ (m i : ℝ) := by
      rw [hmReal]
      exact mul_nonneg hdReal.le (hW i)
    exact_mod_cast h
  have hSqR : (∑ i,(m i : ℝ)*(m i : ℝ)) = (d : ℝ)^2 := by
    calc
      _ = ∑ i,(d : ℝ)^2*(w i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hmReal]
        ring
      _ = _ := by rw [← Finset.mul_sum,hIso,mul_one]
  have hSq : d*d = ∑ i,m i*m i := by
    have h : (d : ℝ)*(d : ℝ) = ∑ i,(m i : ℝ)*(m i : ℝ) := by
      simpa only [pow_two] using hSqR.symm
    exact_mod_cast h
  obtain ⟨a,ha⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset (Fin (n+1))) u
  rw [hugcd,Fin.sum_univ_succ] at ha
  have hBez : d*a 0 + ∑ i,m i*a i.succ = 1 := ha.symm
  let g' : ℤ := (Finset.univ : Finset (Fin n)).gcd m
  have hMdiv (i : Fin n) : g' ∣ m i :=
    Finset.gcd_dvd (Finset.mem_univ i)
  have hD2 : d^2 = ∑ i,m i*m i := by rw [pow_two,hSq]
  have hDdiv : g' ∣ d := by
    apply (Int.pow_dvd_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp
    rw [hD2]
    exact Finset.dvd_sum (fun i _ => by
      rw [← pow_two]
      exact pow_dvd_pow_of_dvd (hMdiv i) 2)
  have hOneDiv : g' ∣ (1 : ℤ) := by
    rw [← hBez]
    exact dvd_add (dvd_mul_of_dvd_left hDdiv _)
      (Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (hMdiv i) _))
  have hG'Norm : normalize g' = g' := Finset.normalize_gcd
  have hG'Nonneg : 0 ≤ g' :=
    (abs_nonneg g').trans_eq ((Int.abs_eq_normalize g').trans hG'Norm)
  have hG'One := Int.eq_one_of_dvd_one hG'Nonneg hOneDiv
  obtain ⟨c,hc⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset (Fin n)) m
  change g' = ∑ i,m i*c i at hc
  rw [hG'One] at hc
  exact ⟨d,m,c,hd,hmNonneg,hmReal,hSq,hc.symm⟩

theorem original_primitive_order_scale_integral
    {n : ℕ} (m c : Fin n → ℤ) (hBez : (∑ i,m i*c i) = 1)
    (r : ℝ) (v : Fin n → ℤ) (hv : ∀ i, (v i : ℝ) = r*(m i : ℝ)) :
    ∃ t : ℤ, (t : ℝ) = r ∧ ∀ i, v i = t*m i := by
  let t : ℤ := ∑ i,v i*c i
  have hBezR : (∑ i,(m i : ℝ)*(c i : ℝ)) = 1 := by exact_mod_cast hBez
  have ht : (t : ℝ) = r := by
    calc
      _ = ∑ i,(v i : ℝ)*(c i : ℝ) := by
        simp only [t,Int.cast_sum,Int.cast_mul]
      _ = ∑ i,r*((m i : ℝ)*(c i : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hv]
        ring
      _ = _ := by rw [← Finset.mul_sum,hBezR,mul_one]
  refine ⟨t,ht,?_⟩
  intro i
  have h : (v i : ℝ) = (t : ℝ)*(m i : ℝ) := by rw [ht,hv]
  exact_mod_cast h

end
end BiranII
