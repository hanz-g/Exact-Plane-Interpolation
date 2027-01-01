import EPIPaperICofinalNagata
import EPIPaperIObstructionDescent
import EPI.UpperPropagation
import EPI.GeneralTen

/-! A single finite empty-system test implies the two exact answers
off the strip through multiplicity M, including the upper range.
No nefness or vanishing theorem is an input. -/
namespace EPI.Ten.Nagata
open EPI.PolynomialJet EPIOneMarkedRees BiranII Module EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {n : Fin 10 → ℕ} {d m r S : ℕ}

open EPI.TenSmall EPI.Sextic EPI.Quartet.Criteria
variable {P : Fin 10 → K × K}


/-- For the upper test, the integral adjoint gap pays for rounding. -/
theorem adjoint_gap (a : 10*(m+1)^2 < (d+3)^2) {u : ℕ}
    (b : (d+3)*u < (m+1)*S) (size : (m+2)/2*S ≤ r) :
    3*u < r/S*(S^2-10*u^2) := by
  have h : 3*(m+1) < d+3 := by
    by_contra! t
    nlinarith [Nat.pow_le_pow_left t 2]
  have p : 0 < S := Nat.pos_of_ne_zero (by intro z; simp [z] at b)
  have x := Nat.pow_le_pow_left (show (d+3)*u+1 ≤ (m+1)*S from b) 2
  have y : 6*u < (m+1)*(S^2-10*u^2) := by
    rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
    apply (Nat.mul_lt_mul_left (show 0 < m+1 by omega)).mp
    nlinarith only [x,Nat.mul_le_mul_right (u^2) a.le,Nat.mul_le_mul_right u h.le]
  have z := (Nat.le_div_iff_mul_le p).mpr size
  have j : m+1 ≤ 2*(r/S) := by omega
  have k := y.trans_le (Nat.mul_le_mul_right _ j)
  rw [mul_assoc] at k
  omega

theorem finite_upper (t : EmptyTest r) (v : VeryGeneral P)
    (size : (m+2)/2 * (10*((m+1)/2)) ≤ r)
    (h : 10*(m+1)^2 < (d+3)^2) :
    Function.Surjective (atSites (orders m) P (d+1)) ∧
    planeDim (orders m) P (d+1) = (χ d m).toNat := by
  have a : Function.Surjective (atSites (orders m) P (d+1)) := by
    by_contra fail
    have b : normSq (above (orders m)) < (d+3)^2 := by simpa [normSq,above,orders] using h
    obtain ⟨f,g,_,_,e,l,u,_,_,_,q⟩ := Adjoint.small_any_field v.inj b fail
    have k : (∑ i, e i) ≤ 10*((m+1)/2) := by
      simpa only [orders,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
        using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => l i)
    simp only [product,above,orders,← Finset.mul_sum] at q
    have z : 0 < planeDim e P (f.totalDegree+1) := PlaneProduct.pos_iff.mpr
      ⟨f,(mem_system _ _ _ _).mpr ⟨le_rfl,u⟩,g⟩
    rw [v.minimum,test_with_gap t (adjoint_gap h q ((Nat.mul_le_mul_left _ k).trans size))] at z
    exact lt_irrefl _ z
  refine ⟨a,?_⟩
  have z := Adjoint.jets_onto_iff.mp a
  rw [length_eq] at z
  rw [χ_pospart]
  omega

theorem finite_lower (t : EmptyTest r) (v : VeryGeneral P)
    (size : 10*m^2 ≤ r) (h : d^2 < 10*m^2) :
    Function.Injective (atSites (orders m) P (d+1)) ∧
    planeDim (orders m) P (d+1) = (χ d m).toNat := by
  have z : planeDim (orders m) P (d+1) = 0 := by
    rw [v.minimum]
    apply test_equal t
    have p : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
    have l : 10*m ≤ r/m := (Nat.le_div_iff_mul_le p).mpr (by nlinarith)
    have a : 3*d < 10*m := by
      by_contra! z
      nlinarith [Nat.pow_le_pow_left z 2]
    have j := Nat.mul_le_mul_left ((r/m)^2) (show d^2+1 ≤ 10*m^2 from h)
    have e : 3*d+1 ≤ r/m := a.trans_le l
    nlinarith only [j,Nat.mul_le_mul_left (r/m) e,l,p]
  exact ⟨(space_empty _ _ _).mp z,z.trans (chi_below h).symm⟩

theorem finite_off_strip (t : EmptyTest r) (v : VeryGeneral P)
    (size : 10*m^2 ≤ r)
    (h : ¬ Strip d m) :
    planeDim (orders m) P (d+1) = (χ d m).toNat := by
  by_cases u : m = 0
  · subst m
    rw [χ_pospart,← length_eq]
    exact le_antisymm (by
      have a := (atSites (orders 0) P (d+1)).finrank_range_add_finrank_ker
      rw [lower_dimension] at a
      rw [length_eq,show 10*tri 0 = 0 by rfl,Nat.sub_zero]
      exact (Nat.le_add_left _ _).trans_eq a) (space_lower _ _ _)
  rcases (EPI.Roster.Upper.nonsquare d m (Nat.pos_of_ne_zero u)).lt_or_gt with l|l
  · exact (finite_lower t v size l).2
  rcases (EPI.Roster.Upper.nonsquare (d+3) (m+1) (by omega)).lt_or_gt with g|g
  · exact False.elim (h ⟨by omega,by omega,by exact_mod_cast l,by exact_mod_cast g⟩)
  have a : (m+2)/2 ≤ m := by omega
  have b : (m+1)/2 ≤ m := by omega
  have z : (m+2)/2 * (10*((m+1)/2)) ≤ r := by nlinarith [Nat.mul_le_mul a b]
  exact (finite_upper t v z g).2

end
end EPI.Ten.Nagata
