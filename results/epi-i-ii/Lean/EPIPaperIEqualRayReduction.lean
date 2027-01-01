import EPIPaperISingleEmptyTest

/-! I, §9. Cyclic products and the elementary adjoint bound together
settle the two complementary degree ranges from cofinal empty tests alone.
The public statement is over one marking, with all mixed lower tests
and all smaller multiplicities in an upper test. -/
namespace EPI.Ten.Nagata
open EPI.PolynomialJet EPIOneMarkedRees BiranII Module EPIShared.ActualAtSitesMatrix
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {n : Fin 10 → ℕ} {d m r S : ℕ}
open EPI.TenSmall EPI.Sextic EPI.Quartet.Criteria
variable {P : Fin 10 → K × K}

theorem cofinal_of_asymptotic (M : ℕ)
    (t : ∀ m ≥ M, ∀ d : ℕ, genericDim (orders m) (d+1) = (χ d m).toNat) :
    Cofinal := by
  intro u
  let m := max M u + 1
  have hm : 0 < m := Nat.succ_pos _
  refine ⟨m, (le_max_right M u).trans (Nat.le_succ _), ?_⟩
  exact (t _ ((le_max_left M u).trans (Nat.le_succ _)) (lastBelow m)).trans
    (chi_below ((below_iff hm).mp le_rfl))

theorem mixed_bound (t : Cofinal) (v : VeryGeneral P)
    (h : 0 < planeDim n P (d+1)) : (∑ i, n i)^2 ≤ 10*d^2 := by
  by_contra! k
  rw [v.minimum,cofinal_iff.mp t n d k] at h
  exact (Nat.lt_irrefl 0) h

theorem strict_bound (t : Cofinal) (v : VeryGeneral P)
    (hd : 0 < d) (h : 0 < planeDim n P (d+1)) : (∑ i, n i)^2 < 10*d^2 :=
  (mixed_bound t v h).lt_of_ne (EPI.Roster.Upper.nonsquare _ _ hd)

theorem scaled_nef (t : Cofinal) (v : VeryGeneral P) (m : ℕ) :
    EPI.Adjoint.PointNef P (orders m) := by
  intro f h a ha
  have g : 0 < planeDim a P (f.totalDegree+1) := PlaneProduct.pos_iff.mpr
    ⟨f,(mem_system _ _ _ _).mpr ⟨le_rfl,ha⟩,h⟩
  have z := mixed_bound t v g
  unfold product normSq
  simp only [orders,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_pow]
  exact (Nat.mul_le_mul_left (m^2) z).trans_eq (by ring)

theorem above_nef (t : Cofinal) (v : VeryGeneral P) (m : ℕ) :
    EPI.Adjoint.PointNef P (above (orders m)) := scaled_nef t v (m+1)

theorem upper_test (t : Cofinal) (v : VeryGeneral P)
    (h : 10*(m+1)^2 < (d+3)^2) :
    Function.Surjective (atSites (orders m) P (d+1)) ∧
    planeDim (orders m) P (d+1) = (χ d m).toNat := by
  obtain ⟨_,size,u⟩ := t ((m+2)/2*(10*((m+1)/2)))
  exact finite_upper u v size h

theorem lower_test (t : Cofinal) (v : VeryGeneral P)
    (h : d^2 < 10*m^2) :
    Function.Injective (atSites (orders m) P (d+1)) ∧
    planeDim (orders m) P (d+1) = (χ d m).toNat := by
  obtain ⟨_,size,u⟩ := t (10*m^2)
  exact finite_lower u v size h

theorem off_strip (t : Cofinal) (v : VeryGeneral P)
    (h : ¬ Strip d m) :
    planeDim (orders m) P (d+1) = (χ d m).toNat := by
  obtain ⟨_,size,u⟩ := t (10*m^2)
  exact finite_off_strip u v size h

end
end EPI.Ten.Nagata
