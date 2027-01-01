import EPI.NearIdeal

/-! Raising the ordinary order removes precisely the row in its old degree.
The truncation at zero is included in the comparison of the four weights. -/
namespace EPI.Adjoint.Near
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
noncomputable section
set_option autoImplicit false
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.PlaneLine
variable {K : Type*} [Field K] {a b c d x : K × K} {f g l : R K} {n m j : ℕ}

variable (o : Cluster K)
variable (p : K × K) (w : Orders)

theorem raise_one (v : ℕ) (l : R K) (a : Weight 0 (n+1) f) :
    Weight l (n+1+(v-1)) f ↔ Weight l (n+v) f := by
  cases v with
  | zero => exact iff_of_true (a.higher l) ((a.higher l).mono (Nat.le_succ _))
  | succ v => rw [Nat.succ_sub_one,show n+1+v = n+v.succ by omega]

theorem next_order :
    Weight 0 (n+1) f ↔ Weight 0 n f ∧ top n f = 0 := by
  constructor
  · intro h
    have x := h n
    simp only [Nat.add_sub_cancel_left,pow_one,zero_dvd_iff] at x
    exact ⟨h.mono (Nat.le_succ _),x⟩
  rintro ⟨r,t⟩ j
  rcases lt_trichotomy j n with l|rfl|l
  · have a := r j
    rw [zero_pow (by omega : n-j ≠ 0),zero_dvd_iff] at a
    rw [a];exact dvd_zero _
  · rw [t];exact dvd_zero _
  · rw [Nat.sub_eq_zero_of_le l,pow_zero];exact one_dvd _

theorem up_iff (f : R K) :
    f ∈ node o p w.up ↔ f ∈ node o p w ∧ top w.l (shift p f) = 0 := by
  rw [mem_node,mem_node]
  simp only [Orders.up]
  constructor
  · rintro ⟨a,b,c,d⟩
    obtain ⟨r,t⟩ := next_order.mp a
    exact ⟨⟨r,(raise_one _ _ a).mp b,(raise_one _ _ a).mp c,(raise_one _ _ a).mp d⟩,t⟩
  rintro ⟨⟨a,b,c,d⟩,t⟩
  have x := next_order.mpr ⟨a,t⟩
  exact ⟨x,(raise_one _ _ x).mpr b,(raise_one _ _ x).mpr c,(raise_one _ _ x).mpr d⟩

theorem up_le : node o p w.up ≤ node o p w :=
  fun f h => ((up_iff o p w f).mp h).1

theorem first_row (h : f ∈ node o p w) : w.divisor o 0 ∣ top w.l (shift p f) := by
  obtain ⟨_,a,b,c⟩ := (mem_node o p w f).mp h
  have r := (separate o w (le_refl w.l) (f:=top w.l (shift p f))).mpr
    ⟨a w.l,b w.l,c w.l⟩
  rwa [Nat.sub_self] at r

end
end EPI.Adjoint.Near
