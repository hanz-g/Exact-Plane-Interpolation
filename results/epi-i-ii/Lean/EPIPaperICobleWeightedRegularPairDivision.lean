import EPIPaperICobleWeightedCartierLift
import Mathlib.Algebra.Regular.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Separate the V-free term in the (1,2) filtration. For an actual
regular pair (V,U), cancellation by V lowers the threshold exactly two.
These are the local inputs for coefficient independence in grₗ, not
an assertion that a global Coble comparison has been constructed. -/
namespace EPIPaperI.CobleWeightedRegularPairDivision
open EPIPaperI.CobleWeightedCartierLift
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem weight_split_V (U V : R) (n : ℕ) :
    weightIdeal U V n =
      Ideal.span ({U^n} : Set R) ⊔ Ideal.span ({V} : Set R) * weightIdeal U V (n-2) := by
  apply le_antisymm
  · change Ideal.span _ ≤ _
    apply Ideal.span_le.mpr
    rintro _ ⟨a,b,h,rfl⟩
    cases b with
    | zero =>
      have hna : n ≤ a := by omega
      have ha : U^a ∈ Ideal.span ({U^n} : Set R) :=
        Ideal.mem_span_singleton.mpr (pow_dvd_pow U hna)
      change U^a*V^0 ∈
        (Ideal.span ({U^n} : Set R) ⊔ Ideal.span ({V} : Set R) * weightIdeal U V (n-2))
      rw [pow_zero,mul_one]
      exact (le_sup_left : Ideal.span ({U^n} : Set R) ≤ _) ha
    | succ b =>
      have hb : U^a*V^b ∈ weightIdeal U V (n-2) :=
        weight_monomial U V (n-2) a b (by omega)
      have hm : V*(U^a*V^b) ∈ Ideal.span ({V} : Set R) * weightIdeal U V (n-2) :=
        Ideal.mem_span_singleton_mul.mpr ⟨_,hb,rfl⟩
      have hh : V*(U^a*V^b) ∈
          Ideal.span ({U^n} : Set R) ⊔ Ideal.span ({V} : Set R) * weightIdeal U V (n-2) :=
        (le_sup_right : Ideal.span ({V} : Set R) * weightIdeal U V (n-2) ≤ _) hm
      change U^a*V^(b+1) ∈
        (Ideal.span ({U^n} : Set R) ⊔ Ideal.span ({V} : Set R) * weightIdeal U V (n-2))
      rw [show U^a*V^(b+1) = V*(U^a*V^b) by rw [pow_succ]; ac_rfl]
      exact hh
  · apply sup_le
    · apply Ideal.span_le.mpr
      intro x hx
      have he : x = U^n := hx
      subst x
      change U^n ∈ weightIdeal U V n
      simpa only [pow_zero,mul_one] using (weight_monomial U V n n 0 (by omega))
    · have hV : Ideal.span ({V} : Set R) ≤ weightIdeal U V 2 := by
        apply Ideal.span_le.mpr
        intro x hx
        have he : x = V := hx
        subst x
        change V ∈ weightIdeal U V 2
        simpa only [pow_zero,pow_one,one_mul] using (weight_monomial U V 2 0 1 (by decide))
      exact (Ideal.mul_mono hV le_rfl).trans
        ((weight_mul_le U V 2 (n-2)).trans (weight_antitone U V (by omega)))

theorem V_mul_mem_weight_add_two_iff (U V : R)
    (hV : IsLeftRegular V)
    (hU : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({V} : Set R)) U))
    (n : ℕ) (w : R) :
    V*w ∈ weightIdeal U V (n+2) ↔ w ∈ weightIdeal U V n := by
  let J : Ideal R := Ideal.span ({V} : Set R)
  let m : R →+* R ⧸ J := Ideal.Quotient.mk J
  have hV₀ : m V = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by rfl))
  have hs : weightIdeal U V (n+2) =
      Ideal.span ({U^(n+2)} : Set R) ⊔ J * weightIdeal U V n := by
    simpa only [Nat.add_sub_cancel] using (weight_split_V U V (n+2))
  constructor
  · intro hw
    rw [hs] at hw
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨z,hz,he⟩ := Ideal.mem_span_singleton_mul.mp hy
    have hmx : m x = 0 := by
      calc
        _ = m (x+y) := by rw [map_add, ← he, map_mul,hV₀,zero_mul,add_zero]
        _ = _ := by rw [hxy,map_mul,hV₀,zero_mul]
    have hc₀ : m c = 0 := by
      apply IsLeftRegular.pow (n+2) hU
      have hc' : m x = (m U)^(n+2) * m c := by rw [hc,map_mul,map_pow]
      change (m U)^(n+2) * m c = (m U)^(n+2) * 0
      rw [← hc',hmx,mul_zero]
    obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc₀)
    have hcancel : w = U^(n+2)*d+z := by
      apply hV
      calc
        _ = x+y := hxy.symm
        _ = _ := by rw [hc,hd,←he]; ring
    rw [hcancel]
    apply (weightIdeal U V n).add_mem _ hz
    have hU' : U^(n+2) ∈ weightIdeal U V n := by
      simpa only [pow_zero,mul_one] using (weight_monomial U V n (n+2) 0 (by omega))
    simpa only [mul_comm] using (weightIdeal U V n).mul_mem_left d hU'
  · intro hw
    have hV' : V ∈ weightIdeal U V 2 := by
      simpa only [pow_zero,pow_one,one_mul] using (weight_monomial U V 2 0 1 (by decide))
    simpa only [Nat.add_comm 2 n] using (mul_mem_weight hV' hw)

end
end EPIPaperI.CobleWeightedRegularPairDivision
