import EPIPaperIJointWeightedIdeal
import EPIPaperICriticalCrossingFloors

/-! The two profiles in I, §3, on a common affine chart. The use of a
second equation as a factor is vacuous where that equation is a unit.
Both target weights may be lowered by the *same* amount. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u a b : ℕ}

open EPIPaperI.CriticalCrossingFloors

def order (q p a b h : ℕ) := b - q * (a-h) / p

def allowed (x y t : A) (q p a b w : ℕ) : Ideal A :=
  initialWeightIdeal x t q (w+1) ⊔
    Ideal.span {z | ∃ h k : ℕ, q*h+k = w ∧ z = x^h*y^(order q p a b h)*t^k}

theorem allowed_le (x y t : A) (q p a b w : ℕ) :
    allowed x y t q p a b w ≤ initialWeightIdeal x t q w := by
  apply sup_le (monotone_weight _ _ _ (Nat.le_succ w))
  apply Ideal.span_le.mpr
  rintro _ ⟨h,k,l,rfl⟩
  rw [mul_comm (x^h),mul_assoc]
  exact Ideal.mul_mem_left _ _ (monomial_mem_initialWeightIdeal x t q w h k l.ge)

theorem joint_le_allowed (x y t : A) (hq : 0 < q) (hp : 0 < p) (hw : w ≤ q*a)
    (e : w+p*b ≤ u+q*a) : joint x y t q p w u ≤ allowed x y t q p a b w := by
  apply Ideal.span_le.mpr
  rintro _ ⟨h,j,k,f,s,rfl⟩
  rcases f.eq_or_lt with he | hl
  · have hh : h ≤ a := Nat.le_of_mul_le_mul_left (by omega : q*h ≤ q*a) hq
    have hj : order q p a b h ≤ j :=
      fast_symbol_floor_bound p q a b h j w u hp hh (by omega) e (by omega)
    obtain ⟨z,d⟩ := pow_dvd_pow y hj
    rw [d, show x^h*(y^order q p a b h * z)*t^k = z*(x^h*y^order q p a b h*t^k) by ring]
    apply Ideal.mul_mem_left
    apply (le_sup_right : _ ≤ allowed x y t q p a b w)
    exact Ideal.subset_span ⟨h,k,he.symm,rfl⟩
  · apply (le_sup_left : _ ≤ allowed x y t q p a b w)
    rw [mul_comm (x^h),mul_assoc]
    exact Ideal.mul_mem_left _ _ (monomial_mem_initialWeightIdeal x t q _ h k hl)

variable {ρ : A →+* B} [IsDomain A] [IsDomain B] [DecompositionMonoid B]

theorem Parameter.both_allowed (P : Parameter ρ t)
    (hx : ρ x ≠ 0) (hy : ρ y ≠ 0) (cop : IsRelPrime (ρ x) (ρ y))
    (hq : 0 < q) (hp : 0 < p) (hw : w ≤ q*a) (hu : u ≤ p*b) (e : w+p*b = u+q*a)
    (f : g ∈ initialWeightIdeal x t q w) (s : g ∈ initialWeightIdeal y t p u) :
    g ∈ allowed x y t q p a b w ∧ g ∈ allowed y x t p q b a u := by
  constructor
  · apply joint_le_allowed x y t hq hp hw e.le
    rw [P.joint_eq hx hy cop hq hp]
    exact ⟨f,s⟩
  · apply joint_le_allowed y x t hp hq hu e.ge
    rw [P.joint_eq hy hx cop.symm hp hq]
    exact ⟨s,f⟩

theorem Parameter.predecessors (P : Parameter ρ t)
    (hx : ρ x ≠ 0) (hy : ρ y ≠ 0) (cop : IsRelPrime (ρ x) (ρ y))
    (hq : 0 < q) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (f : t*g ∈ initialWeightIdeal x t q (q*a)) (s : t*g ∈ initialWeightIdeal y t p (p*b)) :
    g ∈ allowed x y t q p a b (q*a-1) ∧ g ∈ allowed y x t p q b a (p*b-1) := by
  have := Nat.mul_pos hq ha
  have := Nat.mul_pos hp hb
  exact P.both_allowed hx hy cop hq hp (Nat.sub_le _ _) (Nat.sub_le _ _)
    (by omega) (P.colon hx hq f) (P.colon hy hp s)

end
end EPI.Incidence.Coble.TwoWeights
