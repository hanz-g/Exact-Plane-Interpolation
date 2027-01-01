import EPIPaperIWeightColon

/-! I, §3. The joint filtration at a crossing can be computed before
completion. Specialize, lift the common leading coefficient, divide the
remainder by the parameter and repeat. Relative primality is on the
central fibre, never comaximality at the crossing. -/
namespace EPI.Incidence.Coble.TwoWeights
open EPIPaperI.ActualInitialWeightIdeals
noncomputable section
set_option autoImplicit false
variable {A B : Type*} [CommRing A] [CommRing B]
variable {x y t g : A} {p q w u a b : ℕ}

def joint (x y t : A) (q p w u : ℕ) : Ideal A :=
  Ideal.span {z | ∃ h j k : ℕ, w ≤ q*h+k ∧ u ≤ p*j+k ∧ z = x^h*y^j*t^k}

theorem mem_joint (x y t : A) (q p w u h j k : ℕ)
    (e : w ≤ q*h+k) (d : u ≤ p*j+k) : x^h*y^j*t^k ∈ joint x y t q p w u :=
  Ideal.subset_span ⟨h,j,k,e,d,rfl⟩

theorem joint_le (x y t : A) (q p w u : ℕ) :
    joint x y t q p w u ≤ initialWeightIdeal x t q w ⊓ initialWeightIdeal y t p u := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,j,k,e,d,rfl⟩
  constructor
  · rw [mul_comm (x^i),mul_assoc]
    exact Ideal.mul_mem_left _ _ (monomial_mem_initialWeightIdeal x t q w i k e)
  · rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (monomial_mem_initialWeightIdeal y t p u j k d)

theorem mul_t_joint (h : g ∈ joint x y t q p (w-1) (u-1)) :
    t * g ∈ joint x y t q p w u := by
  unfold joint at h
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,k,hx,hy,rfl⟩ := e
    rw [mul_comm, mul_assoc, ←pow_succ]
    exact mem_joint _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  | zero => rw [mul_zero]; exact Ideal.zero_mem _
  | add _ _ _ _ a b => rw [mul_add]; exact Ideal.add_mem _ a b
  | smul c z _ m =>
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ m

variable {ρ : A →+* B} [DecompositionMonoid B]

theorem Parameter.split_pair (P : Parameter ρ t)
    (cop : IsRelPrime (ρ x) (ρ y)) (hq : 0 < q) (hp : 0 < p)
    (f : g ∈ initialWeightIdeal x t q w) (s : g ∈ initialWeightIdeal y t p u) :
    ∃ r z : A, g = x^ceil w q * y^ceil u p * r + t*z := by
  obtain ⟨r,hr⟩ := cop.pow.mul_dvd (P.special_dvd hq f) (P.special_dvd hp s)
  obtain ⟨d,rfl⟩ := P.onto r
  obtain ⟨z,hz⟩ := P.ker (g - x^ceil w q * y^ceil u p * d)
    (by rw [map_sub,map_mul,map_mul,map_pow,map_pow,hr,sub_self])
  exact ⟨d,z,by rw [← hz,add_sub_cancel]⟩

theorem Parameter.joint_eq [IsDomain A] [IsDomain B] (P : Parameter ρ t)
    (hx : ρ x ≠ 0) (hy : ρ y ≠ 0) (cop : IsRelPrime (ρ x) (ρ y))
    (hq : 0 < q) (hp : 0 < p) (w u : ℕ) :
    joint x y t q p w u = initialWeightIdeal x t q w ⊓ initialWeightIdeal y t p u := by
  refine le_antisymm (joint_le _ _ _ _ _ _ _) ?_
  intro g h
  have hN : w ≤ max w u ∧ u ≤ max w u := ⟨le_max_left _ _,le_max_right _ _⟩
  generalize max w u = N at hN
  induction N generalizing w u g with
  | zero =>
    have one : (1 : A) ∈ joint x y t q p w u := by
      simpa using mem_joint x y t q p w u 0 0 0 (by omega) (by omega)
    simpa using Ideal.mul_mem_left _ g one
  | succ N ih =>
    obtain ⟨r,z,e⟩ := P.split_pair cop hq hp h.1 h.2
    have f : x^ceil w q * y^ceil u p * r ∈ joint x y t q p w u := by
      apply Ideal.mul_mem_right
      simpa using mem_joint x y t q p w u (ceil w q) (ceil u p) 0
        (ceil_min hq w) (ceil_min hp u)
    rw [e] at h ⊢
    apply Ideal.add_mem _ f
    have s := Ideal.sub_mem _ h (joint_le x y t q p w u f)
    rw [add_sub_cancel_left] at s
    exact mul_t_joint (ih (w-1) (u-1) (g := z) ⟨P.colon hx hq s.1,P.colon hy hp s.2⟩ (by omega))

end
end EPI.Incidence.Coble.TwoWeights
