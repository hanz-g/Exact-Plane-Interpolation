import EPIPaperICommonEffectivePeriodUnit093

/-! I, §10.1. The norm obstruction and the full separation alternative. -/

namespace EPI.Period
noncomputable section
set_option autoImplicit false

section
/-! Algebraic integrality contradicts uniform contraction at the archimedean places. -/
variable {K L : Type*} [Field K] [Field L] {x s : K} {A j n i m k B : ℕ}
variable [NumberField K]

theorem separated_field_signed (p : x ≠ 0) (z : Aperiodic x)
    (h : Exceptional x n j) (g : Exceptional x m i)
    (a : 1000001 ≤ j) (b : 1000001 ≤ i) (r : j ≤ 10*n) (s : i ≤ 10*m)
    (v : n ≤ 10*j) (e : 2*i = k+2*j) (q : 0 < k) (c : k ≤ 20000) : False := by
  obtain ⟨A,l,d,h⟩ := h
  obtain ⟨B,t,_,g⟩ := g
  obtain ⟨α,f⟩ := h.signed
  obtain ⟨β,y⟩ := g.signed
  have w := sign_product f.1 y.1
  obtain ⟨σ,u⟩ := large_conjugate (signed_integral h w p (by omega) k) (signed_ne p z q w)
  rw [map_mul,map_sub,map_one,map_mul,map_mul,map_pow,xi,map_add,map_pow,map_pow,map_inv₀] at u
  exact (all_signed (show σ x ≠ 0 by simpa using p) (f.map σ) (y.map σ) a v d
    (by omega) (by omega) e c).not_ge u
end

section
/-! The full ten-thousand separation bound, in the original characteristic-zero field. -/
variable {K S : Type*} [Field K] [CommRing S] [IsDomain S] [CharZero K]
    {x : K} {n j m i : ℕ}

theorem Place.separate_10000 (u : Place S K x)
    (h : Exceptional x n j) (g : Exceptional x m i)
    (a : 3 ≤ j) (b : 3 ≤ i) (r : j ≤ 10*n) (s : i ≤ 10*m)
    (v : n ≤ 10*j) (l : j < i) (c : i ≤ j+10000) : False := by
  have d : 1000001 ≤ j := by
    by_contra! y
    exact u.small a (by omega) v h
  have e : 1000001 ≤ i := by omega
  have t : IsIntegral ℚ x := by
    obtain ⟨A,_,_,y⟩ := h
    exact (y.integral u.nz a).tower_top
  let F := IntermediateField.adjoin ℚ ({x} : Set K)
  let : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional t
  let : NumberField F := NumberField.of_module_finite ℚ F
  let y : F := ⟨x,IntermediateField.mem_adjoin_simple_self ℚ x⟩
  let f := algebraMap F K
  have z : f y = x := rfl
  have p : y ≠ 0 := fun k => u.nz (by rw [← z,k,map_zero])
  have o : Aperiodic y := by
    intro m hm hy
    apply u.infinite hm
    rw [← z,← map_pow,hy,map_one]
  exact separated_field_signed p o (Exceptional.pull f h) (Exceptional.pull f g)
    d e r s v (k:=2*(i-j)) (by omega) (by omega) (by omega)
end

section
/-! The larger separated pair in the effective elliptic criterion. -/
open EPI.Tail
variable {K S : Type*} [Field K] [CommRing S] [IsDomain S] [CharZero K]
    {w : K} {d m b b' : ℤ}

/-- Exact numerical alternative in the second test of Proposition
10.1. It covers the smaller pair of bounds as well. -/
theorem Place.choice_4999 (u : Place S K w) (p : Span d m b) (q : Span d m b')
    (l : 2 ≤ |b-b'|) (h : |b-b'| ≤ 4999) :
    Clean w d m b ∨ Clean w d m b' := by
  by_contra! y
  obtain ⟨r,s⟩ := y
  unfold Clean at r s
  push Not at r s
  obtain ⟨n,c,e⟩ := r
  obtain ⟨n',f,g⟩ := s
  obtain ⟨a,t,v⟩ := p n c
  obtain ⟨a',t',v'⟩ := q n' f
  rw [abs_eq_max_neg] at l h
  have i : linearJ d m n-linearJ d m n' = 2*(n'-n) := by unfold linearJ; ring
  unfold Bad at e g
  rcases lt_or_ge n n' with z|z
  · apply u.separate_10000 g e <;> omega
  apply u.separate_10000 e g <;> omega
end

end
end EPI.Period
