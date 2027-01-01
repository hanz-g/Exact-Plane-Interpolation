import EPI.CobleRestriction

/-! Chinese remainders and a finite basis give simultaneous interpolation in every sufficiently large degree. The threshold depends only on the fixed orders and marks. -/
namespace EPI.Incidence.Coble
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial
variable {K : Type*} [Field K] {v : Ten → K × K} {a b : Div}

open Module BiranII LinearMap

theorem jet_bound (inj : Function.Injective v) (n : Ten → ℕ) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → LinearMap.range (atSites n v (d+1)) = ⊤ := by
  classical
  let B := finBasis K (Targets K n)
  choose d c h using fun i => some_degree n v inj (B i)
  refine ⟨univ.sup d,fun D e => top_unique ?_⟩
  rw [← B.span_eq,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  have u : d i ≤ D := (le_sup (f:=d) (mem_univ i)).trans e
  have t : polynomial K (d i+1) (c i) ∈ LinearMap.range (polynomial K (D+1)) := by
    rw [polynomial_range,mem_restrictTotalDegree]
    exact (polynomial_degree _).trans u
  obtain ⟨g,r⟩ := t
  exact ⟨g,by rw [← intersectionJet_polynomial n v inj,r,
    intersectionJet_polynomial n v inj,h]⟩

theorem expected (inj : Function.Injective v) (n : Ten → ℕ) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d →
      jetLength n + finrank K (EPI.PolynomialJet.system n v d) = tri (d+1) := by
  obtain ⟨N,h⟩ := jet_bound inj n
  refine ⟨N,fun d l => ?_⟩
  have t := (atSites n v (d+1)).finrank_range_add_finrank_ker
  rw [h d l,finrank_top,target_dimension,lower_dimension] at t
  rw [system_dimension]
  exact t

theorem cost_exact (a : Div) (w : ∀ i, 0 ≤ a.2 i) :
    2*(jetLength (ordersOf a) : ℤ) = (∑ i, a.2 i ^ 2) + ∑ i, a.2 i := by
  rw [jetLength,Nat.cast_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [cast_tri,ordersOf,Int.toNat_of_nonneg (w i)]
  ring

theorem exact_high (inj : Function.Injective v) (m : Ten → ℤ) (w : ∀ i, 0 ≤ m i) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ b : Div, b.2 = m → N ≤ b.1 →
      2*(finrank K (sections v b):ℤ) = 2 + norm b - Kdot b := by
  obtain ⟨L,h⟩ := expected inj (fun i => (m i).toNat)
  refine ⟨L,by omega,?_⟩
  rintro b rfl d
  have e : 0 ≤ b.1 := by omega
  have l : jetLength (ordersOf b) + finrank K (sections v b) = tri (b.1.toNat+1) :=
    h _ (by omega)
  have p := cost_exact b w
  have q := cast_tri (b.1.toNat+1)
  rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg e] at q
  rw [norm_formula,k_formula]
  have t : (b.1+1)*(b.1+1+1) = b.1^2 + 3*b.1 + 2 := by ring
  omega

end
end EPI.Incidence.Coble
