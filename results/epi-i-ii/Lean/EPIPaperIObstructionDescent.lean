import EPIPaperIAdjointSmallObstruction
import EPI.PlaneProduct
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The small obstruction over arbitrary fields. Rank, not the exact
orders of a chosen curve over a larger field, descends. Recomputing
the clipped orders can only improve the numerical bound. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
open EPI.Quartet.Criteria
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {p : ι → K × K} {w : ι → ℕ} {f : R K} {d : ℕ}

open EPIShared.ActualAtSitesMatrix

/-- A numerical test using only systems over the ground field. -/
def BadSystem (p : ι → K × K) (w : ι → ℕ) (d : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ 2*n < d+3 ∧ ∃ e : ι → ℕ,
    (∀ i, e i ≤ (w i+1)/2) ∧ 0 < planeDim e p (n+1) ∧
    n*(d+3-n)+normSq e ≤ product (above w) e

theorem bad_of_small (s : SmallObstruction p w d) : BadSystem p w d := by
  obtain ⟨f,h,k,l,e,t,u,_,v,_⟩ := s
  exact ⟨_,k,l,e,t,PlaneProduct.pos_iff.mpr ⟨f,(mem_system _ _ _ _).mpr ⟨le_rfl,u⟩,h⟩,v⟩

theorem half_monotone {x y b : ℕ} (h : x ≤ y) (q : 2*y ≤ b) :
    b*x + y^2 ≤ b*y + x^2 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith only [Nat.mul_le_mul_left z q,Nat.zero_le (z^2)]

theorem improve_cost {a b : ι → ℕ} (le : a ≤ b) (cap : ∀ i, b i ≤ (w i+1)/2) :
    product (above w) a + normSq b ≤ product (above w) b + normSq a := by
  unfold product normSq above
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact half_monotone (le i) (by specialize cap i; omega)

theorem clipped_mono {P : K × K} {a b m : ℕ} (h : Clipped f P m b)
    (u : a ≤ (m+1)/2) (l : f ∈ markedIdeal P ^ a) : a ≤ b := by
  obtain ⟨v,_,e,rfl⟩ := h
  refine le_min ?_ u
  by_contra! t
  exact e (Ideal.pow_le_pow_right t l)

theorem small_of_bad (big : normSq (above w) < (d+3)^2)
    (s : BadSystem p w d) : SmallObstruction p w d := by
  obtain ⟨n,g,k,e,c,y,l⟩ := s
  obtain ⟨f,h,t⟩ := PlaneProduct.pos_iff.mp y
  obtain ⟨q,o⟩ := (mem_system _ _ _ _).mp h
  have v : 0 < f.totalDegree := by
    by_contra! z
    have b : f.totalDegree = 0 := by omega
    have e0 : e = 0 := by
      funext i
      change e i = 0
      by_contra! r
      have u := (marked_iff _ _ f).mp (o i) 0 0 (by omega)
      rw [totalDegree_eq_zero_iff_eq_C.mp b,shift_C] at u
      simp [EPI.PolynomialJet.index] at u
      exact t ((totalDegree_eq_zero_iff_eq_C.mp b).trans (by rw [u,map_zero]))
    simp [e0,normSq,product] at l
    omega
  choose a wgt mem clip _ using fun i => capped_local_power (p i) (w i) t
  have r : e ≤ a := fun i => clipped_mono (clip i) (c i) (o i)
  have j : f.totalDegree*(d+3-f.totalDegree) ≤ n*(d+3-n) := by
    rw [Nat.mul_sub,Nat.mul_sub]
    have x := half_monotone q k.le
    rw [Nat.mul_comm f.totalDegree (d+3),Nat.mul_comm n (d+3),← pow_two,← pow_two]
    omega
  have ub : f.totalDegree*(d+3-f.totalDegree)+normSq a ≤ product (above w) a := by
    have := improve_cost r wgt
    omega
  exact ⟨f,t,v,by omega,a,wgt,mem,clip,ub,negative_obstruction v (by omega) big ub
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (above w) a)⟩

theorem jets_onto_iff :
    Function.Surjective (atSites w p d) ↔ jetLength w + planeDim w p d = tri d := by
  have h := (atSites w p d).finrank_range_add_finrank_ker
  rw [lower_dimension] at h
  unfold planeDim
  rw [← h,add_left_inj,← target_dimension (K:=K),← LinearMap.range_eq_top]
  refine ⟨fun e => by rw [e,finrank_top],fun e => ?_⟩
  exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,e])

theorem small_any_field (hp : Function.Injective p)
    (big : normSq (above w) < (d+3)^2)
    (fail : ¬ Function.Surjective (atSites w p (d+1))) : SmallObstruction p w d := by
  let φ := algebraMap K (AlgebraicClosure K)
  have z : Function.Injective (extendPoints φ p) := by
    intro i j eq
    exact hp (Prod.ext (φ.injective (congrArg Prod.fst eq)) (φ.injective (congrArg Prod.snd eq)))
  have u : ¬ Function.Surjective (atSites w (extendPoints φ p) (d+1)) := by
    rw [jets_onto_iff,planeDim_extend,← jets_onto_iff]
    exact fail
  apply small_of_bad big
  obtain ⟨n,k,b,e,l,y,t⟩ := bad_of_small (small_of_failure z big u)
  rw [planeDim_extend] at y
  exact ⟨n,k,b,e,l,y,t⟩

end
end EPI.Adjoint
