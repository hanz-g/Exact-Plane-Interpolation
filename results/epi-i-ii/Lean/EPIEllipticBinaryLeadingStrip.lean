import EPIEllipticBinaryLaurentOrder

/-! One common lower bound for the valuations of every Fourier coefficient. -/
namespace EPI.Elliptic.Binary
noncomputable section
set_option autoImplicit false
open PowerSeries Filter Topology
open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {K : Type*} [Field K]
attribute [local instance] discreteK discreteK'
variable {f g : ℤ → PowerSeries K}
variable {t n m : ℕ} {a b : ℤ} {F G : ℤ → PowerSeries K}
variable {h N : ℤ} {R : (LaurentSeries K)ˣ} {A : Fin (n+1) → ℤ → LaurentSeries K}
variable {Z : Fin 2 → ℤ → LaurentSeries K}
variable {L P : (PowerSeries K)ˣ} {i : Fin (n+1)} {v : ℤ}

theorem order_parameter : (parameter K).val.order = 1 := by
  change (HahnSeries.ofPowerSeries ℤ K PowerSeries.X).order = 1
  rw [HahnSeries.ofPowerSeries_X,HahnSeries.order_single one_ne_zero]

theorem Base.minimum (q : 0 < h) (e : 2*N = n+h)
    (a : Base h N (point L) A) (ne : A ≠ 0) :
    ∃ r : ℤ, (∃ i v, A i v ≠ 0 ∧ (A i v).order = r) ∧
      ∀ i v, A i v ≠ 0 → r ≤ (A i v).order := by
  let u := initial n h N (point L) ⟨A,a⟩
  obtain ⟨b,hb⟩ := (Set.finite_range (fun p => (offset u p).order)).bddBelow
  let D (r : ℤ) := ∃ i v, A i v ≠ 0 ∧ (A i v).order = r
  have bd : ∃ b, ∀ z, D z → b ≤ z := by
    refine ⟨b,?_⟩
    rintro z ⟨i,v,w,rfl⟩
    have w' : A i v = includePS K (regular n N L i v h) * offset u (slot q i v) := by
      rw [← regular_factor q L u]
      exact congrFun (congrFun (a.coefficient q e) i) v
    rw [w'] at w ⊢
    rw [HahnSeries.order_mul (left_ne_zero_of_mul w) (right_ne_zero_of_mul w)]
    exact (hb (Set.mem_range_self (slot q i v))).trans
      (le_add_of_nonneg_left (order_integral _))
  have ns : ∃ z, D z := by
    by_contra hx
    exact ne (funext fun i => funext fun v => by
      by_contra hz
      exact hx ⟨_,i,v,hz,rfl⟩)
  obtain ⟨d,t,w⟩ := Int.exists_least_of_bdd bd ns
  exact ⟨d,t,fun i v nz => w _ ⟨i,v,nz,rfl⟩⟩

end
end EPI.Elliptic.Binary
