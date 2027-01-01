import EPI.AdjointProperBound

/-! I, §9. A small mixed obstruction to any failure of the upper test.
The intersection hypothesis is used only for curves of degree below
half the adjoint degree, and only up to half the prescribed orders. -/
namespace EPI.Adjoint
open BiranII Module LinearMap EPIOneMarkedRees EPI.Leading EPI.PolynomialJet MvPolynomial
open EPI.Quartet.Criteria
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
  {p : ι → K × K} {w : ι → ℕ} {f : R K} {d : ℕ}

theorem negative_obstruction {n D C E σ : ℕ}
    (a : 0 < n) (b : 2*n ≤ D) (h : σ < D^2) (lower : n*(D-n) + E ≤ C)
    (cs : C^2 ≤ σ*E) : n^2 < E ∧ D*n < C := by
  have t : D = n + (D-n) := by omega
  have k : 0 < E := by
    by_contra! l
    have z : E = 0 := by omega
    rw [z,mul_zero] at cs
    nlinarith [Nat.mul_pos a (show 0 < D-n by omega)]
  have y : n^2 < E := by
    by_contra! l
    have j := (square_gap (show n ≤ D-n by omega) l).trans (Nat.pow_le_pow_left lower 2)
    rw [← t] at j
    exact (Nat.mul_lt_mul_of_pos_right h k).not_ge (j.trans cs)
  have l := congrArg (fun z => n*z) t
  exact ⟨y,by nlinarith⟩

def Clipped (f : R K) (P : K × K) (m e : ℕ) : Prop :=
  ∃ n : ℕ, f ∈ markedIdeal P ^ n ∧ f ∉ markedIdeal P ^ (n+1) ∧ e = cap n m

theorem capped_local_power (P : K × K) (m : ℕ) (h : f ≠ 0) :
    ∃ e ≤ (m+1)/2, f ∈ markedIdeal P ^ e ∧ Clipped f P m e ∧
      LocalBound P (markedIdeal P ^ m) f ((m+1)*e) (e^2) := by
  have z : shift P f ≠ 0 := fun eq => h ((shift P).injective (eq.trans (map_zero _).symm))
  obtain ⟨n,t⟩ := order_exists (Or.inl (rfl : (0 : R K) = 0)) z
  let a := m/2
  let b := (m+1)/2
  have v : a+b = m := by unfold a b;omega
  refine ⟨cap n m,min_le_right ..,(ordinary ..).mp (t.1.mono (min_le_left ..)),
    ⟨n,(ordinary ..).mp t.1,fun e => t.2 ((ordinary ..).mpr e),rfl⟩,
    markedIdeal P^a,markedIdeal P^b,⟨a,le_refl _⟩,⟨b,le_refl _⟩,?_,?_⟩
  · intro x i y j
    rw [← v,pow_add]
    exact Ideal.mul_mem_mul i j
  · have l := halves_length t a b (by unfold a b;omega) (by unfold a b;omega)
    rw [v] at l
    exact l.le

def SmallObstruction (p : ι → K × K) (w : ι → ℕ) (d : ℕ) : Prop :=
  ∃ f : R K, f ≠ 0 ∧ 0 < f.totalDegree ∧ 2*f.totalDegree < d+3 ∧
    ∃ e : ι → ℕ, (∀ i, e i ≤ (w i+1)/2) ∧ (∀ i, f ∈ markedIdeal (p i) ^ e i) ∧
      (∀ i, Clipped f (p i) (w i) (e i)) ∧
      f.totalDegree*(d+3-f.totalDegree)+normSq e ≤ product (above w) e ∧
      f.totalDegree^2 < normSq e ∧ (d+3)*f.totalDegree < product (above w) e

theorem small_of_failure [Infinite K] (hp : Function.Injective p)
    (big : normSq (above w) < (d+3)^2)
    (fail : ¬ Function.Surjective (atSites w p (d+1))) : SmallObstruction p w d := by
  let I := powers p w
  have h : ∀ i, AtPoint (p i) (I i) := fun i => ⟨w i,le_rfl⟩
  let _ : ∀ i, Module.Finite K (R K ⧸ I i) := fun i => (h i).finite
  let _ := finite_all p I hp h
  have strict : finrank K (piece (⨅ i, I i) (d+1)) < colength (⨅ i, I i) := by
    by_contra! bad
    apply fail
    have eq : finrank K (sections (⨅ i, I i) (d+1)) + (∑ i, colength (I i)) = tri (d+1) := by
      rw [← length_inf I (separate_ideals p I hp h),add_comm,← piece_dim (⨅ i, I i) (d+1)]
      exact congrArg (· + _) (le_antisymm bad (Submodule.finrank_le _))
    change finrank K (sections (⨅ i, powers p w i) (d+1)) + _ = _ at eq
    rw [plain_sections,system_dimension] at eq
    have e : planeDim w p (d+1) + jetLength w = tri (d+1) := by
      simpa only [I,powers,colength,quotient_length,jetLength] using eq
    have t := (atSites w p (d+1)).finrank_range_add_finrank_ker
    rw [lower_dimension] at t
    unfold planeDim at e
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,target_dimension]
    omega
  obtain ⟨φ,y,z,s⟩ := obstruction _ strict
  let _ : Module.Finite K (AlgebraOf φ) := cofinite s
  obtain ⟨u,v,r⟩ := has_curve (⨅ i, I i)
  obtain ⟨f,m⟩ := minimal_exists φ ⟨u,s v,r⟩
  choose e le mem clipped l using fun i => capped_local_power (p i) (w i) m.2.1
  have ub : colength (radical φ) + normSq e ≤ product (above w) e :=
    upper p I hp φ s m.1 (fun i => (w i+1)*e i) (fun i => (e i)^2) l
  have cs : product (above w) e ^ 2 ≤ normSq (above w)*normSq e :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (above w) e
  have q := (quarter ub cs).trans_lt big
  obtain ⟨a,b,c⟩ := bounds φ y z m q
  have j : 2*f.totalDegree < d+3 := by
    by_contra! o
    rw [show d+3-f.totalDegree = f.totalDegree by omega] at c
    nlinarith
  have l' := (Nat.add_le_add_right c _).trans ub
  exact ⟨f,m.2.1,a,j,e,le,mem,clipped,l',negative_obstruction a b big l' cs⟩

end
end EPI.Adjoint
