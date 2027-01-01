import BiranIISeed

/-! The numerical semigroup of increases in the leaf count. -/
namespace BiranII
noncomputable section
variable {ι : Type*} [Fintype ι] (d : ι → ℕ)

def attainable (n : ℕ) : Prop := ∃ m : ι → ℕ, n = ∑ i, d i * m i

theorem attainable_zero : attainable d 0 := ⟨0, by simp⟩

theorem attainable_seed (i : ι) : attainable d (d i) := by
  classical
  exact ⟨fun j => if j = i then 1 else 0,by simp⟩

theorem attainable_add {n m : ℕ} (hn : attainable d n) (hm : attainable d m) :
    attainable d (n+m) := by
  obtain ⟨x,rfl⟩ := hn
  obtain ⟨y,rfl⟩ := hm
  exact ⟨x+y,by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]⟩

theorem attainable_mul (k : ℕ) {n : ℕ} (hn : attainable d n) :
    attainable d (n*k) := by
  obtain ⟨x,rfl⟩ := hn
  exact ⟨fun i => x i*k,by simp only [Finset.sum_mul,mul_assoc]⟩

theorem attainable_dvd (b : ℕ) (h : ∀ i, b ∣ d i)
    (n : ℕ) (hn : attainable d n) : b ∣ n := by
  obtain ⟨x,rfl⟩ := hn
  exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_left (h i) _)

def differences (n : ℕ) : Prop :=
  0 < n ∧ ∃ a, attainable d a ∧ attainable d (a+n)

theorem difference_least [Nonempty ι] (h : ∀ i, 0 < d i) :
    ∃ n, differences d n ∧ ∀ i, n ∣ d i := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have u : ∃ n, differences d n :=
    ⟨d i,h i,0,attainable_zero d, by simpa using attainable_seed d i⟩
  let n := Nat.find u
  have g : differences d n := Nat.find_spec u
  refine ⟨n,g,?_⟩
  obtain ⟨hn,a,ha,hb⟩ := g
  intro j
  apply Nat.dvd_of_mod_eq_zero
  by_contra ne
  have r := Nat.mod_lt (d j) hn
  refine Nat.find_min u r ⟨Nat.pos_of_ne_zero ne,(a+n)*(d j/n),
    attainable_mul d _ hb,?_⟩
  rw [add_mul,add_assoc,Nat.div_add_mod]
  exact attainable_add d (attainable_mul d _ ha) (attainable_seed d j)
end
end BiranII
