import EPI.CriticalTests

/-!
One integral principal open *through the given marking*. This allows a
single modular sample to control finitely many multiplicity vectors in
all degrees over every field on which the open has points.
-/
namespace EPIShared.ActualAtSitesMatrix
open BiranII MarkedRankOpen
noncomputable section
set_option autoImplicit false
universe u
variable {K ι : Type*} [Field K] [Fintype ι]

omit [Fintype ι] in
private theorem separation_criterion (S : Finset (ι × ι)) (b : ι × ι → Bool)
    (q : ι → K × K) :
    specialize q (∏ j ∈ S,
      (MvPolynomial.X (j.1,b j) - MvPolynomial.X (j.2,b j))) ≠ 0 ↔
      ∀ j ∈ S, components q (j.1,b j) ≠ components q (j.2,b j) := by
  simp only [map_prod,Finset.prod_ne_zero_iff,map_sub,sub_ne_zero]
  simp [specialize]

theorem integral_distinct_through {p : ι → K × K} (hp : Function.Injective p) :
    ∃ P : MvPolynomial (ι × Bool) ℤ, specialize p P ≠ 0 ∧
      ∀ (L : Type u) [Field L] (q : ι → L × L), specialize q P ≠ 0 → Function.Injective q := by
  classical
  let S := Finset.univ.filter fun j : ι × ι => j.1 ≠ j.2
  let b := fun j : ι × ι => decide ((p j.1).1 ≠ (p j.2).1)
  let P : MvPolynomial (ι × Bool) ℤ := ∏ j ∈ S,
    (MvPolynomial.X (j.1,b j) - MvPolynomial.X (j.2,b j))
  refine ⟨P,(separation_criterion S b p).mpr ?_,?_⟩
  · intro j hj he
    apply (Finset.mem_filter.mp hj).2
    apply hp
    by_cases h : (p j.1).1 = (p j.2).1
    · exact Prod.ext h (by simpa [components,b,h] using he)
    · simp [components,b,h] at he
  · intro L _ q hq i j he
    by_contra hn
    have bad := (separation_criterion S b q).mp hq (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    apply bad
    simp only [components,he]

theorem integral_open_through {α : Type*} [Fintype α]
    {p : ι → K × K} (hp : Function.Injective p)
    (n : α → ι → ℕ) (d : α → ℕ) (h : ∀ a, planeExact (n a) p (d a)) :
    ∃ P : MvPolynomial (ι × Bool) ℤ, specialize p P ≠ 0 ∧
      ∀ (L : Type u) [Field L] (q : ι → L × L), specialize q P ≠ 0 →
        Function.Injective q ∧ ∀ a, planeExact (n a) q (d a) := by
  classical
  obtain ⟨S,hs,distinct⟩ := integral_distinct_through.{u} hp
  choose rows cols good using fun a => (planeExact_iff_minor (n a) p (d a)).mp (h a)
  let M := fun a => ((universalMatrix ℤ (n a) (d a)).submatrix (rows a) (cols a)).det
  refine ⟨S * ∏ a, M a,?_,?_⟩
  · rw [map_mul,map_prod]
    exact mul_ne_zero hs (Finset.prod_ne_zero_iff.mpr (fun a _ => good a))
  · intro L _ q hq
    rw [map_mul,map_prod] at hq
    refine ⟨distinct L q (left_ne_zero_of_mul hq),fun a => ?_⟩
    rw [planeExact_iff_minor]
    exact ⟨rows a,cols a,Finset.prod_ne_zero_iff.mp
      (right_ne_zero_of_mul hq) a (Finset.mem_univ a)⟩

theorem integral_all_through {α : Type*} [Fintype α]
    {p : ι → K × K} (hp : Function.Injective p)
    (n : α → ι → ℕ) (h : ∀ a d, planeExact (n a) p d) :
    ∃ P : MvPolynomial (ι × Bool) ℤ, specialize p P ≠ 0 ∧
      ∀ (L : Type u) [Field L] (q : ι → L × L), specialize q P ≠ 0 →
        Function.Injective q ∧ ∀ a d, planeExact (n a) q d := by
  choose k hk using fun a => critical_exists (jetLength (n a))
  obtain ⟨P,hp,he⟩ := integral_open_through.{u} hp
    (fun x : α × Bool => n x.1) (fun x => if x.2 then k x.1 + 1 else k x.1)
    (fun x => h x.1 _)
  refine ⟨P,hp,fun L _ q hq => ⟨(he L q hq).1,fun a => ?_⟩⟩
  exact (all_cutoffs_iff (hk a)).mpr ⟨(he L q hq).2 (a,false),fun _ => (he L q hq).2 (a,true)⟩

omit [Fintype ι] in
/-- Transfer the same open, and the same labelled integral witness, to a
field of characteristic zero. -/
theorem specialize_ne_zero_of_reduction (L : Type*) [Field L] [CharZero L]
    {z : ι → ℤ × ℤ} {P : MvPolynomial (ι × Bool) ℤ}
    (h : specialize (atIntegers K z) P ≠ 0) :
    specialize (atIntegers L z) P ≠ 0 := by
  rw [specialize_atIntegers] at h ⊢
  exact Int.cast_ne_zero.mpr (fun hz => h (by rw [hz, Int.cast_zero]))

end
end EPIShared.ActualAtSitesMatrix
