import BiranIIStalk

/-! Every closed point is in a distinguished neighbourhood containing
    exactly one centre, even when the point is not itself marked. -/
namespace BiranII
noncomputable section
variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
    (x : ι → A →ₐ[K] K)

def isolates (i : ι) (s : A) : Prop :=
  x i s ≠ 0 ∧ ∀ j, j ≠ i → x j s = 0

theorem distinguish {p q : A →ₐ[K] K} (h : p ≠ q) : ∃ a : A, p a ≠ 0 ∧ q a = 0 := by
  by_contra! e
  apply h
  ext a
  by_contra ne
  exact e (a - algebraMap K A (q a)) (by rw [map_sub,p.commutes];exact sub_ne_zero.mpr ne)
    (by rw [map_sub,q.commutes];exact sub_self (q a))

theorem distinguish_two {p q t : A →ₐ[K] K} (h : p ≠ t) (g : q ≠ t) :
    ∃ a : A, p a ≠ 0 ∧ q a ≠ 0 ∧ t a = 0 := by
  obtain ⟨a,pa,ta⟩ := distinguish h
  obtain ⟨b,qb,tb⟩ := distinguish g
  by_cases qa : q a = 0
  · by_cases pb : p b = 0
    · exact ⟨a+b,by rw [map_add,pb,add_zero];exact pa,by rw [map_add,qa,zero_add];exact qb,
        by rw [map_add,ta,tb,add_zero]⟩
    exact ⟨b,pb,qb,tb⟩
  exact ⟨a,pa,qa,ta⟩

theorem isolate_pair [Fintype ι] (h : Function.Injective x)
    (i : ι) (p : A →ₐ[K] K) (g : ∀ j, j ≠ i → p ≠ x j) :
    ∃ s : A, isolates x i s ∧ p s ≠ 0 := by
  classical
  suffices ∀ S : Finset ι, ∃ s : A, x i s ≠ 0 ∧ p s ≠ 0 ∧ ∀ j ∈ S, j ≠ i → x j s = 0 by
    obtain ⟨s,hs,hp,e⟩ := this Finset.univ
    exact ⟨s,⟨hs,fun j => e j (Finset.mem_univ j)⟩,hp⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp,by simp⟩
  | @insert j S _ ih =>
    obtain ⟨s,hs,hp,e⟩ := ih
    by_cases hj : j = i
    · subst j
      exact ⟨s,hs,hp,fun k hk hk' => e k ((Finset.mem_insert.mp hk).resolve_left hk') hk'⟩
    obtain ⟨a,ha,pa,ja⟩ := distinguish_two (p := x i) (fun u => hj (h u.symm)) (g j hj)
    refine ⟨a*s,by rw [map_mul];exact mul_ne_zero ha hs,by rw [map_mul];exact mul_ne_zero pa hp,?_⟩
    intro k hk hk'
    rw [map_mul]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [ja,zero_mul]
    rw [e k hk hk',mul_zero]

theorem isolated_cover [Fintype ι] [Nonempty ι] (h : Function.Injective x)
    (p : A →ₐ[K] K) : ∃ i s, isolates x i s ∧ p s ≠ 0 := by
  by_cases e : ∃ i, p = x i
  · obtain ⟨i,rfl⟩ := e
    exact ⟨i,isolate_pair x h i _ (fun j hj u => hj (h u.symm))⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨i,isolate_pair x h i p (fun j _ u => e ⟨j,u⟩)⟩

end
end BiranII
