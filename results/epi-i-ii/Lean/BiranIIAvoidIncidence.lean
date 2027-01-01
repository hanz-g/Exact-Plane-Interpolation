import BiranIISecondary
import BiranIIIsolate

/-! Remove all incidences of the centres from a secondary chart.
    A denominator at the common place gives uniqueness of the image. -/
namespace BiranII
noncomputable section
variable {K A B L ι : Type*} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [Field L] [Algebra A L] [Algebra B L]

theorem place_unique [IsFractionRing A L] {p : A →ₐ[K] K} {q r : B →ₐ[K] K}
    (h : samePlace q p L) (g : samePlace r p L) : q = r := by
  ext a
  obtain ⟨b,c,hc,hb,e⟩ := h a
  obtain ⟨d,f,hf,hd,t⟩ := g a
  have eq : b*f = d*c := by
    apply IsFractionRing.injective A L
    rw [map_mul,map_mul,← e,← t,mul_right_comm]
  exact mul_right_cancel₀ (mul_ne_zero hc hf) (by
    have u := congrArg p eq
    rw [map_mul,map_mul,hb,hd,mul_assoc,mul_assoc,mul_comm (p f)] at u
    exact u)

variable (x : ι → A →ₐ[K] K)

def avoidsMarks (L : Type*) [Field L] [Algebra A L] [Algebra B L] (s : B) : Prop :=
  ∀ i (q : B →ₐ[K] K), mutualPlace (x i) q L → q s = 0

theorem avoiding_cover [IsFractionRing A L] [Fintype ι]
    (q : B →ₐ[K] K) (h : ∀ i, ¬ mutualPlace (x i) q L) :
    ∃ s : B, avoidsMarks x L s ∧ q s ≠ 0 := by
  classical
  suffices ∀ I : Finset ι, ∃ s : B, q s ≠ 0 ∧
      ∀ i ∈ I, ∀ r : B →ₐ[K] K, mutualPlace (x i) r L → r s = 0 by
    obtain ⟨s,hs,e⟩ := this Finset.univ
    exact ⟨s,fun i => e i (Finset.mem_univ i),hs⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨s,hs,e⟩ := ih
    obtain ⟨a,ha,t⟩ : ∃ a : B, q a ≠ 0 ∧ ∀ r, mutualPlace (x i) r L → r a = 0 := by
      by_cases g : ∃ r : B →ₐ[K] K, mutualPlace (x i) r L
      · obtain ⟨r,hr⟩ := g
        have ne : q ≠ r := fun e => h i (e.symm ▸ hr)
        obtain ⟨a,ha,he⟩ := distinguish ne
        exact ⟨a,ha,fun w hw => by rw [place_unique hw.2 hr.2,he]⟩
      exact ⟨1,by simp,fun w hw => (g ⟨w,hw⟩).elim⟩
    refine ⟨a*s,by rw [map_mul];exact mul_ne_zero ha hs,?_⟩
    intro j hj r hr
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [t _ hr,zero_mul]
    rw [e j hj _ hr,mul_zero]

end
end BiranII
