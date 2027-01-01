import EPI.TorsionLink

/-! If a specialized collection spans, any vector reducing to zero can be expanded using coefficients reducing to zero. The collection may carry auxiliary data. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

variable {p : Place S K L} {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module L W]

variable {R : Link p V W} {A U : Submodule K V} {B Y : Submodule L W}

theorem list_basis (U : Submodule K V) [Module.Finite K U] :
    ∃ x : Fin (finrank K U) → V, (∀ i, x i ∈ U) ∧ LinearIndependent K x := by
  let b := Module.finBasis K U
  exact ⟨U.subtype ∘ b,fun i => (b i).property,b.linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)⟩

theorem list_rank {n : ℕ} {y : Fin n → W}
    (b : ∀ i, y i ∈ Y) (h : LinearIndependent L y) [Module.Finite L Y] :
    n ≤ finrank L Y := by
  have s : Submodule.span L (Set.range y) ≤ Y := Submodule.span_le.mpr
    (by rintro _ ⟨i,rfl⟩;exact b i)
  have e := Submodule.finrank_mono s
  rwa [finrank_span_eq_card h,Fintype.card_fin] at e

theorem list_spans {n : ℕ} {y : Fin n → W}
    (b : ∀ i, y i ∈ Y) (h : LinearIndependent L y) [Module.Finite L Y]
    (t : finrank L Y ≤ n) {w : W} (a : w ∈ Y) :
    ∃ c : Fin n → L, ∑ i, c i • y i = w := by
  have s : Submodule.span L (Set.range y) ≤ Y := Submodule.span_le.mpr
    (by rintro _ ⟨i,rfl⟩;exact b i)
  have k := Submodule.eq_of_le_of_finrank_le s (by rwa [finrank_span_eq_card h,Fintype.card_fin])
  exact (Submodule.mem_span_range_iff_exists_fun L).mp (by rwa [k])

theorem Link.Reflects.correction [Module.Finite K U] [Module.Finite L Y]
    (h : R.Reflects U Y) (t : finrank L Y ≤ finrank K U) {C : W → Prop}
    (l : ∀ x ∈ U, ∃ y ∈ Y, R.rel x y ∧ C y) {w : W} (m : w ∈ Y) (q : R.rel 0 w) :
    ∃ (y : Fin (finrank K U) → W) (c : Fin (finrank K U) → L),
      (∀ i, C (y i)) ∧ (∀ i, Related p 0 (c i)) ∧ ∑ i, c i • y i = w := by
  obtain ⟨x,a,e⟩ := list_basis U
  choose y b r z using fun i => l (x i) (a i)
  obtain ⟨c,s⟩ := list_spans b (h.independent a b r e) t m
  obtain ⟨u,g,f⟩ := h a b r e U.zero_mem m q c s
  exact ⟨y,c,z,fun i => by simpa only [Fintype.linearIndependent_iff.mp e u g i] using f i,s⟩

theorem Link.Reflects.reflect [Module.Finite K A] [Module.Finite L B]
    (h : R.Reflects U Y) (a : A ≤ U) (b : B ≤ Y) (l : R.Lifts A B)
    (t : finrank L B ≤ finrank K A)
    {x : V} {y : W} (s : x ∈ U) (r : R.rel x y) (g : y ∈ B) : x ∈ A := by
  obtain ⟨u,e,i⟩ := list_basis A
  choose v c f using fun j => l _ (e j)
  have m := fun j => a (e j)
  have n := fun j => b (c j)
  obtain ⟨k,w⟩ := list_spans c (h.independent m n f i) t g
  obtain ⟨d,z,_⟩ := h m n f i s (b g) r k w
  rw [← z]
  exact A.sum_mem fun j _ => A.smul_mem _ (e j)

end
end EPI.Incidence.Coble.Torsion
