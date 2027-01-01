import BiranIICountableLine

/-! One and the same tuple of points works for all degrees and
    multiplicities satisfying any family of proved exactness tests. -/
namespace BiranII
noncomputable section
variable {K ι δ : Type*} [Field K] [Fintype ι]

def unpackCoordinates (x : ι × Bool → K) (i : ι) : K × K :=
  (x (i,true), x (i,false))

omit [Fintype ι] in
theorem plane_locus {G : (ι → K × K) → Prop} (h : principalGood G) :
    principalOn (chartEval (lineEvaluation K))
      (fun x : ι × Bool → K => G (unpackCoordinates x)) := by
  obtain ⟨P,⟨p,hp⟩,hg⟩ := h
  refine ⟨MvPolynomial.rename (fun i => (i,Polynomial.X)) P,
    ⟨components p,by rw [line_rename];exact hp⟩,?_⟩
  intro x hx
  have he : components (unpackCoordinates x) = x := by
    funext i
    rcases i with ⟨i,b⟩
    cases b <;> rfl
  apply hg
  rw [he]
  rwa [line_rename] at hx

theorem countable_open [Uncountable K] [Countable δ] [Nonempty δ]
    (G : δ → (ι → K × K) → Prop) (h : ∀ i, principalGood (G i)) :
    ∃ p, ∀ i, G i p := by
  obtain ⟨x,hx⟩ := common_principal (lineEvaluation K) line_avoids
    (fun i x => G i (unpackCoordinates x)) (fun i => plane_locus (h i))
  exact ⟨_,hx⟩

theorem all_generic [Uncountable K] [CharZero K] :
    ∃ p : ι → K × K, Function.Injective p ∧
      ∀ (n : ι → ℕ) (d : ℕ), genericExact K n d → planeExact n p d := by
  classical
  let G := fun (a : (ι → ℕ) × ℕ) (p : ι → K × K) =>
    Function.Injective p ∧ (genericExact K a.1 a.2 → planeExact a.1 p a.2)
  have h : ∀ i, principalGood (G i) := by
    intro i
    by_cases g : genericExact K i.1 i.2
    · obtain ⟨P,hP,he⟩ := g
      exact ⟨P,hP,fun p e => ⟨(he p e).1, fun _ => (he p e).2⟩⟩
    · apply general_distinct
      exact ⟨1,⟨0,by simp⟩,fun _ _ eq => False.elim (g eq)⟩
  obtain ⟨p,hp⟩ := countable_open G h
  exact ⟨p,(hp (0,0)).1,fun n d => (hp (n,d)).2⟩
end
end BiranII
