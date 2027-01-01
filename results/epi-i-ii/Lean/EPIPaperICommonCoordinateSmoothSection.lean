import EPIPaperICommonCompletionPairedNodes

/-! I, §7.1. An affine smooth neighbourhood of the entire mark specializing to the ordinary open. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. An affine neighbourhood of the entire marked section away from both nodes. -/
variable {π : R ⟶ Spec (.of (PowerSeries K))} {i : Z ⟶ R} [IsClosedImmersion i]
    {s : Spec (.of (PowerSeries K)) ⟶ R} {q : Spec (.of K) ⟶ Z} {O : Z.Opens}

theorem shrink_to_ordinary {V : R.Opens} (h : ⊤ ≤ s ⁻¹ᵁ V)
    (g : SmoothOfRelativeDimension 1 (V.ι ≫ π))
    (d : q ≫ i = Completion.center K ≫ s) (w : q (closedPoint K) ∈ O) :
    ∃ W : R.affineOpens, ⊤ ≤ s ⁻¹ᵁ W.val ∧ W.val ≤ V ∧
      SmoothOfRelativeDimension 1 (W.val.ι ≫ π) ∧ i ⁻¹ᵁ W.val ≤ O := by
  obtain ⟨T,u,t⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp O.isOpen
  let S : R.Opens := ⟨T,u⟩
  have e : i ⁻¹ᵁ S = O := SetLike.ext' t
  have z : i (q (closedPoint K)) = s (closedPoint (PowerSeries K)) :=
    (Completion.arc_point d.symm).symm
  have a : s (closedPoint (PowerSeries K)) ∈ V ⊓ S :=
    ⟨h (show closedPoint (PowerSeries K) ∈ (⊤ : (Spec (.of (PowerSeries K))).Opens)
      from trivial),z ▸ (show i (q (closedPoint K)) ∈ S from e.ge w)⟩
  obtain ⟨W,v,r,l⟩ := exists_isAffineOpen_mem_and_subset a
  have m : W ≤ V := l.trans inf_le_left
  refine ⟨⟨W,v⟩,Completion.inside s r,m,?_,fun x hx => e.le (l (a:=i x) hx).2⟩
  change SmoothOfRelativeDimension 1 (W.ι ≫ π)
  rw [← Scheme.homOfLE_ι _ m,Category.assoc]
  exact smoothOfRelativeDimension_comp (n:=0) (m:=1) _ _
end

section
/-! I, §7.1. A neighbourhood through the prescribed section using equality of the two scheme-theoretic markings. -/
variable {π : R ⟶ Spec (.of (PowerSeries K))} {i : Z ⟶ R} [IsClosedImmersion i]
    {s : Spec (.of (PowerSeries K)) ⟶ R} {q : Spec (.of K) ⟶ Z} {O : Z.Opens}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (pullback_mark)
variable {b : Z ⟶ Spec (.of K)}

theorem marked_open [IsSeparated b] [IsSeparated π]
    (v : IsPullback i b π (Completion.center K))
    (u : s ≫ π = 𝟙 _) (r : q ≫ b = 𝟙 _)
    {V : R.Opens} (h : ⊤ ≤ s ⁻¹ᵁ V) (g : SmoothOfRelativeDimension 1 (V.ι ≫ π))
    (d : q.ker = s.ker.comap i) (w : q (closedPoint K) ∈ O) :
    ∃ W : R.affineOpens, ⊤ ≤ s ⁻¹ᵁ W.val ∧ W.val ≤ V ∧
      SmoothOfRelativeDimension 1 (W.val.ι ≫ π) ∧ i ⁻¹ᵁ W.val ≤ O := by
  obtain ⟨t,_,k,m⟩ := pullback_mark i v s u
  have := q.isClosedImmersion_of_comp_eq_id r
  have z : t (closedPoint K) ∈ (t.ker.support : Set Z) :=
    t.range_subset_ker_support ⟨_,rfl⟩
  rw [m,← d,q.support_ker,q.isClosedEmbedding.isClosed_range.closure_eq] at z
  obtain ⟨y,hy⟩ := z
  apply shrink_to_ordinary h g k
  rw [← hy,Subsingleton.elim y (closedPoint K)]
  exact w
end

end
end EPI.FastChain.Coordinate
