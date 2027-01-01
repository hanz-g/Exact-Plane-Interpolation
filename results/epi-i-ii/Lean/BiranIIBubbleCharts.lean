import BiranIITwistOutside
import BiranIIBubbleDifference

/-! Physical simultaneous charts for the entire affine part of
    the inner bubble. The punctured plane is treated by Hartogs,
    not by an abstract normality hypothesis on the function algebra. -/
namespace BiranII
noncomputable section
universe u
variable {K : Type u} [Field K]

theorem eval_faithful : Function.Injective (affineEvaluation (K := K)) := by
  intro p q h
  apply Prod.ext
  · have e := DFunLike.congr_fun h (xMinus 0)
    change p.1 - 0 = q.1 - 0 at e
    simpa only [sub_zero] using e
  · have e := DFunLike.congr_fun h (yMinus 0)
    change p.2 - 0 = q.2 - 0 at e
    simpa only [sub_zero] using e

variable {L ι : Type*} [Field L] [Algebra K L] [Algebra (planeRing K) L]
  [IsFractionRing (planeRing K) L] [IsScalarTower K (planeRing K) L]
  [Fintype ι] [Nonempty ι] (n : ι → ℕ) (q : ι → K × K)

omit [Algebra K L] [IsScalarTower K (planeRing K) L] in
theorem bubble_outside (hq : Function.Injective q) {z : L}
    (h : simultaneousOrder (affineEvaluation ∘ q) n z) : regularOutside q z := by
  intro p hp
  obtain ⟨i,s,hs,e⟩ := isolated_cover _ (eval_faithful.comp hq) (affineEvaluation p)
  have hi : affineEvaluation p ≠ affineEvaluation (q i) :=
    fun g => hp ⟨i,(eval_faithful g).symm⟩
  exact twist_outside _ _ hi e (h i s hs)

theorem bubble_charts [CharZero K] [Uncountable K] [IsAlgClosed K] (hq : Function.Injective q) :
    legSections (isolatedChart (affineEvaluation ∘ q) n) = markedAffine L n q := by
  ext z
  rw [isolated_legs,markedAffine,Submodule.mem_iInf]
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := (hartogs_plane q z).mp (bubble_outside n q hq h)
    intro i
    exact ideal_exceptional _ (simultaneous_at _ n (eval_faithful.comp hq) (a := toRing K f)
      h i (axes_vanish (q i)).2 (y_ne _)
      (fun r a e => central_order (q i) (plane_cancel_order _ _ r a e)))
  intro h i s _ f hf hne
  have e : exceptionalOrder (atPoint (affineEvaluation (q i))) (n i) z := h i
  exact Algebra.subset_adjoin (.inl (e f hf hne))

end
end BiranII
