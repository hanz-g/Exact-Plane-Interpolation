import EPI.AsymptoticRelabel

/-! Original Paper II Theorem 11.1 compact proof. Choose one actual
oriented diagram family on precisely the positive-radius integral
lists whose unit directions lie in Q. The ordered quartet directions
are kept aligned with the same original cluster o for every list;
all transforms/radii are equal as functions before taking limits.
This is the literal choice block of the existing compact proof. -/
namespace BiranII.OriginalCompactAlignedFamily
open EPI.Quartet EPI.Quartet.Cluster EPI.Quartet.Criteria EPI.Quartet.Asymptotic
open EPI.Endpoint
open scoped BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] [CharZero k]
variable {I : Type w} [Fintype I] {J : Type z} [Fintype J]

theorem actual_original_compact_aligned_family
    (o : J → Cluster k) (Q : Set (Input I J))
    (hPos : ∀ y ∈ Q, ∀ j, 0 < excess (transform y) j) :
    let D := {m : Labels I J → ℕ // EPI.Quartet.Asymptotic.unit m ∈ Q ∧
      0 < EPI.Quartet.Asymptotic.radius m}
    ∃ (sym : D → Symmetries I J) (q : D → J → Cluster k) (n : D → I → ℕ),
      (∀ (t : D) (j : J), oriented (EPI.Quartet.Asymptotic.block (t.val ∘ (sym t).val) j)) ∧
      (∀ (t : D) (j : J), aligned (q t j) (o j)) ∧
      (∀ t : D, totalWeight (n t) (q t) = t.val ∘ (sym t).val) ∧
      ((fun t : D => EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))) =
        (fun t : D => EPI.Quartet.Asymptotic.radius t.val)) ∧
      ((fun t : D => transform (EPI.Quartet.Asymptotic.unit (totalWeight (n t) (q t)))) =
        (fun t : D => transform (EPI.Quartet.Asymptotic.unit t.val))) ∧
      (∀ t : D, 0 < EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))) := by
  classical
  intro D
  choose sym hOrient using fun t : D => global_orientation t.val
  let w (t : D) := t.val ∘ (sym t).val
  have hREq (t : D) : EPI.Quartet.Asymptotic.radius (w t) =
      EPI.Quartet.Asymptotic.radius t.val := reindex_radius (sym t).val t.val
  have hXEq (t : D) : transform (EPI.Quartet.Asymptotic.unit (w t)) =
      transform (EPI.Quartet.Asymptotic.unit t.val) := by
    rw [show EPI.Quartet.Asymptotic.unit (w t) =
      EPI.Quartet.Asymptotic.unit t.val ∘ (sym t).val from reindex_unit (sym t).val t.val]
    exact (sym t).property _
  have hDiag (t : D) (j : J) : ∃ v : Diagram, v.w = block (w t) j := by
    have hz : 0 < EPI.Quartet.Asymptotic.radius (w t) := by rw [hREq t]; exact t.property.2
    have he : 0 < excess (transform (EPI.Quartet.Asymptotic.unit (w t))) j := by
      rw [hXEq t]
      exact hPos _ t.property.1 j
    exact diagram_of_oriented _ (hOrient t j) (balanced (w t) j he hz)
  choose v hv using hDiag
  choose q hqV hAlign using fun (t : D) (j : J) => replace_chart (o j) (v t j)
  let n (t : D) (i : I) := w t (.inl i)
  have hg (t : D) : totalWeight (n t) (q t) = w t := by
    funext b
    rcases b with i|⟨j,k⟩
    · rfl
    · change (q t j).v.w k = w t (.inr (j,k))
      rw [hqV t j]
      exact congrFun (hv t j) k
  have hRfun : (fun t : D => EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t))) =
      (fun t : D => EPI.Quartet.Asymptotic.radius t.val) := by
    funext t
    rw [hg t,hREq t]
  have hXfun : (fun t : D => transform (EPI.Quartet.Asymptotic.unit (totalWeight (n t) (q t)))) =
      (fun t : D => transform (EPI.Quartet.Asymptotic.unit t.val)) := by
    funext t
    rw [hg t,hXEq t]
  have hRpos (t : D) : 0 < EPI.Quartet.Asymptotic.radius (totalWeight (n t) (q t)) := by
    rw [hg t,hREq t]
    exact t.property.2
  exact ⟨sym,q,n,hOrient,hAlign,hg,hRfun,hXfun,hRpos⟩

end
end BiranII.OriginalCompactAlignedFamily
