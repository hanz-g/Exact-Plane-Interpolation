import EPIPaperICommonThicknessLabelledFibre

/-! I, §7.1. One component off a cut and two components at the cut, with their actual ideals. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Exactly two component ideals at a label, one elsewhere. The preimages of attachments are rational closed points. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
variable {π : X ⟶ Spec (.of (PowerSeries K))}
    {v w : Vertex} {α : Label}

namespace Configuration
variable (d : Configuration E π)

theorem pair_cut (e : joins α v w) :
    (d.line v).ker.stalkIdeal (d.cut α) ⊓ (d.line w).ker.stalkIdeal (d.cut α) =
      Ideal.span {atBase π (d.cut α) PowerSeries.X} := by
  rw [d.central]
  refine le_antisymm (le_iInf fun m => ?_) (le_inf (iInf_le _ _) (iInf_le _ _))
  by_cases u : v = m
  · subst m; exact inf_le_left
  have := d.closed
  by_cases s : d.cut α ∈ Set.range (d.line m)
  · obtain ⟨β,a,h⟩ := d.only u _ (d.meet e).1 s
    have t := d.injective h
    subst β
    rw [at_node e a]
    exact inf_le_right
  rw [(d.line m).stalkIdeal_ker_eq_top_of_notMem_range s]
  exact le_top

theorem off (v : Vertex) (x : E) (h : ∀ w, w ≠ v → d.line v x ∉ Set.range (d.line w)) :
    RingHom.ker ((d.line v).stalkMap x).hom =
      Ideal.span {atBase π (d.line v x) PowerSeries.X} := by
  have := d.closed
  rw [d.central,(d.line v).ker_stalkMap_of_isClosedImmersion]
  refine le_antisymm (le_iInf fun w => ?_) (iInf_le _ _)
  by_cases e : w = v
  · subst w; exact le_rfl
  rw [(d.line w).stalkIdeal_ker_eq_top_of_notMem_range (h w e)]
  exact le_top

theorem end_point [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))]
    [IsAlgClosed K] [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))] {p : E}
    (s : d.line v p = d.cut α) : EndPoint K p := by
  have := d.closed
  have e : (d.line v) ⁻¹' {d.cut α} = {p} := by
    rw [← s]
    exact Set.ext fun z => (d.line v).isClosedEmbedding.injective.eq_iff
  have b : IsClosed ({p} : Set E) := e ▸ (d.points α).preimage (d.line v).continuous
  have := SmoothOfRelativeDimension.smooth 1 (E ↘ Spec (.of K))
  refine ⟨?_,(E ↘ Spec (.of K)).residueDegree_eq_one_of_isClosed b⟩
  have h := topologicalKrullDim_eq_of_smoothOfRelativeDimension (E ↘ Spec (.of K)) (n:=1)
  rw [TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint h.le]
  intro t
  rw [t] at b
  have a (y : E) : y = genericPoint E := (genericPoint_specializes y).mem_closed b rfl
  have : ⨆ y : E, (Order.coheight y : WithBot ℕ∞) ≤ 0 := iSup_le fun y => by
    rw [a y,Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint]
    rfl
  rw [← TauCeti.topologicalKrullDim_eq_iSup_coheight,h] at this
  exact absurd this (by decide)

end Configuration
end

section
/-! I, §7.1. Orient each original ordinary crossing by its two given component ideals. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
variable {π : X ⟶ Spec (.of (PowerSeries K))}
    {v w : Vertex} {α : Label}
variable {π' : Y ⟶ Spec (.of (PowerSeries K))} {c : X ⟶ Y} {y : Y}

theorem from_base (w : c ≫ π' = π) {x : X} (e : c x = y) :
    fromPoint c x e (atBase π' y PowerSeries.X) = atBase π x PowerSeries.X := by
  subst y π
  rw [at_self]
  exact atBase_comp _ _ _ _

theorem base_nonzero [Flat π] (x : X) : atBase π x PowerSeries.X ≠ 0 := by
  intro e
  exact one_ne_zero (atBase_regular (π:=π) x (a₁:=1) (a₂:=0) (by simp [e]))

theorem Configuration.attach [AlgebraicGeometry.IsIntegral E] [AlgebraicGeometry.IsIntegral X]
    [Flat π] (d : Configuration E π) (w₀ : c ≫ π' = π) (edge : joins α v w)
    {p q : E} (s : d.line v p = d.cut α) (r : d.line w q = d.cut α)
    (img : c (d.cut α) = y) :
    ∃ u : Joint (d.line v) (d.line w) p q c (atBase π' y PowerSeries.X), u.x = d.cut α := by
  have := d.closed
  have z : RingHom.ker (fromPoint (d.line v) p s) ⊓ RingHom.ker (fromPoint (d.line w) q r) =
      Ideal.span {atBase π (d.cut α) PowerSeries.X} := by
    rw [branch_ideal,branch_ideal,d.pair_cut edge]
  have := RingHom.ker_isPrime (fromPoint (d.line v) p s)
  have := RingHom.ker_isPrime (fromPoint (d.line w) q r)
  obtain ⟨a,b,h,k,l,m⟩ := orient z (base_nonzero _) (d.ordinary α)
  exact ⟨⟨d.cut α,s,r,img,a,b,(from_base w₀ img).trans h,k,l,m⟩,rfl⟩
end

section
/-! I, §7.1. At an internal vertex the fibre is reduced and cut by the parameter everywhere except the two listed crossings. -/
open EPI.Incidence.Marked (Label)
open EPI.Incidence.Coble.FastContacts
open Scheme.IdealSheafData
open Plumbing TopologicalSpace
variable {π : X ⟶ Spec (.of (PowerSeries K))}
    {v w : Vertex} {α : Label}
variable {π' : Y ⟶ Spec (.of (PowerSeries K))} {c : X ⟶ Y} {y : Y}
variable [AlgebraicGeometry.IsIntegral E] [E.Over (Spec (.of K))] [IsAlgClosed K]
    [SmoothOfRelativeDimension 1 (E ↘ Spec (.of K))] [Flat π]

theorem Configuration.segment (d : Configuration E π)
    (base : c ≫ π' = π) {β : Label} (ne : α ≠ β)
    {p q : E} (l : d.line v p = d.cut α) (r : d.line v q = d.cut β)
    (only : ∀ {γ m}, joins γ v m → γ = α ∨ γ = β)
    (collapsed : ∀ z, c (d.line v z) = y) :
    Component K (d.line v) p q c (atBase π' y PowerSeries.X) := by
  have lp := d.end_point l
  have rq := d.end_point r
  have := d.closed
  have inj := (d.line v).isClosedEmbedding.injective
  have off (z : E) (hp : z ≠ p) (hq : z ≠ q) :
      RingHom.ker ((d.line v).stalkMap z).hom =
        Ideal.span {fromPoint c _ (collapsed z) (atBase π' y PowerSeries.X)} := by
    rw [from_base base]
    apply d.off
    intro m um hm
    obtain ⟨γ,e,t⟩ := d.only um.symm _ (Set.mem_range_self z) hm
    rcases only e with rfl|rfl
    · exact hp (inj (t.trans l.symm))
    exact hq (inj (t.trans r.symm))
  have nz {z : E} (w : EndPoint K z) : genericPoint E ≠ z := by
    intro e
    have f := w.closed
    rw [← e,Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint] at f
    exact zero_ne_one f
  refine ⟨⟨collapsed,?_,off _ (nz lp) (nz rq)⟩,lp,rq,?_,off⟩
  · rw [from_base base]
    exact base_nonzero _
  intro e
  exact ne (d.injective (l.symm.trans ((congrArg (d.line v) e).trans r)))
end

end
end EPI.FastChain.Thickness
