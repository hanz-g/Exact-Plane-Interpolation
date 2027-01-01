import EPIPaperIIChordCompactTransport
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Paper II, Theorem B. Smooth inverse charts for block insertion and uniform thresholds on compact sets. -/

namespace BiranII.Transport
noncomputable section
set_option autoImplicit false
open Finset
variable {α ι : Type*} [Fintype α] [Fintype ι]

section
/-! Smooth coordinate extensions before restricting to the positive unit spheres. -/
theorem smooth_insert : ContDiff ℝ ⊤
    (fun z : (α ⊕ Unit → ℝ) × (ι → ℝ) => insertBlock z.1 z.2) := by
  apply contDiff_pi.mpr
  rintro (i|i)
  · change ContDiff ℝ ⊤ (fun z : (α ⊕ Unit → ℝ) × (ι → ℝ) => z.1 (Sum.inl i))
    exact (contDiff_apply ℝ (fun _ => ℝ) (Sum.inl i)).comp contDiff_fst
  · change ContDiff ℝ ⊤ (fun z : (α ⊕ Unit → ℝ) × (ι → ℝ) => z.1 (Sum.inr ()) * z.2 i)
    exact ((contDiff_apply ℝ (fun _ => ℝ) (Sum.inr ())).comp contDiff_fst).mul
      ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd)

variable [Nonempty ι]

theorem smooth_block_norm : ContDiffOn ℝ ⊤
    (fun v : α ⊕ ι → ℝ => radius (tailBlock v)) {v | ∀ i, 0 < v i} := by
  have h : ContDiff ℝ ⊤ (fun v : α ⊕ ι → ℝ => ∑ i : ι, v (Sum.inr i)^2) := by
    exact ContDiff.sum (fun i _ => (contDiff_apply ℝ (fun _ => ℝ) (Sum.inr i)).pow 2)
  apply h.contDiffOn.sqrt
  intro v hv
  exact (Real.sqrt_pos.mp (positive_tail hv)).ne'

theorem smooth_inverse : ContDiffOn ℝ ⊤
    (fun v : α ⊕ ι → ℝ => (collapse v,peelBlock v)) {v | ∀ i, 0 < v i} := by
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    rintro (i|i)
    · exact (contDiff_apply ℝ (fun _ => ℝ) (Sum.inl i)).contDiffOn
    · exact smooth_block_norm
  · apply contDiffOn_pi.mpr
    intro i
    exact (contDiff_apply ℝ (fun _ => ℝ) (Sum.inr i)).contDiffOn.div smooth_block_norm
      (fun _ hv => (positive_tail hv).ne')
end

section
/-! The positive block chart as a homeomorphism on arbitrary subsets with the two actual formulas. -/
variable [Nonempty ι] {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}

theorem insert_mem (hx : X ⊆ positiveSphere _) (hy : Y ⊆ positiveSphere _)
    (z : ↥X × ↥Y) : insertBlock z.1.1 z.2.1 ∈ gluedCone X Y := by
  rw [glued_image hx hy]
  exact ⟨(z.1.1,z.2.1),⟨z.1.2,z.2.2⟩,rfl⟩

def blockEquiv (hx : X ⊆ positiveSphere _) (hy : Y ⊆ positiveSphere _) :
    (↥X × ↥Y) ≃ₜ ↥(gluedCone X Y) where
  toFun z := ⟨insertBlock z.1.1 z.2.1,insert_mem hx hy z⟩
  invFun z := (⟨collapse z.1,z.2.2.1⟩,⟨peelBlock z.1,z.2.2.2⟩)
  left_inv z := Prod.ext (Subtype.ext (collapse_insert (hx z.1.2) (hy z.2.2)))
    (Subtype.ext (peel_insert (hx z.1.2) (hy z.2.2)))
  right_inv z := Subtype.ext (insert_peel z.2.1.1)
  continuous_toFun := (continuous_insert.comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk (insert_mem hx hy)
  continuous_invFun := by
    have h : Continuous (fun z : ↥(gluedCone X Y) => (collapse z.1,peelBlock z.1)) :=
      smooth_inverse.continuousOn.comp_continuous continuous_subtypeVal (fun z => z.2.1.1)
    exact (h.fst.subtype_mk (fun z => z.2.2.1)).prodMk (h.snd.subtype_mk (fun z => z.2.2.2))

theorem chart_formulas (hx : X ⊆ positiveSphere _) (hy : Y ⊆ positiveSphere _) :
    (∀ u : ↥X × ↥Y, (blockEquiv hx hy u).1 = insertBlock u.1.1 u.2.1) ∧
    (∀ z : ↥(gluedCone X Y), (((blockEquiv hx hy).symm z).1.1,
      ((blockEquiv hx hy).symm z).2.1) = (collapse z.1,peelBlock z.1)) :=
  ⟨fun _ => rfl,fun _ => rfl⟩
end

section
/-! Paper II, Theorem B, including the explicit inverse on the positive chamber and the two compact thresholds. -/
variable [Nonempty ι] {X : Set (α ⊕ Unit → ℝ)} {Y : Set (ι → ℝ)}

variable {K : Type*} [Field K]

def OpenCones093 (K : Type*) [Field K] (X : Set (α ⊕ Unit → ℝ)) (Y : Set (ι → ℝ)) : Prop :=
  let Z := gluedCone X Y
  Z.Nonempty ∧ asymptoticCone K Z ∧
  Z = (fun z => insertBlock z.1 z.2) '' (X ×ˢ Y) ∧
  (∃ e : (↥X × ↥Y) ≃ₜ ↥Z,
    (∀ u, (e u).1 = insertBlock u.1.1 u.2.1) ∧
      ∀ z, ((e.symm z).1.1,(e.symm z).2.1) = (collapse z.1,peelBlock z.1)) ∧
  ContDiff ℝ ⊤ (fun z : (α ⊕ Unit → ℝ) × (ι → ℝ) => insertBlock z.1 z.2) ∧
  (∃ U : Set (α ⊕ ι → ℝ), IsOpen U ∧ Z ⊆ U ∧
    ContDiffOn ℝ ⊤ (fun v => (collapse v,peelBlock v)) U) ∧
  ∀ S : Set (α ⊕ ι → ℝ), IsCompact S → S ⊆ Z →
    ∃ A : Set (α ⊕ Unit → ℝ), IsCompact A ∧ A ⊆ X ∧
    ∃ Mr Ms a δ : ℝ, 0 < a ∧ 0 < δ ∧
      exactThroughout K A Mr ∧ exactThroughout K (peelBlock '' S) Ms ∧
      (∀ z ∈ S, a ≤ collapse z (.inr ())) ∧
      (∀ z ∈ S, holdsTube A δ (collapse z)) ∧
      exactThroughout K S (incomingThreshold ι Mr Ms a δ) ∧
      exactThroughout K S (Chord.threshold ι Mr Ms a δ)

theorem theoremB093 [CharZero K] (hx : asymptoticCone K X) (hy : asymptoticCone K Y)
    (ex : X.Nonempty) (ey : Y.Nonempty) : OpenCones093 K X Y := by
  obtain ⟨x,px⟩ := ex
  obtain ⟨y,py⟩ := ey
  have a := hx.1.1
  have b := hy.1.1
  refine ⟨⟨_,insert_mem a b (⟨x,px⟩,⟨y,py⟩)⟩,transport hx hy,glued_image a b,
    ⟨blockEquiv a b,chart_formulas a b⟩,smooth_insert,
    ⟨_,open_pos,fun _ h => h.1.1,smooth_inverse⟩,?_⟩
  intro S hS h
  obtain ⟨A,hA,hAX,Mr,Ms,u,δ,hu,hδ,hMr,hMs,w,g,r⟩ := Chord.compact hx hy hS h
  exact ⟨A,hA,hAX,Mr,Ms,u,δ,hu,hδ,hMr,hMs,w,g,
    fun _ p e => r _ p ((Chord.dominates hδ).trans e),r⟩
end

end
end BiranII.Transport
