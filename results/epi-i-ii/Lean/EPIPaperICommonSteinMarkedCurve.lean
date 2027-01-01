import EPIPaperICommonFactorization
import TauCeti.AlgebraicGeometry.Curves.Finite
import EPIPaperICommonFastModelQuarticPencil

/-! I, §7.1. A flat change to a marked curve preserves its generic fibre in the Stein model. -/

namespace EPI.FastChain.Stein
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsProper f]

section
/-! I, §7.1. A proper contraction leaves any nonconstant integral curve fibre unchanged under flat base change. -/
open TopologicalSpace
variable {C T S : Scheme.{u}}

theorem curve_change {g : X ⟶ Y} {p : Y ⟶ S} {b : T ⟶ S}
    {i : C ⟶ X} {h : C ⟶ T} [IsContraction g] [Flat b] [IrreducibleSpace C]
    [NoetherianSpace C] (d : topologicalKrullDim C ≤ 1)
    (a : IsPullback i h (g ≫ p) b) (u : Y.Opens)
    (e : i ⁻¹ᵁ g ⁻¹ᵁ u ≠ ⊥) (n : i ⁻¹ᵁ g ⁻¹ᵁ u ≠ ⊤) :
    IsPullback (i ≫ g) h p b := by
  let t := IsPullback.of_hasPullback p b
  obtain ⟨l,k,r⟩ : ∃ l : C ⟶ pullback p b, IsPullback i l g (pullback.fst p b) ∧
      l ≫ pullback.snd p b = h :=
    ⟨_,a.of_bot' t,t.lift_snd _ _ _⟩
  have : IsContraction l := {
    toIsProper := MorphismProperty.of_isPullback (P := @IsProper) k inferInstance
    isIso_app := isIso_app_of_isPullback_of_flat k (fun U => by infer_instance) }
  have : Nontrivial ↥(pullback p b : Scheme) := by
    obtain ⟨x,hx⟩ : ∃ x, x ∈ i ⁻¹ᵁ g ⁻¹ᵁ u := by
      by_contra h
      exact e (bot_unique fun x a => False.elim (h ⟨x,a⟩))
    by_contra! h₀
    apply n
    apply top_unique
    intro y _
    change (i ≫ g) y ∈ u
    change (i ≫ g) x ∈ u at hx
    rwa [k.w,Scheme.Hom.comp_apply,Subsingleton.elim (l y) (l x),← Scheme.Hom.comp_apply,← k.w]
  have := l.isFinite_of_isDominant d
  have := (isContraction_iff_isIso l).mp inferInstance
  exact t.of_iso (asIso l).symm (.refl _) (.refl _) (.refl _)
    (by simp [k.w]) (by simp [← r]) (by simp) (by simp)
end

section
/-! I, §7.1. The complement of the marked point detects a nonconstant pencil on the geometric generic fibre. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame TopologicalSpace
variable {C S : Scheme.{u}} {K : Type u} [Field K] [C.Over (Spec (.of K))]

theorem at_mark {g : X ⟶ Y} {π : X ⟶ S} {p : Y ⟶ S} {b : Spec (.of K) ⟶ S}
    {i : C ⟶ X} {σ : S ⟶ X} [IsContraction g] [IsSeparated π] [Flat b]
    [C.IsCurveOver K] (a : IsPullback i (C ↘ Spec (.of K)) π b)
    (w : g ≫ p = π) (s : σ ≫ π = 𝟙 _) (u : Y.Opens) (e : g ⁻¹ᵁ u = σ.ker.support.compl) :
    IsPullback (i ≫ g) (C ↘ Spec (.of K)) p b := by
  obtain ⟨m,r,_,k⟩ := pullback_mark i a σ s
  have := m.isClosedImmersion_of_comp_eq_id r
  have t : i ⁻¹ᵁ g ⁻¹ᵁ u = m.ker.support.compl := by
    rw [e,k,Scheme.IdealSheafData.support_comap];rfl
  have d := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) K
  have v : m (IsLocalRing.closedPoint K) ≠ genericPoint C :=
    (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint d.le).mp
      (Scheme.IsCurveOver.coheight_section_eq_one K r)
  have : AlgebraicGeometry.IsNoetherian C := Scheme.IsCurveOver.isNoetherian K C
  refine curve_change d.le (by rwa [w]) u ?_ ?_ <;> rw [t]
  · have h : genericPoint C ∈ m.ker.support.compl := by
      change genericPoint C ∉ (m.ker.support : Set C)
      rw [m.support_ker,m.isClosedEmbedding.isClosed_range.closure_eq]
      rintro ⟨z,hz⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)] at hz
      exact v hz
    intro h₀
    rw [h₀] at h
    exact h
  intro h₀
  have h : m (IsLocalRing.closedPoint K) ∈ m.ker.support.compl := h₀.ge trivial
  exact h (show m (IsLocalRing.closedPoint K) ∈ (m.ker.support : Set C) by
    rw [m.support_ker]; exact subset_closure ⟨_,rfl⟩)
end

end
end EPI.FastChain.Stein
