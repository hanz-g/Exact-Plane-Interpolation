import EPIPaperICommonDescentGraphComponent
import EPIPaperIThicknessClosedPoint
import EPIPaperICommonThicknessAmbientIdeals

/-! I, §7.3. Fibres of the contraction over the special curve. -/

namespace EPI.FastChain.Descent
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}
open Scheme.IdealSheafData Specialization
variable {i : Z ⟶ Y} {π : Y ⟶ Spec (.of (PowerSeries K))} {b : Z ⟶ Spec (.of K)}
open Plumbing

section
/-! I, §7.3. Lift closed-fibre points to the graph and distinguish ordinary points. -/
open Thickness Coordinate
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {E X : Scheme.{u}} {c : X ⟶ Y} {π₀ : X ⟶ Spec (.of (PowerSeries K))}
    {σ : Spec (.of (PowerSeries K)) ⟶ X} {C : Configuration E π₀}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {x : Z} [IsClosedImmersion i]
open Reciprocal
variable {n : ℕ}
open LineCover (origin origin_closed)
open EPI.Incidence.Coble.Thickness (time_nonunit)

theorem special_cover (C : Configuration E π₀) {p : X}
    (eq : π₀ p = closedPoint (PowerSeries K)) :
    ∃ v, p ∈ Set.range (C.line v) := by
  by_contra! h
  have := C.closed
  have a : Ideal.span {atBase π₀ p PowerSeries.X} = ⊤ := by
    rw [C.central]
    exact top_unique (le_iInf fun v => ((C.line v).stalkIdeal_ker_eq_top_of_notMem_range
      (h v)).ge)
  rw [time_at_base] at a
  exact time_nonunit eq (Ideal.span_singleton_eq_top.mp a)

omit [IsClosedImmersion i] in
theorem closed_preimage (C : Configuration E π₀) (e : c ≫ π = π₀)
    (q : IsPullback i b π (origin K)) {p : X} (h : c p = i x) :
    ∃ v, p ∈ Set.range (C.line v) := by
  apply special_cover C
  calc
    _ = π (c p) := congrArg (fun f : X ⟶ _ => f p) e.symm
    _ = origin K (b x) := (congrArg π h).trans (congrArg (fun f : Z ⟶ _ => f x) q.w)
    _ = _ := by rw [Subsingleton.elim (b x) (closedPoint K),origin_closed]

theorem ordinary_injective {p t : E} (a : D.ν p = x) (b : D.ν t = x) (h : x ∈ D.O) :
    p = t := by
  have := D.iso
  let u : (D.ν ⁻¹ᵁ D.O).toScheme := ⟨p,show D.ν p ∈ D.O from a.symm ▸ h⟩
  let v : (D.ν ⁻¹ᵁ D.O).toScheme := ⟨t,show D.ν t ∈ D.O from b.symm ▸ h⟩
  have r : (D.ν ∣_ D.O) u = (D.ν ∣_ D.O) v := by
    apply D.O.ι.isOpenEmbedding.injective
    have t₀ (x : (D.ν ⁻¹ᵁ D.O).toScheme) :
        D.O.ι ((D.ν ∣_ D.O) x) = D.ν ((D.ν ⁻¹ᵁ D.O).ι x) :=
      congrArg (fun f : _ ⟶ Z => f x) (morphismRestrict_ι D.ν D.O)
    rw [t₀,t₀]
    exact a.trans b.symm
  exact congrArg (D.ν ⁻¹ᵁ D.O).ι ((D.ν ∣_ D.O).isOpenEmbedding.injective r)
end

section
/-! I, §7.3. All internal components and the four attachments map to the expected nodes. -/
open Thickness Coordinate
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {E X : Scheme.{u}} {c : X ⟶ Y} {π₀ : X ⟶ Spec (.of (PowerSeries K))}
    {σ : Spec (.of (PowerSeries K)) ⟶ X} {C : Configuration E π₀}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {x : Z} [IsClosedImmersion i]
open Reciprocal
variable {n : ℕ}
open LineCover (origin origin_closed)
open EPI.Incidence.Coble.Thickness (time_nonunit)
variable (s : Identified C c i D)

include s in
omit [IsClosedImmersion i] in
theorem internal_image (v : Vertex) (h : v ≠ lineV) (p : E) :
    c (C.line v p) = i (longPoint D) ∨ c (C.line v p) = i (shortPoint D) := by
  have t (j : Fin 4) : c (C.cut (EPI.Incidence.Coble.AlgebraicGerm.FastModel.ends j)) = i (D.ν (D.q j (closedPoint K))) := by
    rw [← s.labels]
    exact congrArg (fun f : E ⟶ Y => f (D.q j (closedPoint K))) s.root
  rcases internal_routes v h with ⟨k,l,r,rfl⟩|⟨k,l,r,rfl⟩
  · exact Or.inl (C.components_over longRoute s.collapsed (t 0) k l r p)
  exact Or.inr (C.components_over shortRoute s.collapsed (t 2) k l r p)

theorem cut_on_chain (C : Configuration E π₀) (a : Fin 4) :
    ∃ v, v ≠ lineV ∧ C.cut (EPI.Incidence.Coble.AlgebraicGerm.FastModel.ends a) ∈ Set.range (C.line v) := by
  fin_cases a
  · exact ⟨_,longRoute.internal 1 (by decide) (by decide),
      (C.meet (longRoute.joins_next 0 (by decide))).2⟩
  · exact ⟨_,longRoute.internal 15 (by decide) (by decide),
      (C.meet (longRoute.joins_next 15 le_rfl)).1⟩
  · exact ⟨_,shortRoute.internal 1 (by decide) (by decide),
      (C.meet (shortRoute.joins_next 0 (by decide))).2⟩
  exact ⟨_,shortRoute.internal 5 (by decide) (by decide),
    (C.meet (shortRoute.joins_next 5 le_rfl)).1⟩
end

section
/-! I, §7.3. Fibre dichotomy on the special curve, including the four points of attachment. -/
open Thickness Coordinate
open EPI.Incidence.Coble.FastContacts
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {E X : Scheme.{u}} {c : X ⟶ Y} {π₀ : X ⟶ Spec (.of (PowerSeries K))}
    {σ : Spec (.of (PowerSeries K)) ⟶ X} {C : Configuration E π₀}
    {ρ : E ⟶ Spec (.of K)} {m : Spec (.of K) ⟶ E}
    {D : FourPoint ρ m b} {x : Z} [IsClosedImmersion i]
open Reciprocal
variable {n : ℕ}
open LineCover (origin origin_closed)
open EPI.Incidence.Coble.Thickness (time_nonunit)
variable (s : Identified C c i D)

include s in
theorem fibre_shape (e : c ≫ π = π₀) (q : IsPullback i b π (origin K)) (z : Z) :
    (∀ p : X, c p = i z → ∃ v, v ≠ lineV ∧ p ∈ Set.range (C.line v)) ∨
    ∃ a : E, ∀ p : X, c p = i z → p = C.line lineV a := by
  have at_root (p : E) (r : c (C.line lineV p) = i z) : D.ν p = z :=
    i.isClosedEmbedding.injective
      ((congrArg (fun f : E ⟶ Y => f p) s.root).symm.trans r)
  by_cases h : z ∈ D.O
  · obtain ⟨a,ha⟩ := D.surj z
    right
    refine ⟨a,?_⟩
    intro p t
    obtain ⟨v,u,rfl⟩ := closed_preimage C e q t
    by_cases m : v = lineV
    · subst v
      exact congrArg (C.line lineV) (ordinary_injective (D:=D) (at_root u t) ha h)
    rcases internal_image s v m u with d|d
    · exact (((D.mem z).mp h).1 (i.isClosedEmbedding.injective (t.symm.trans d))).elim
    exact (((D.mem z).mp h).2 (i.isClosedEmbedding.injective (t.symm.trans d))).elim
  left
  intro p t
  obtain ⟨v,u,rfl⟩ := closed_preimage C e q t
  by_cases m : v = lineV
  · subst v
    have n : u ∉ D.ν ⁻¹ᵁ D.O := fun r => h ((at_root u t) ▸ (show D.ν u ∈ D.O from r))
    rw [D.ends] at n
    push Not at n
    obtain ⟨a,rfl⟩ := n
    rw [s.labels]
    exact cut_on_chain C a
  exact ⟨v,m,Set.mem_range_self _⟩
end

end
end EPI.FastChain.Descent
