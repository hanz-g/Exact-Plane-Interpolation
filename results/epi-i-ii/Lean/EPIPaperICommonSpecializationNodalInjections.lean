import EPIPaperICommonSpecializationRegularityFromNodes

/-! I, §7.5. The marked frame and the two completed node tests give the global monomorphisms, without an independent flatness hypothesis. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwistedNode
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {x : X}

section
/-! The marked section picks a common chart for both required monomorphisms, using the same special node models. -/
open EPI.FastChain.LineCover TauCeti TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
attribute [local instance] openAlgebra
variable {k : Type u} [Field k] [X.Over (Spec (.of (PowerSeries k)))]
    [IsProper (X ↘ Spec (.of (PowerSeries k)))] [M.IsFinitePresentation]
    {σ : Spec (.of (PowerSeries k)) ⟶ X}
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries k))))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of k))] [IsIntegral C]
    {Y : Scheme.{u}} {O : Y.Opens} {P : Y.Modules} {ν : Y ⟶ C}
    {ρ : (pullback i).obj M ⟶ (pushforward ν).obj P}
    {ι β : Type} [Fintype ι] [DecidableEq ι] [Y.Over (Spec (.of k))]
    {A : AffineFrame k ι P O} {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O}
    {L : (ι → Γ(C,i ⁻¹ᵁ U)) ≃ₗ[Γ(C,i ⁻¹ᵁ U)]
      (sectionsFunctor (i ⁻¹ᵁ U)).obj ((pullback i).obj M)}
    {φ : Polynomial k →+* Γ(C,i ⁻¹ᵁ U)} {D : ι → Γ(C,i ⁻¹ᵁ U)}
    [P.IsQuasicoherent] [IsIso (ν ∣_ (i ⁻¹ᵁ U))] [QuasiCompact ν] [QuasiSeparated ν]
    (a : IsPullback i (C ↘ Spec (.of k)) (X ↘ Spec (.of (PowerSeries k)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k)))))
include a

theorem both_mono (s : σ ≫ (X ↘ Spec (.of (PowerSeries k))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (b : IsAffineOpen U) (B : Frame M U β)
    (r : ScaledBasis ρ j A L φ D) (a₀ : IsAffineOpen O) (y : IsAffineOpen (i ⁻¹ᵁ U))
    {S : Set C} (dS : S.Finite) (cS : ∀ x ∈ S, IsClosed ({x} : Set C))
    (wS : ∀ x ∈ S, NodeAt ((pullback i).obj M) x k)
    (tS : ∀ x ∉ S, Module.IsTorsionFree (C.presheaf.stalk x) (((pullback i).obj M).presheaf.stalk x)) :
    Mono (M.globalSectionsSmul (baseRingToGlobalSections (PowerSeries k) X PowerSeries.X)) ∧
      Mono ρ := by
  have : IsProper (C ↘ Spec (.of k)) := MorphismProperty.of_isPullback a inferInstance
  have : IsNoetherian C := isNoetherian_of_finiteType (C ↘ Spec (.of k))
  obtain ⟨p,_,w,_⟩ := pullback_mark i a σ s
  have v : Nonempty (i ⁻¹ᵁ U) := by
    refine ⟨⟨p (IsLocalRing.closedPoint k),?_⟩⟩
    change (p ≫ i) _ ∈ U
    rw [w]
    exact inside (Set.mem_univ _)
  exact ⟨regular_from_nodes a b B dS cS wS tS v,marked_map_mono dS cS wS tS r a₀ y v⟩
end

section
/-! For the two rational nodes there is no additional assumption on the exceptional set. Distinctness is unnecessary. -/
open EPI.FastChain.LineCover TauCeti TauCeti.AlgebraicGeometry
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
attribute [local instance] openAlgebra
variable {k : Type u} [Field k] [X.Over (Spec (.of (PowerSeries k)))]
    [IsProper (X ↘ Spec (.of (PowerSeries k)))] [M.IsFinitePresentation]
    {σ : Spec (.of (PowerSeries k)) ⟶ X}
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries k))))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of k))] [IsIntegral C]
    {Y : Scheme.{u}} {O : Y.Opens} {P : Y.Modules} {ν : Y ⟶ C}
    {ρ : (pullback i).obj M ⟶ (pushforward ν).obj P}
    {ι β : Type} [Fintype ι] [DecidableEq ι] [Y.Over (Spec (.of k))]
    {A : AffineFrame k ι P O} {j : ν ⁻¹ᵁ (i ⁻¹ᵁ U) ⟶ O}
    {L : (ι → Γ(C,i ⁻¹ᵁ U)) ≃ₗ[Γ(C,i ⁻¹ᵁ U)]
      (sectionsFunctor (i ⁻¹ᵁ U)).obj ((pullback i).obj M)}
    {φ : Polynomial k →+* Γ(C,i ⁻¹ᵁ U)} {D : ι → Γ(C,i ⁻¹ᵁ U)}
    [P.IsQuasicoherent] [IsIso (ν ∣_ (i ⁻¹ᵁ U))] [QuasiCompact ν] [QuasiSeparated ν]
    (a : IsPullback i (C ↘ Spec (.of k)) (X ↘ Spec (.of (PowerSeries k)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=k)))))


omit [IsIntegral C] in
theorem closed_site [IsSeparated (C ↘ Spec (.of k))]
    (q : Spec (.of k) ⟶ C) (h : q ≫ (C ↘ Spec (.of k)) = 𝟙 _) :
    IsClosed ({q (IsLocalRing.closedPoint k)} : Set C) := by
  have : IsClosedImmersion q := q.isClosedImmersion_of_comp_eq_id h
  have e : Set.range q = {q (IsLocalRing.closedPoint k)} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact congrArg q (Subsingleton.elim x _)
    exact fun w => ⟨_,w.symm⟩
  rw [← e]
  exact q.isClosedEmbedding.isClosed_range

include a

theorem two_nodes_mono (s : σ ≫ (X ↘ Spec (.of (PowerSeries k))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (b : IsAffineOpen U) (B : Frame M U β)
    (r : ScaledBasis ρ j A L φ D) (a₀ : IsAffineOpen O) (y : IsAffineOpen (i ⁻¹ᵁ U))
    (q : Fin 2 → (Spec (.of k) ⟶ C))
    (tq : ∀ i, q i ≫ (C ↘ Spec (.of k)) = 𝟙 _)
    (w : ∀ b, NodeAt ((pullback i).obj M) (q b (IsLocalRing.closedPoint k)) k)
    (t : ∀ x, (∀ b, x ≠ q b (IsLocalRing.closedPoint k)) →
      Module.IsTorsionFree (C.presheaf.stalk x) (((pullback i).obj M).presheaf.stalk x)) :
    Mono (M.globalSectionsSmul (baseRingToGlobalSections (PowerSeries k) X PowerSeries.X)) ∧
      Mono ρ := by
  have : IsProper (C ↘ Spec (.of k)) := MorphismProperty.of_isPullback a inferInstance
  let z : Fin 2 → C := fun j => q j (IsLocalRing.closedPoint k)
  apply both_mono a s inside b B r a₀ y (Set.finite_range z)
  · rintro _ ⟨j,rfl⟩
    exact closed_site _ (tq j)
  · rintro _ ⟨j,rfl⟩
    exact w j
  intro x u
  exact t x (fun j e => u ⟨j,e.symm⟩)
end

end
end EPI.FastChain.Specialization
