import EPIPaperICommonFibreFrameTest
import EPIPaperICommonSpecializationCoherentReduction
import EPIPaperICommonLineCoverDirectImage

/-! I, §7.5. Only the frame near the mark is needed to specialize the orders on a coherent sheaf. Direct image along the normalization acts linearly on global sections. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {ι : Type} {m : ℕ} {w : ℕ → ℕ} (g : Y ⟶ X)

section
/-! Pull back a frame of the coherent sheaf on the marked open only. There is no rank assumption elsewhere. -/
abbrev Frame (V : X.Modules) (U : X.Opens) (ι : Type) :=
  Module.Basis ι Γ(X,U) ((sectionsFunctor U).obj V)

def inFrame [Fintype ι] (D : Frame V U ι) (s : Γ(V,⊤)) : ι → Γ(X,U) :=
  D.equivFun (V.presheaf.map U.leTop.op s)

set_option maxRecDepth 3600 in
theorem frame_fibre [V.IsQuasicoherent] (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U))
    (D : Frame V U ι) :
    ∃ c : Frame ((pullback g).obj V) (g ⁻¹ᵁ U) ι, ∀ i, sectionMap g V U (D i) = c i := by
  let O := g ⁻¹ᵁ U
  let W := (pullback g).obj V
  let : Algebra Γ(X,U) Γ(Y,O) := (g.app U).hom.toAlgebra
  let : Module Γ(X,U) Γ(W,O) := Module.compHom _ (algebraMap Γ(X,U) Γ(Y,O))
  have : IsScalarTower Γ(X,U) Γ(Y,O) Γ(W,O) := .of_algebraMap_smul fun _ _ => rfl
  let f : Γ(V,U) →ₗ[Γ(X,U)] Γ(W,O) :=
    { toFun := g.pullbackSections V U
      map_add' := map_add _
      map_smul' := (g.pullbackSections V U).map_smulₛₗ }
  have a : IsBaseChange Γ(Y,O) f := IsBaseChange.of_equiv
    (g.pullbackSectionsEquiv V h k) (g.pullbackSectionsEquiv_one_tmul V h k)
  let D₀ : Module.Basis ι Γ(X,U) Γ(V,U) := D
  let c₀ : Module.Basis ι Γ(Y,O) Γ(W,O) := a.basis D₀
  have hc (i : ι) : f (D₀ i) = c₀ i := (a.basis_apply D₀ i).symm
  exact ⟨c₀,hc⟩

theorem inFrame_fibre [Fintype ι] (D : Frame V U ι)
    (c : Frame ((pullback g).obj V) (g ⁻¹ᵁ U) ι) (hc : ∀ i, sectionMap g V U (D i) = c i)
    (s : Γ(V,⊤)) :
    inFrame c (g.pullbackSections V ⊤ s) = (g.app U).hom ∘ inFrame D s := by
  unfold inFrame
  erw [g.pullbackSections_restrict V ⊤ U.leTop s]
  exact semilinear_coordinates (sectionMap g V U) D c hc _
end

section
/-! Generic flag conditions survive in the marked frame of the closed fibre. The sheaf need only be framed on this one open. -/
variable {A L : Type u} [CommRing A] [IsDomain A] [Field L]
  [Algebra A L] [IsFractionRing A L] [X.Over (Spec (.of A))] [Y.Over (Spec (.of L))]
  {t : Γ(X,U)}
  (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of A))
    (Spec.map (CommRingCat.ofHom (algebraMap A L))))
variable [IsSeparated (X ↘ Spec (.of A))]
  (σ : Spec (.of A) ⟶ X) (sσ : σ ≫ (X ↘ Spec (.of A)) = 𝟙 _)
  (inside : ⊤ ≤ σ ⁻¹ᵁ U)
include sσ inside H

set_option maxRecDepth 3600 in
theorem specialize_orders {C : Scheme.{u}} (i : C ⟶ X)
    (h : IsAffineOpen U) (k : IsAffineOpen (g ⁻¹ᵁ U)) (k₀ : IsAffineOpen (i ⁻¹ᵁ U))
    (cart : σ.ker.IsEffectiveCartier) (ht : σ.ker.ideal ⟨U,h⟩ = Ideal.span {t})
    (D : Frame V U (Fin (m+1)))
    (c : Frame ((pullback g).obj V) (g ⁻¹ᵁ U) (Fin (m+1)))
    (c₀ : Frame ((pullback i).obj V) (i ⁻¹ᵁ U) (Fin (m+1)))
    (bc : ∀ j, sectionMap g V U (D j) = c j)
    (bc₀ : ∀ j, sectionMap i V U (D j) = c₀ j)
    (s : Γ(V,⊤))
    (v : inFrame c (g.pullbackSections V ⊤ s) ∈
      flag ((σ.ker.comap g).ideal ⟨g ⁻¹ᵁ U,k⟩) w m) :
    inFrame c₀ (i.pullbackSections V ⊤ s) ∈
      flag ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,k₀⟩) w m := by
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id sσ
  rw [inFrame_fibre g D c bc,ideal_on_fibre g h k ht] at v
  rw [inFrame_fibre i D c₀ bc₀]
  apply flag_on_fibre i h k₀
  apply descend_flag g H h (section_saturated σ sσ inside h cart ht)
  rw [ht,Ideal.map_span,Set.image_singleton]
  exact v
end

section
/-! Linearity of the restriction into the direct image over the common base. Isomorphisms give a linear equivalence on global sections. -/
variable (K : Type u) [Field K] [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    {ν : Y ⟶ X} [ν.IsOver (Spec (.of K))] {M : Y.Modules}

def topLinear (ρ : V ⟶ (pushforward ν).obj M) : Γ(V,⊤) →ₗ[K] Γ(M,⊤) where
  toFun := topImage ρ
  map_add' := (onImage ρ ⊤).map_add
  map_smul' c s := by
    change onImage ρ ⊤ (baseRingToGlobalSections K X c • s) =
      (baseRingToGlobalSections K Y c) • (topImage ρ s)
    erw [map_smulₛₗ]
    exact congrArg (fun r : Γ(Y,⊤) => r • topImage ρ s) (ν.appTop_baseRingToGlobalSections c)

theorem topLinear_injective (ρ : V ⟶ (pushforward ν).obj M) [Mono ρ] :
    Function.Injective (topLinear K ρ) := topImage_injective

def topEquiv (e : V ≅ (pushforward ν).obj M) : Γ(V,⊤) ≃ₗ[K] Γ(M,⊤) :=
  LinearEquiv.ofBijective (topLinear K e.hom) (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))

theorem topEquiv_apply (e : V ≅ (pushforward ν).obj M) (s : Γ(V,⊤)) :
    topEquiv K e s = topImage e.hom s := rfl
end

end
end EPI.FastChain.LineCover
