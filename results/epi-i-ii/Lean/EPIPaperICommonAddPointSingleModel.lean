import EPIPaperICommonAddPointSameBranches

/-! I, §8.1. The relative tensor frame and injectivity after twisting follow from the one unpointed model. -/

namespace EPI.FastChain.AddPoint
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open FirstRank SecondRank LineCover EPI.Moment
open MonoidalCategory
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §8.1. Contracting the added line in any local trivialization changes all columns by one and the same unit. -/
open EPI.Incidence.Coble.TwoWeights.Lift (together regular_frame)
variable {T B : X.Modules} {J : X.IdealSheafData}
    (e : T ≅ M ⊗ B) (p : B ⊗ J.sheaf ≅ 𝟙_ X.Modules)

def cut (e : T ≅ M ⊗ B) (p : B ⊗ J.sheaf ≅ 𝟙_ X.Modules) : T ⊗ J.sheaf ≅ M :=
  whiskerRightIso e J.sheaf ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso M p ≪≫ ρ_ M

theorem contract_tensor (f : LineFrame B U) (a : LineFrame J.sheaf U)
    (s : Γ(T,U)) (t : Γ(M,U))
    (k : e.hom.app U s = tmulRight M f.section₀ t) :
    contract (cut e p) a.section₀ s =
      (show Γ(X,U) from ((together f a).via p).section₀) • t := by
  have w := (whiskerRight_app_tmulRight T (L:=J.sheaf) e.hom (U:=U) a.section₀ s).trans
    (congrArg (tmulRight (M ⊗ B) (L:=J.sheaf) (U:=U) a.section₀) k)
  have z := (congrArg ((α_ M B J.sheaf).hom.app U) w).trans
    (associator_hom_app_tmulRight M (L:=B) (G:=J.sheaf) (U:=U) a.section₀ f.section₀ t)
  have y := (congrArg ((M ◁ p.hom).app U) z).trans
    (whiskerLeft_app_tmulRight M p.hom (U:=U) (together f a).section₀ t)
  exact (congrArg ((ρ_ M).hom.app U) y).trans
    (rightUnitor_hom_app_tmulRight M (U:=U) ((together f a).via p).section₀ t)

theorem scalar_unit (f : LineFrame (𝟙_ X.Modules) U) :
    IsUnit (show Γ(X,U) from f.section₀) := by
  obtain ⟨r,v⟩ := f.at_self.surjective (1 : Γ(X,U))
  exact IsUnit.of_mul_eq_one_right r v
end

section
/-! I, §8.1. The relative tensor frame has exactly the unit scaling required on the closed marked open. -/
variable {Y : Scheme.{u}} (i : X ⟶ Y) {V T : Y.Modules} {A : Y.Opens}
    {J : X.IdealSheafData} {D : Frame ((pullback i).obj V) (i ⁻¹ᵁ A) (Fin (m+1))}

theorem scale_at_mark (p : (pullback i).obj T ⊗ J.sheaf ≅ 𝟙_ X.Modules)
    (f : LineFrame T A) (a : LineFrame J.sheaf (i ⁻¹ᵁ A))
    (D : Frame ((pullback i).obj V) (i ⁻¹ᵁ A) (Fin (m+1))) :
    ∃ r : Γ(X,i ⁻¹ᵁ A)ˣ, ∀ j, contract (cut (tensorFibre i V T) p) a.section₀
        ((D.map (moveSections i V f)) j) = (r:Γ(X,i ⁻¹ᵁ A)) • D j := by
  have h := scalar_unit ((EPI.Incidence.Coble.TwoWeights.Lift.together
    (f.onPreimage i) a).via p)
  refine ⟨h.unit,fun j => ?_⟩
  rw [D.map_apply]
  exact contract_tensor _ p (f.onPreimage i) a _ _ (moved_section f (D j))
end

section
/-! I, §8.1. Produce the pointed coefficient comparison and injectivity directly from the single unpointed special model. -/
variable {Y : Scheme.{u}} (i : X ⟶ Y) {V T : Y.Modules} {A : Y.Opens}
    {J : X.IdealSheafData} {D : Frame ((pullback i).obj V) (i ⁻¹ᵁ A) (Fin (m+1))}
open Pole
open EPI.Incidence.Coble.TwoWeights.Lift (regular_frame)
variable {I : X.IdealSheafData} {H : Pole.Branches} {E : ℤ} {z : Fin 3 → K}
    {u : IsAffineOpen (i ⁻¹ᵁ A)} {n : ℕ} {t : K}

theorem from_one [IsIntegral X] [IsLocallyNoetherian X]
    [((pullback i).obj V).IsFinitePresentation]
    (Z : Marked D u I z H E) (s : Nonempty (i ⁻¹ᵁ A))
    (d : J.IsEffectiveCartier) (q : Z.ends.x ∉ J.support) (r : Z.ends.y ∉ J.support)
    (eq : J.ideal ⟨Z.O,Z.ends.aff⟩ = Ideal.span {factor Z.α t})
    (f : LineFrame T A) (p : (pullback i).obj T ⊗ J.sheaf ≅ 𝟙_ X.Modules)
    (size : m+1 = n) {bounds : (ℕ → Polynomial K) → Prop}
    (clear : ∀ D₁ : Frame ((pullback i).obj (V ⊗ T)) (i ⁻¹ᵁ A) (Fin (m+1)),
      OnBranches D₁ Z.P Z.Q Z.ψ n H (E+1) →
      ∃ c, ∀ a : Γ((pullback i).obj (V ⊗ T),⊤), ∃ y, bounds y ∧ displays D₁ Z.P Z.Q Z.φ c a y) :
    Specialization.DenseDetection ((pullback i).obj (V ⊗ T)) (i ⁻¹ᵁ A) ∧
    ∃ c, ∀ a : Γ((pullback i).obj (V ⊗ T),⊤), ∃ y, bounds y ∧
      displays (D.map (moveSections i V f)) Z.P Z.Q Z.φ c a y := by
  let δ := cut (tensorFibre i V T) p
  refine ⟨dense δ d (Z.ends.detect s),?_⟩
  obtain ⟨e,v⟩ := regular_frame d Z.ends.aff _ eq
  obtain ⟨b,k⟩ := scale_at_mark i p f (e.restrict Z.j) D
  obtain ⟨c,h⟩ := clear _ (pointed_expansion δ Z q r e (t:=t) v size)
  refine ⟨b⁻¹*c,fun a => ?_⟩
  obtain ⟨y,h₁,h₂⟩ := h a
  exact ⟨y,h₁,displays_raised δ (e.restrict Z.j) k h₂⟩
end

end
end EPI.FastChain.AddPoint
