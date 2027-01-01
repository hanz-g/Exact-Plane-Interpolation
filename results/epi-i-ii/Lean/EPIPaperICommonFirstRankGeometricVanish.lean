import EPIPaperICommonFirstRankSpecialFiber
import EPIPaperICommonLineCoverGeometricSpecialization

/-! I, §7.5. Deduce the first geometric upper bound from the enlarged polynomial space. The special sheaf may be nonfree at the nodes. No extra point or full map of sheaves is needed. -/

namespace EPI.FastChain.FirstRank
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §7.5. Pass vanishing from the larger four-pole space to the actual coherent family, with no special-fiber isomorphism. -/
variable {Y C : Scheme.{u}} {V : X.Modules} {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries K)))]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries K))))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (cart : σ.ker.IsEffectiveCartier)
variable [IsDomain Γ(C,i ⁻¹ᵁ U)] {φ : Polynomial K →+* Γ(C,i ⁻¹ᵁ U)}
    {c : Γ(C,i ⁻¹ᵁ U)ˣ} {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)}
    {P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W} {poles : (ℕ → Polynomial K) → Prop}
include a b sσ inside cart

theorem generic_vanish (D : RelativeFrame g i V U m) {x : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (h : Specialization.DenseDetection ((pullback i).obj V) (i ⁻¹ᵁ U))
    (low : Lower K m w poles)
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩ = Ideal.span {φ Polynomial.X})
    (hd : Q.repr (P true - P false) true ∈ ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)^3)
    (hp : ∀ s : Γ((pullback i).obj V,⊤), ∃ p, poles p ∧ displays D.closed P Q φ c s p)
    (J : Submodule L Γ((pullback g).obj V,⊤)) (test : ∀ y ∈ J, D.Test σ.ker w y) :
    J = ⊥ := by
  have := Specialization.regular_from_special a D.aff D.frame h
  have z : ∀ s, D.Reduction σ.ker w s →
      LinearMap.id (R:=K) s ∈ (⊥ : Submodule K Γ((pullback i).obj V,⊤)) := by
    intro s q
    unfold RelativeFrame.Reduction at q
    rw [he] at q hd
    simpa only [LinearMap.id_apply, Submodule.mem_bot] using special_vanish h low hx hu hd hp s q
  obtain ⟨f,r⟩ := RelativeFrame.limit a b sσ inside cart D ht J test _
    (LinearMap.id (R:=K)) Function.injective_id z
  rw [finrank_bot] at r
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero r)
end

section
/-! I, §7.5. The marked special-fibre test yields zero sections on an auxiliary bundle after extending the generic field. No upper test or extra point occurs. -/
open MonoidalCategory
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped TensorProduct
variable {Y C : Scheme.{u}} {V : X.Modules} {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries K)))]
    [SmoothOfRelativeDimension 1 (U.ι ≫ (X ↘ Spec (.of (PowerSeries K))))]
    [C.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    [V.IsFinitePresentation]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (a : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    {σ : Spec (.of (PowerSeries K)) ⟶ X} (sσ : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _)
    (inside : ⊤ ≤ σ ⁻¹ᵁ U) (cart : σ.ker.IsEffectiveCartier)
variable [IsDomain Γ(C,i ⁻¹ᵁ U)] {φ : Polynomial K →+* Γ(C,i ⁻¹ᵁ U)}
    {c : Γ(C,i ⁻¹ᵁ U)ˣ} {W : ModuleCat.{u} Γ(C,i ⁻¹ᵁ U)}
    {P Q : Module.Basis Bool Γ(C,i ⁻¹ᵁ U) W} {poles : (ℕ → Polynomial K) → Prop}
include a b sσ inside cart
variable {Z' : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z'.Over (Spec (.of F))]
    (π : Z' ⟶ Y) (G : IsPullback π (Z' ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
include G

set_option maxRecDepth 5900 in
theorem first_bound (D : RelativeFrame g i V U m) {x : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (h : Specialization.DenseDetection ((pullback i).obj V) (i ⁻¹ᵁ U))
    (low : Lower K m w poles)
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩ = Ideal.span {φ Polynomial.X})
    (hd : Q.repr (P true - P false) true ∈ ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,D.sp⟩)^3)
    (hp : ∀ s : Γ((pullback i).obj V,⊤), ∃ p, poles p ∧ displays D.closed P Q φ c s p)
    (hw : Monotone w)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E m ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso) :
    anyBound F (lineOn π M') ((σ.ker.comap g).comap π) w m (lineOn π T) 0 := by
  have : IsProper (Y ↘ Spec (.of L)) := MorphismProperty.of_isPullback b inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of L))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of L))
  have p : ((σ.ker.comap g).support : Set Y) ⊆ g ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage]
    exact Set.preimage_mono (covered_mark σ sσ inside)
  refine extend_chart G (D:=D') (N:=N) (M:=M') R δ T D.gen d₁ v l _ p hw ?_
  rw [binarySystem_dim D.gen d₁ l iso L]
  suffices e₀ : binarySystem D.gen d₁ l iso L (σ.ker.comap g) w = ⊥ by
    rw [e₀,finrank_bot]
  apply generic_vanish a b sσ inside cart D ht h low hx hu he hd hp
  intro y hy
  unfold RelativeFrame.Test
  rw [e]
  exact binarySystem_test D.gen d₁ l iso L hy
end

end
end EPI.FastChain.FirstRank
