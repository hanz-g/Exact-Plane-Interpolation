import EPIPaperICommonFirstRankMarkedNodes
import EPIPaperICommonFirstRankGeometricVanish

/-! I, §§7.1–7.5. The geometric upper bound zero, for the equal and the varied family, from local models of the degeneration. -/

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
/-! I, §7.5. The given marked section supplies an actual point of the special open and the special fibre is locally Noetherian. -/
open MonoidalCategory
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped TensorProduct
variable {Y C : Scheme.{u}} {V : X.Modules} {g : Y ⟶ X} {i : C ⟶ X}
    [X.Over (Spec (.of (PowerSeries K)))]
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
include a sσ inside

theorem closed_mark : ∃ y : C, y ∈ i ⁻¹ᵁ U ∧ y ∈ (σ.ker.comap i).support := by
  obtain ⟨p,_,w,t⟩ := pullback_mark i a σ sσ
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  refine ⟨p z,?_,?_⟩
  · change (p ≫ i) z ∈ U
    rw [w]
    exact inside (Set.mem_univ _)
  rw [← t]
  change p z ∈ (p.ker.support : Set C)
  rw [Scheme.Hom.support_ker]
  exact subset_closure (Set.mem_range_self z)

omit sσ inside in
theorem special_noetherian : IsLocallyNoetherian C := by
  have : IsProper (C ↘ Spec (.of K)) := MorphismProperty.of_isPullback a inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of K))
end

section
/-! I, §§7.1–7.5. The unpointed geometric bound from the marked nodal family, with no hypothesis about poles, special sections or cohomology. -/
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
open Pole
variable [IsIntegral C] {z : Fin 3 → K}
include a b sσ inside cart
variable {Z' : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z'.Over (Spec (.of F))]
    (π : Z' ⟶ Y) (G : IsPullback π (Z' ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
include G

set_option maxRecDepth 6500 in
theorem equal_upper [CharZero K] {d r : ℕ} {t : EPI.Moment.Rotation.Model d r}
    {S : EqualRay.Subdivision t}
    (D : RelativeFrame g i V U t.r.n) {x : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (Z : Marked D.closed D.sp (σ.ker.comap i) z (longShort S) (EPI.Tail.e d r))
    (hz : Function.Injective z) (nz : ∀ j, z j ≠ 0)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E t.r.n ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso) :
    anyBound F (lineOn π M') ((σ.ker.comap g).comap π)
      (EqualRay.weight t) t.r.n (lineOn π T) 0 := by
  obtain ⟨y,u,s⟩ := closed_mark a sσ inside
  have h : Nonempty (i ⁻¹ᵁ U) := ⟨⟨y,u⟩⟩
  have := special_noetherian a
  have q : t.r.n+1 = t.a := Nat.sub_add_cancel (EqualRay.positive t)
  obtain ⟨hx,hu,he⟩ := Z.parameter u s
  obtain ⟨c,hp⟩ := (Z.expansion q).homogeneous q hz
  exact first_bound a b sσ inside cart π G R D ht (Z.ends.detect h) (lower_equal t hz nz)
    hx hu he Z.direction hp (EPI.Incidence.Coble.TwoWeights.mono_order _ _ _ _)
    δ T d₁ v l iso e
end

section
/-! I, §§7.1–7.5. The unpointed geometric bound for the two varying phases, using the first test from the prescribed chains. -/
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
open Pole
variable [IsIntegral C] {z : Fin 3 → K}
include a b sσ inside cart
variable {Z' : Scheme.{u}} {F : Type u} [Field F] [Algebra L F] [Z'.Over (Spec (.of F))]
    (π : Z' ⟶ Y) (G : IsPullback π (Z' ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
include G

open EPI.Moment.Rotation.Wide

set_option maxRecDepth 6500 in
theorem varied_upper {r : Series} {l₁ l₂ : ℕ} {J B : ℕ → ℕ → ℤ} {E : ℤ}
    (D : RelativeFrame g i V U r.n) {x : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (Z : Marked D.closed D.sp (σ.ker.comap i) z (paired r.n l₁ l₂ J B) E)
    (hz : Function.Injective z) (nz : ∀ j, z j ≠ 0)
    (ends : Rounded r l₁ l₂ J B)
    (mono : Monotone w) (step : ∀ i, w (i+1) ≤ w i+3)
    (q : ∀ i, i < r.a → r.q i = w (r.n-i))
    (pos : 0 < r.a) (test : Function.Injective (r.jets z E))
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E r.n ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso) :
    anyBound F (lineOn π M') ((σ.ker.comap g).comap π) w r.n (lineOn π T) 0 := by
  obtain ⟨y,u,s⟩ := closed_mark a sσ inside
  have h : Nonempty (i ⁻¹ᵁ U) := ⟨⟨y,u⟩⟩
  have := special_noetherian a
  have q₀ : r.n+1 = r.a := Nat.sub_add_cancel pos
  obtain ⟨hx,hu,he⟩ := Z.parameter u s
  obtain ⟨c,hp⟩ := (Z.expansion q₀).varied ends q₀ hz
  exact first_bound a b sσ inside cart π G R D ht (Z.ends.detect h)
    (lower_varied r hz nz mono step q pos test)
    hx hu he Z.direction hp mono δ T d₁ v l iso e
end

end
end EPI.FastChain.FirstRank
