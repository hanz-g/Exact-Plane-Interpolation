import EPIPaperICommonAddPointJointBounds

/-! I, A and B. A single prescribed marked degeneration suffices for both upper bounds, with the stated rank and the full deficit. -/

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
/-! I, A and B. One set of actual local geometric data is enough for both comparisons. -/
open Pole

/-- Local data on one proper degeneration. No assumptions about section dimensions,
and no point or line bundle for the second test. -/
inductive Degeneration (F : Type u) [Field F] {Z' : Scheme.{u}} [Z'.Over (Spec (.of F))]
    (M₀ : InvertibleSheaf Z') (I : Z'.IdealSheafData) (T₀ : InvertibleSheaf Z')
    {K : Type u} [Field K] (z : Fin 3 → K) (m : ℕ) (H : Pole.Branches) (E : ℤ) : Prop where
  | data {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules} {g : Y ⟶ X} {i : C ⟶ X}
    [IsIntegral C]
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
    (inside : ⊤ ≤ σ ⁻¹ᵁ U)
    [Algebra L F]
    (π : Z' ⟶ Y) (G : IsPullback π (Z' ↘ Spec (.of F)) (Y ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L F))))
    {D' N M' : InvertibleSheaf Y} (R : EPI.ExtRow D'.obj N.obj) [R.E.IsQuasicoherent]
    {l₀ : LineFrame D'.obj (g ⁻¹ᵁ U)}
    (D : RelativeFrame g i V U m)
    (Z : Marked D.closed D.sp (σ.ker.comap i) z H E) (base : OverField Z)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E m ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso)
    (hm : (lineOn π M').obj ≅ M₀.obj) (htw : (lineOn π T).obj ≅ T₀.obj)
    (mark : (σ.ker.comap g).comap π = I)

open Pole
variable {Z' : Scheme.{u}} {F : Type u} [Field F] [Z'.Over (Spec (.of F))]
    [IsSeparated (Z' ↘ Spec (.of F))] [SmoothOfRelativeDimension 1 (Z' ↘ Spec (.of F))]
    {M₀ T₀ : InvertibleSheaf Z'} {I : Z'.IdealSheafData} {k : ℕ}
    {z : Fin 3 → K} {H : Pole.Branches} {E : ℤ} {n : ℕ}

set_option maxRecDepth 6400 in
theorem Degeneration.joint [Infinite K] {B : Type u} [AddCommGroup B] [Module K B]
    [Module.Finite K B] {p₀ p₁ : (ℕ → Polynomial K) → Prop}
    {f : Fin (m+1) → B →ₗ[K] Polynomial K}
    (h : Degeneration F M₀ I T₀ z m H E)
    (size : m+1 = n) (hw : Monotone w)
    (clear₀ : Clears z m n H E p₀) (clear₁ : Clears z m n H (E+1) p₁)
    (low : Lower K m w p₀) (read : SecondRank.Reads f w p₁)
    (dim : Module.finrank K B + k ≤ n) :
    Upper F M₀ I w n T₀ k := by
  cases h with
  | data a b sσ inside π G R D Z base δ T d₁ v l iso e hm htw mark =>
    exact upper a b sσ inside π G R D Z base size hw clear₀ clear₁ low read dim
      δ T d₁ v l iso e hm htw mark
end

section
/-! I, A and B. Specialize both estimates to the exact rank parameters of each test. -/
open Pole
variable {Z' : Scheme.{u}} {F : Type u} [Field F] [Z'.Over (Spec (.of F))]
    [IsSeparated (Z' ↘ Spec (.of F))] [SmoothOfRelativeDimension 1 (Z' ↘ Spec (.of F))]
    {M₀ T₀ : InvertibleSheaf Z'} {I : Z'.IdealSheafData} {k : ℕ}
    {z : Fin 3 → K} {H : Pole.Branches} {E : ℤ} {n : ℕ}
open EPI.Incidence.Coble.TwoWeights.Applications (equal_dimensions equal_deficit)
open EPI.Incidence.Coble.ActualTail (actual_tail_equal_fast_pair)

theorem Degeneration.equal [CharZero K] {d r : ℕ} {t : EPI.Moment.Rotation.Model d r}
    {S : EqualRay.Subdivision t}
    (h : Degeneration F M₀ I T₀ z t.r.n (longShort S) (EPI.Tail.e d r))
    (hz : Function.Injective z) (nz : ∀ j, z j ≠ 0) :
    Upper F M₀ I (EqualRay.weight t) t.a T₀ t.δ.toNat := by
  have q : t.r.n+1 = t.a := Nat.sub_add_cancel (EqualRay.positive t)
  have dim := (equal_dimensions t nz).2
  rw [equal_deficit] at dim
  have deg : EPI.Incidence.Coble.pair
      (EPI.Incidence.Coble.AlgebraicGerm.EqualRay.system d r)
      EPI.Incidence.Coble.Cusp.fast = EPI.Tail.e d r := actual_tail_equal_fast_pair d r
  rw [deg] at dim
  exact h.joint q
    (EPI.Incidence.Coble.TwoWeights.mono_order _ _ _ _) (clears_equal hz) (clears_equal hz)
    (lower_equal t hz nz) (reads_equal t hz nz) dim.le

open EPI.Moment.Rotation.Wide in
theorem Degeneration.varied [Infinite K] {r : Series} {l₁ l₂ : ℕ} {J B : ℕ → ℕ → ℤ}
    (h : Degeneration F M₀ I T₀ z r.n (paired r.n l₁ l₂ J B) E)
    (hz : Function.Injective z) (nz : ∀ j, z j ≠ 0)
    (ends : Rounded r l₁ l₂ J B)
    (mono : Monotone w) (step : ∀ i, w (i+1) ≤ w i+3)
    (q : ∀ i, i < r.a → r.q i = w (r.n-i))
    (pos : 0 < r.a) (low : Function.Injective (r.jets z E))
    (test : Module.finrank K (Kernel r z (E+1)) + k ≤ r.a) :
    Upper F M₀ I w r.a T₀ k :=
  h.joint (Nat.sub_add_cancel pos) mono
    (clears_varied hz ends pos) (clears_varied hz ends pos)
    (lower_varied r hz nz mono step q pos low) (reads_varied r hz nz mono step q pos) test
end

end
end EPI.FastChain.AddPoint
