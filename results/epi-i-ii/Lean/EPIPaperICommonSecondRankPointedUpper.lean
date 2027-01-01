import EPIPaperICommonSecondRankKernelImage

/-! I, §8.1. The second upper bound for both numerical models uses only the same branch tests and the enlarged polynomial kernel. -/

namespace EPI.FastChain.SecondRank
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open FirstRank LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §8.1. The smooth geometric system has dimension at most that of the polynomial kernel from the four branch calculation. -/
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
variable {B : Type u} [AddCommGroup B] [Module K B] [Module.Finite K B]

set_option maxRecDepth 5900 in
theorem geometric_upper (D : RelativeFrame g i V U m) {x : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (h : Specialization.DenseDetection ((pullback i).obj V) (i ⁻¹ᵁ U))
    {f : Fin (m+1) → B →ₗ[K] Polynomial K}
    (read : Reads f w poles)
    (base : ∀ t : K, φ (Polynomial.C t) = algebraMap K Γ(C,i ⁻¹ᵁ U) t)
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
    anyBound F (lineOn π M') ((σ.ker.comap g).comap π) w m (lineOn π T) (Module.finrank K B) := by
  have : IsProper (Y ↘ Spec (.of L)) := MorphismProperty.of_isPullback b inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of L))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of L))
  have p : ((σ.ker.comap g).support : Set Y) ⊆ g ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage]
    exact Set.preimage_mono (covered_mark σ sσ inside)
  refine extend_chart G (D:=D') (N:=N) (M:=M') R δ T D.gen d₁ v l _ p hw ?_
  rw [binarySystem_dim D.gen d₁ l iso L]
  apply generic_upper a b sσ inside cart D ht h read base hx hu he hd hp
  intro y hy
  unfold RelativeFrame.Test
  rw [e]
  exact binarySystem_test D.gen d₁ l iso L hy
end

section
/-! I, §8.1. A coordinate on the punctured line defined over the residue field restricts to a linear evaluation at the mark. -/
open Pole
variable [X.Over (Spec (.of K))] {z : Fin 3 → K} {E : ℤ} {a : Pole.Branches}
    {I : X.IdealSheafData} {D : Frame M U (Fin (m+1))} {u : IsAffineOpen U}

def OverField (T : Marked D u I z a E) :=
  ∀ t : K, T.α (algebraMap (Polynomial K) (OpenLine z) (Polynomial.C t)) =
    algebraMap K Γ(X,T.O) t

theorem OverField.mark {T : Marked D u I z a E} (h : OverField T) (t : K) :
    T.φ (Polynomial.C t) = algebraMap K Γ(X,U) t := by
  change X.presheaf.map T.j.op (T.α (algebraMap (Polynomial K) (OpenLine z)
    (Polynomial.C t))) = X.presheaf.map U.leTop.op (baseRingToGlobalSections K X t)
  rw [h]
  change X.presheaf.map T.j.op (X.presheaf.map T.O.leTop.op
    (baseRingToGlobalSections K X t)) = _
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,
    Subsingleton.elim (T.O.leTop.op ≫ T.j.op) U.leTop.op]
end

section
/-! I, §8.1. The second geometric bound with the exact deficit of the homogeneous model. Only an inclusion in the evaluated kernel is used. -/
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
open EPI.Incidence.Coble.TwoWeights.Applications (equal_dimensions equal_deficit)
open EPI.Incidence.Coble.ActualTail (actual_tail_equal_fast_pair)

set_option maxRecDepth 6500 in
theorem equal_upper [CharZero K] {d r : ℕ} {t : EPI.Moment.Rotation.Model d r}
    {S : EqualRay.Subdivision t}
    (D : RelativeFrame g i V U t.r.n) {x : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (Z : Marked D.closed D.sp (σ.ker.comap i) z (longShort S) (EPI.Tail.e d r + 1)) (base : OverField Z)
    (hz : Function.Injective z) (nz : ∀ j, z j ≠ 0)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E t.r.n ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso) :
    poleBound F (lineOn π M') ((σ.ker.comap g).comap π)
      (EqualRay.weight t) t.a (lineOn π T) t.δ.toNat := by
  obtain ⟨y,u,s⟩ := closed_mark a sσ inside
  have h : Nonempty (i ⁻¹ᵁ U) := ⟨⟨y,u⟩⟩
  have := special_noetherian a
  have q : t.r.n+1 = t.a := Nat.sub_add_cancel (EqualRay.positive t)
  obtain ⟨hx,hu,he⟩ := Z.parameter u s
  obtain ⟨c,hp⟩ := (Z.expansion q).homogeneous q hz
  have dim := (equal_dimensions t nz).2
  rw [equal_deficit] at dim
  have deg : EPI.Incidence.Coble.pair
      (EPI.Incidence.Coble.AlgebraicGerm.EqualRay.system d r)
      EPI.Incidence.Coble.Cusp.fast = EPI.Tail.e d r := actual_tail_equal_fast_pair d r
  rw [deg] at dim
  refine ⟨_,dim.le,?_⟩
  exact geometric_upper a b sσ inside cart π G R D ht (Z.ends.detect h) (reads_equal t hz nz)
    base.mark hx hu he Z.direction hp (EPI.Incidence.Coble.TwoWeights.mono_order _ _ _ _)
    δ T d₁ v l iso e
end

section
/-! I, §8.1. Transfer the second kernel estimate of the varied model with its prescribed deficit. -/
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
theorem varied_upper {r : Series} {l₁ l₂ k : ℕ} {J B : ℕ → ℕ → ℤ} {E : ℤ}
    (D : RelativeFrame g i V U r.n) {x : Γ(X,U)}
    (ht : σ.ker.ideal ⟨U,D.aff⟩ = Ideal.span {x})
    (Z : Marked D.closed D.sp (σ.ker.comap i) z (paired r.n l₁ l₂ J B) (E+1)) (base : OverField Z)
    (hz : Function.Injective z) (nz : ∀ j, z j ≠ 0)
    (ends : Rounded r l₁ l₂ J B)
    (mono : Monotone w) (step : ∀ i, w (i+1) ≤ w i+3)
    (q : ∀ i, i < r.a → r.q i = w (r.n-i))
    (pos : 0 < r.a) (test : Module.finrank K (Kernel r z (E+1)) + k ≤ r.a)
    (δ : D'.obj ⊗ N.obj ≅ M'.obj) (T : InvertibleSheaf Y)
    (d₁ : Pair R.E (g ⁻¹ᵁ U)) (v : Adapted R.i R.p l₀ d₁)
    (l : LineFrame T.obj (g ⁻¹ᵁ U))
    (iso : (pullback g).obj V ≅ symPow R.E r.n ⊗ T.obj)
    (e : D.generic = binaryFrame D.gen d₁ l iso) :
    poleBound F (lineOn π M') ((σ.ker.comap g).comap π) w r.a (lineOn π T) k := by
  obtain ⟨y,u,s⟩ := closed_mark a sσ inside
  have h : Nonempty (i ⁻¹ᵁ U) := ⟨⟨y,u⟩⟩
  have := special_noetherian a
  have q₀ : r.n+1 = r.a := Nat.sub_add_cancel pos
  obtain ⟨hx,hu,he⟩ := Z.parameter u s
  obtain ⟨c,hp⟩ := (Z.expansion q₀).varied ends q₀ hz
  refine ⟨_,test,?_⟩
  exact geometric_upper a b sσ inside cart π G R D ht (Z.ends.detect h)
    (reads_varied r hz nz mono step q pos) base.mark hx hu he Z.direction hp
    mono δ T d₁ v l iso e
end

end
end EPI.FastChain.SecondRank
