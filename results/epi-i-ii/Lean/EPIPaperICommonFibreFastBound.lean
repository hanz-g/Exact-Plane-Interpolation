import EPIPaperICommonFibreLocalMark
import EPIPaperICommonFibreWeightedDimension

/-! I, §§6–7. Bound the generic rank using only actual nonzero reductions, their detection on the main component and the four branch readings. -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
open scoped TensorProduct AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {U : X.Opens} {V T : X.Modules}
    {m : ℕ} (g : Y ⟶ X)


section
/-! Compare actual linear coordinates to the evaluated column map. The polynomial witnesses need not be chosen linearly. -/
open EPI.FastChain.EqualRay
open Module
variable {K : Type u} [Field K] {r n : ℕ} {t : EPI.Moment.Rotation.Model r n}
  {S : Subdivision t} {z : Fin 3 → K} {E : ℤ}

def columnValues {R : Type*} [CommRing R] [Algebra K R]
    (t : EPI.Moment.Rotation.Model r n) (z : Fin 3 → K) (E : ℤ)
    (φ : Polynomial K →ₐ[K] R) (u : Rˣ) :
    Space t z E →ₗ[K] (Fin (t.r.n+1) → R) :=
  LinearMap.pi fun j => (u : R) •
    (φ.toLinearMap.comp (EPI.FastChain.EqualRay.read t z E ⟨j.val,
      (index_iff t _).mp (Nat.le_of_lt_succ j.isLt)⟩))

theorem bound_from_columns {R : Type*} [CommRing R] [Algebra K R]
    {G : Type*} [AddCommGroup G] [Module K G]
    (hz : Function.Injective z) (hn : ∀ j, z j ≠ 0)
    (φ : Polynomial K →ₐ[K] R) (u : Rˣ) (f : G →ₗ[K] (Fin (t.r.n+1) → R))
    (check : ∀ s : G, s ≠ 0 → f s ≠ 0 ∧ ∃ p : ℕ → Polynomial K,
      Branches.{u} S z E p ∧ EPI.FastChain.AtMark.{u} t.r.n p (EPI.FastChain.EqualRay.weight t) ∧
        ∀ j : Fin (t.r.n+1), f s j = (u : R) * φ (p j.val)) :
    Module.Finite K G ∧ finrank K G ≤ finrank K (Space t z E) := by
  let F := columnValues t z E φ u
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun s hs =>
    by_contra fun h => (check s h).1 hs
  have inc : LinearMap.range f ≤ LinearMap.range F := by
    rintro _ ⟨s,rfl⟩
    by_cases h : s = 0
    · rw [h,map_zero]; exact Submodule.zero_mem _
    obtain ⟨_,p,hb,hm,e⟩ := check s h
    obtain ⟨y,hy⟩ := hb.kernel hz hn hm
    refine ⟨y,?_⟩
    ext j
    let jj : Fin t.a := ⟨j.val,(index_iff t _).mp (Nat.le_of_lt_succ j.isLt)⟩
    change (u:R) * φ (EPI.FastChain.EqualRay.read t z E jj y) = f s j
    rw [hy,e]
  have hF : Module.Finite K (LinearMap.range f) := Module.Finite.of_injective
    (Submodule.inclusion inc) (Submodule.inclusion_injective inc)
  refine ⟨Module.Finite.equiv (LinearEquiv.ofInjective f hi).symm,?_⟩
  rw [← LinearMap.finrank_range_of_inj hi]
  exact (Submodule.finrank_mono inc).trans F.finrank_range_le
end

section
/-! On an affine chart of the central component, a third-order direction and ordinary polynomial readings suffice. Only the restrictions in the chosen subspace are tested. -/
open EPI.FastChain.EqualRay
open Module
variable {K : Type u} [Field K] {r n : ℕ} {t : EPI.Moment.Rotation.Model r n}
  {S : Subdivision t} {z : Fin 3 → K} {E : ℤ}
variable [X.Over (Spec (.of K))] [V.IsQuasicoherent]
attribute [local instance] openAlgebra

set_option maxRecDepth 4000 in
theorem chart_dimension [IsDomain Γ(X,U)] (h : IsAffineOpen U)
    (B D : Pair V U) (l : LineFrame T U)
    (φ : Polynomial K →ₐ[K] Γ(X,U)) (u : Γ(X,U)ˣ)
    (ht : φ Polynomial.X ≠ 0) (hn : ¬ IsUnit (φ Polynomial.X))
    (I : X.IdealSheafData) (he : I.ideal ⟨U,h⟩ = Ideal.span {φ Polynomial.X})
    (dir : D.repr (B true - B false) true ∈ I.ideal ⟨U,h⟩ ^ 3)
    (hz : Function.Injective z) (hz₀ : ∀ j, z j ≠ 0)
    (P : Submodule K Γ(symPow V t.r.n ⊗ T,⊤))
    (test : ∀ s ∈ P, coords h D l s ∈
      flag (I.ideal ⟨U,h⟩) (EPI.FastChain.EqualRay.weight t) t.r.n)
    (check : ∀ s ∈ P, s ≠ 0 →
      (symPow V t.r.n ⊗ T).presheaf.map U.leTop.op s ≠ 0 ∧
      ∃ p : ℕ → Polynomial K, Branches.{u} S z E p ∧
        ∀ j : Fin (t.r.n+1), coords h B l s j = (u : Γ(X,U)) * φ (p j.val)) :
    Module.Finite K P ∧ finrank K P ≤ finrank K (Space t z E) := by
  let f := (Presented.coordinates K h B l t.r.n).domRestrict P
  apply bound_from_columns (S:=S) hz hz₀ φ u f
  intro x hx
  obtain ⟨v,p,r,e⟩ := check x.val x.property (fun h₀ => hx (Subtype.ext h₀))
  refine ⟨?_,p,r,mark_of_coords h B D l φ.toRingHom u ht hn he dir x.val
    (test x.val x.property) e,e⟩
  intro q
  apply v
  apply (localForm h B l t.r.n).symm.injective
  rw [map_zero]
  exact q
end

section
/-! Use only the moving direction near the mark. A subspace is tested on its generic chart and on the sections of its actual special image. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [Flat (X ↘ Spec (.of (PowerSeries K)))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of (PowerSeries K)) ⟶ X}

structure TestChart (i : C ⟶ X) (σ : Spec (.of (PowerSeries K)) ⟶ X)
    (V T : X.Modules) (U : X.Opens) where
  splits : σ ≫ (X ↘ Spec (.of (PowerSeries K))) = 𝟙 _
  cart : σ.ker.IsEffectiveCartier
  inside : ⊤ ≤ σ ⁻¹ᵁ U
  aff : IsAffineOpen U
  k : IsAffineOpen (g ⁻¹ᵁ U)
  k₀ : IsAffineOpen (i ⁻¹ᵁ U)
  principal : ∃ t, σ.ker.ideal ⟨U,aff⟩ = Ideal.span {t}
  twist : LineFrame T U
  pair : Pair V U
  c : Pair ((pullback g).obj V) (g ⁻¹ᵁ U)
  c₀ : Pair ((pullback i).obj V) (i ⁻¹ᵁ U)
  bc : ∀ j, sectionMap g V U (pair j) = c j
  bc₀ : ∀ j, sectionMap i V U (pair j) = c₀ j

variable (R : TestChart g i σ V T U)
include H H₀ R in
set_option maxRecDepth 4400 in
theorem TestChart.limit (ft : isFiniteLocallyFree X (symPow V m ⊗ T))
    (P : Submodule L Γ(symPow ((pullback g).obj V) m ⊗ (pullback g).obj T,⊤))
    (test : ∀ x ∈ P, coords R.k R.c (R.twist.onPreimage g) x ∈
      flag ((σ.ker.comap g).ideal ⟨g ⁻¹ᵁ U,R.k⟩) w m) :
    ∃ B : Submodule K Γ(symPow ((pullback i).obj V) m ⊗ (pullback i).obj T,⊤),
      (∀ y, y ∈ B ↔ ∃ s : Γ(symPow V m ⊗ T,⊤), fibreSection g s ∈ P ∧ fibreSection i s = y) ∧
      (∀ y ∈ B, coords R.k₀ R.c₀ (R.twist.onPreimage i) y ∈
        flag ((σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,R.k₀⟩) w m) ∧
      Module.Finite L P ∧ Module.finrank L P ≤ Module.finrank K B := by
  obtain ⟨B,hB,fB,rB⟩ := twisted_image g H H₀ ft P
  refine ⟨B,hB,?_,fB,rB⟩
  intro y hy
  obtain ⟨s,hs,rfl⟩ := (hB y).mp hy
  obtain ⟨t,ht⟩ := R.principal
  exact specialize_chart g H σ R.splits R.inside i R.aff R.k R.k₀ R.cart ht
    R.pair R.twist R.c R.c₀ R.bc R.bc₀ s (test _ hs)
end

section
/-! Reduce the generic fast rank to two facts about nonzero reductions of integral sections: detection on the main component and the four branch bounds. The direction is prescribed solely to order three. -/
open TauCeti.AlgebraicGeometry
variable {K : Type u} [Field K] [X.Over (Spec (.of (PowerSeries K)))]
    [Flat (X ↘ Spec (.of (PowerSeries K)))] [IsProper (X ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ X} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    [Y.Over (Spec (.of L))]
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
    (H₀ : IsPullback i (C ↘ Spec (.of K)) (X ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
variable [V.IsQuasicoherent] {w : ℕ → ℕ} {σ : Spec (.of (PowerSeries K)) ⟶ X}
open EPI.FastChain.EqualRay
open Module
variable {r n : ℕ} {t : EPI.Moment.Rotation.Model r n}
  {S : Subdivision t} {z : Fin 3 → K} {E : ℤ}
attribute [local instance] openAlgebra
variable (R : TestChart g i σ V T U)
include H H₀ R

set_option maxRecDepth 4600 in
theorem TestChart.dimension [IsDomain Γ(C,i ⁻¹ᵁ U)]
    (ft : isFiniteLocallyFree X (symPow V t.r.n ⊗ T))
    (P : Submodule L Γ(symPow ((pullback g).obj V) t.r.n ⊗ (pullback g).obj T,⊤))
    (test : ∀ x ∈ P, coords R.k R.c (R.twist.onPreimage g) x ∈
      flag ((σ.ker.comap g).ideal ⟨g ⁻¹ᵁ U,R.k⟩) (EPI.FastChain.EqualRay.weight t) t.r.n)
    (B : Pair ((pullback i).obj V) (i ⁻¹ᵁ U))
    (φ : Polynomial K →ₐ[K] Γ(C,i ⁻¹ᵁ U)) (u : Γ(C,i ⁻¹ᵁ U)ˣ)
    (ht : φ Polynomial.X ≠ 0) (hn : ¬ IsUnit (φ Polynomial.X))
    (he : (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,R.k₀⟩ = Ideal.span {φ Polynomial.X})
    (dir : R.c₀.repr (B true - B false) true ∈
      (σ.ker.comap i).ideal ⟨i ⁻¹ᵁ U,R.k₀⟩ ^ 3)
    (hz : Function.Injective z) (hz₀ : ∀ j, z j ≠ 0)
    (check : ∀ s : Γ(symPow V t.r.n ⊗ T,⊤), fibreSection g s ∈ P →
      fibreSection i s ≠ 0 → let y := fibreSection i s
      (symPow ((pullback i).obj V) t.r.n ⊗ (pullback i).obj T).presheaf.map
        (i ⁻¹ᵁ U).leTop.op y ≠ 0 ∧
      ∃ p : ℕ → Polynomial K, Branches.{u} S z E p ∧
        ∀ j : Fin (t.r.n+1), coords R.k₀ B (R.twist.onPreimage i) y j =
          (u : Γ(C,i ⁻¹ᵁ U)) * φ (p j.val)) :
    Module.Finite L P ∧ finrank L P ≤ finrank K (Space t z E) := by
  obtain ⟨D,hD,b,f,rD⟩ := TestChart.limit g H H₀ R ft P test
  refine ⟨f,rD.trans ?_⟩
  suffices Module.Finite K D ∧ finrank K D ≤ finrank K (Space t z E) from this.2
  apply chart_dimension (S:=S) R.k₀ B R.c₀ (R.twist.onPreimage i) φ u ht hn _ he dir hz hz₀ D b
  intro y hy
  obtain ⟨s,hs,rfl⟩ := (hD y).mp hy
  exact check s hs
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
