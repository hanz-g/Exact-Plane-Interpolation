import EPIPaperICommonSpecializationSubspace
import EPIPaperICommonEqualChainOneGerm

/-! I, A and B. The reduction image bounds the generic dimension for the actual vector bundle. Both fast ranks reduce to linear central-column readings. -/

namespace EPI.FastChain.Specialization
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry TensorProduct
universe u
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]


section
/-! Every linear system on the generic fibre specializes to a linear subspace on the central fibre of at least its dimension. The image consists exactly of reductions of integral sections satisfying the original generic conditions. -/
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation] (hV : isFiniteLocallyFree Y V)
include hV
open Scheme.IdealSheafData
variable [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    {U : Scheme.{u}} [U.Over (Spec (.of L))] {g : U ⟶ Y}
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (U ↘ Spec (.of L)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
include a b

open Module
set_option maxRecDepth 3000 in
theorem image (P : Submodule L Γ((pullback g).obj V,⊤)) :
    ∃ B : Submodule K Γ((pullback i).obj V,⊤),
      (∀ w, w ∈ B ↔ ∃ z : Γ(V,⊤), g.pullbackSections V ⊤ z ∈ P ∧
        i.pullbackSections V ⊤ z = w) ∧
      Module.Finite L P ∧ finrank L P ≤ finrank K B := by
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of (PowerSeries K)))
  have := finite_cohomology_of_isProper (PowerSeries K) V 0
  have : Module.Finite (PowerSeries K) Γ(V,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv (PowerSeries K) Y V)
  have : RingHomSurjective (PowerSeries.constantCoeff (R:=K)) :=
    ⟨PowerSeries.constantCoeff_surj⟩
  let r := restrict V a.toCommSq
  let s := restrict V b.toCommSq
  have hπ : ¬IsUnit (PowerSeries.X : PowerSeries K) := by
    intro h
    simpa using h.map PowerSeries.constantCoeff
  have ht := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) L)).mpr
    (PowerSeries.X_ne_zero (R:=K))
  have hk (x : Γ(V,⊤)) (hx : r x = 0) : ∃ y, (PowerSeries.X : PowerSeries K) • y = x := by
    by_cases h : x = 0
    · exact ⟨0,(smul_zero _).trans h.symm⟩
    obtain ⟨n,z,hz,hr⟩ := special V hV a h
    cases n with
    | zero =>
      rw [pow_zero,one_smul] at hz
      exact (hr (hz.symm ▸ hx : r z = 0)).elim
    | succ n =>
      rw [pow_succ',mul_smul] at hz
      exact ⟨_,hz⟩
  refine subspace hπ r hk s ht ?_ P
  intro y hy
  obtain ⟨z,c,hc,hz,_⟩ := ray V hV a b hy
  exact ⟨z,c,hc,hz⟩
end

section
/-! Equal orders. It suffices to read the columns linearly on the central fibre. No horizontal germs, generic coefficient comparisons or central surjectivity are needed. -/
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation] (hV : isFiniteLocallyFree Y V)
include hV
open Scheme.IdealSheafData
variable [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    {U : Scheme.{u}} [U.Over (Spec (.of L))] {g : U ⟶ Y}
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (U ↘ Spec (.of L)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
include a b
open EPI.FastChain.EqualRay
open Module Polynomial
variable {d n : ℕ} {t : EPI.Moment.Rotation.Model d n} {D : Subdivision t}
    {u₀ : Fin 3 → K} {E : ℤ}

set_option maxRecDepth 3000 in
theorem equal_rank (P : Submodule L Γ((pullback g).obj V,⊤))
    (m : ℕ → Γ((pullback i).obj V,⊤) →ₗ[K] Polynomial K)
    (q : ∀ x : Γ(V,⊤), g.pullbackSections V ⊤ x ∈ P →
      i.pullbackSections V ⊤ x ≠ 0 →
      let p := fun j => m j (i.pullbackSections V ⊤ x)
      (∃ l : Fin t.a, p l.val ≠ 0) ∧ Branches.{u} D u₀ E p ∧ AtMark.{u} t.r.n p (weight t))
    (hb : Function.Injective u₀) (ha : ∀ j, u₀ j ≠ 0) :
    Module.Finite L P ∧ finrank L P ≤ finrank K (Space t u₀ E) := by
  obtain ⟨B,hB,hP,hr⟩ := image V hV a b P
  have H : AtOneGerm.{u} K B D u₀ E := by
    refine ⟨fun l => (lcoeff K l.2).comp ((m l.1.val).domRestrict B),?_⟩
    intro y hy
    obtain ⟨z,hz,e⟩ := (hB y.val).mp y.property
    obtain ⟨no,br,atP⟩ := q z hz (fun h => hy (Subtype.ext (e.symm.trans h)))
    refine ⟨_,no,br,atP,?_⟩
    intro l j h
    rw [e]
    exact h
  exact ⟨hP,hr.trans (H.bound hb ha).2⟩
end

section
/-! Both ranks for general powers reduce to the regular main component on the central fibre, without choices on the generic section space. -/
open TauCeti.AlgebraicGeometry BiranII.NativeFormalClosedFibreAffine
variable {K : Type u} [Field K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of (PowerSeries K)))] [Flat (Y ↘ Spec (.of (PowerSeries K)))]
    (V : Y.Modules) [V.IsFinitePresentation] (hV : isFiniteLocallyFree Y V)
include hV
open Scheme.IdealSheafData
variable [IsProper (Y ↘ Spec (.of (PowerSeries K)))]
    {C : Scheme.{u}} {i : C ⟶ Y} [C.Over (Spec (.of K))]
    {L : Type u} [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
    {U : Scheme.{u}} [U.Over (Spec (.of L))] {g : U ⟶ Y}
    (a : IsPullback i (C ↘ Spec (.of K)) (Y ↘ Spec (.of (PowerSeries K))) (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K)))))
    (b : IsPullback g (U ↘ Spec (.of L)) (Y ↘ Spec (.of (PowerSeries K)))
      (Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))))
include a b
open Module Polynomial EPI.Moment.Rotation.Wide
variable {r : Series} {u₀ : Fin 3 → K} {E : ℤ}

set_option maxRecDepth 3000 in
theorem mixed_rank (P : Submodule L Γ((pullback g).obj V,⊤))
    (m : ℕ → Γ((pullback i).obj V,⊤) →ₗ[K] Polynomial K)
    (q : ∀ x : Γ(V,⊤), g.pullbackSections V ⊤ x ∈ P →
      i.pullbackSections V ⊤ x ≠ 0 →
      Survives r u₀ E (fun j => m j (i.pullbackSections V ⊤ x)))
    (hb : Function.Injective u₀) (ha : ∀ j, u₀ j ≠ 0) :
    Module.Finite L P ∧ finrank L P ≤ finrank K (Kernel r u₀ E) := by
  obtain ⟨B,hB,hP,hr⟩ := image V hV a b P
  have H : Module.Finite K B ∧ finrank K B ≤ finrank K (Kernel r u₀ E) := by
    refine (termCheck_separates ha).support
      (fun l => (lcoeff K l.2).comp ((m l.1.val).domRestrict B)) ?_
    intro y hy
    obtain ⟨z,hz,e⟩ := (hB y.val).mp y.property
    have ok := q z hz (fun h => hy (Subtype.ext (e.symm.trans h)))
    obtain ⟨p,hp,hc⟩ := ok.restrict hb ha
    refine ⟨p,hp,?_⟩
    rintro ⟨l,j⟩ h
    rw [termCheck,LinearMap.comp_apply,hc,e]
    exact h
  exact ⟨hP,hr.trans H.2⟩
end

end
end EPI.FastChain.Specialization
