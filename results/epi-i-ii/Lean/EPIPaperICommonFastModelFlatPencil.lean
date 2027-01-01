import EPIPaperICommonFastModelGeometricFibre
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

/-! I, §7.1. Integral flat target, smooth marked chart and the actual contraction associated to a pencil. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}

section
/-! I, §7.1. A contraction over a valuation ring with a horizontal section is integral and flat. -/
theorem integral_target (c : X ⟶ Y) [IsContraction c] [IsIntegral X] : IsIntegral Y := by
  have := c.irreducibleSpace_of_isDominant
  have := IsSchemeTheoreticallyDominant.isReduced c
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

theorem flat_with_section {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [IsIntegral Y] (p : Y ⟶ Spec (.of R)) {σ : Spec (.of R) ⟶ Y} (e : σ ≫ p = 𝟙 _) :
    Flat p := by
  have : IsDominant (σ ≫ p) := by rw [e]; infer_instance
  have := IsDominant.of_comp σ p
  have : ∀ x : Spec (.of R), ValuationRing ((Spec (.of R)).presheaf.stalk x) := by
    intro x
    let w := (Spec.stalkIso (.of R) x).symm.commRingCatIsoToRingEquiv
    exact Function.Surjective.valuationRing w.toRingHom w.surjective
  exact p.flat_of_isDominant_of_valuationRing

theorem contracted_flat {R : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [IsIntegral X] (c : X ⟶ Y) [IsContraction c] {π : X ⟶ Spec (.of R)}
    {p : Y ⟶ Spec (.of R)} (w : c ≫ p = π) {σ : Spec (.of R) ⟶ X} (e : σ ≫ π = 𝟙 _) :
    IsIntegral Y ∧ Flat p := by
  have := integral_target c
  exact ⟨this,flat_with_section p (σ := σ ≫ c) (by rw [Category.assoc,w,e])⟩
end

section
/-! I, §7.1. Contractions are isomorphisms near every fibre contained in one affine open. -/
open TopologicalSpace

theorem unchanged_near (c : X ⟶ Y) [IsContraction c] (p : Y ⟶ S) [IsSeparated p]
    [IsAffine S] (y : Y) {U : X.Opens} (a : IsAffineOpen U)
    (i : ∀ x, c x = y → x ∈ U) :
    ∃ W : Y.affineOpens, y ∈ W.val ∧ c ⁻¹ᵁ W.val ≤ U ∧ IsIso (c ∣_ W.val) := by
  let N : Y.Opens := ⟨(c '' (U : Set X)ᶜ)ᶜ,(c.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have h : y ∈ N := by
    rintro ⟨x,hx,k⟩
    exact hx (i x k)
  obtain ⟨W,b,v,t⟩ := exists_isAffineOpen_mem_and_subset h
  have l : c ⁻¹ᵁ W ≤ U := by
    intro x hx
    by_contra e
    exact (show c x ∈ N from t hx) ⟨x,e,rfl⟩
  have : IsAffine U.toScheme := a
  have : IsAffine W.toScheme := b
  have : IsAffineHom (U.ι ≫ c) := IsAffineHom.of_comp _ p
  have e : U.ι ''ᵁ ((U.ι ≫ c) ⁻¹ᵁ W) = c ⁻¹ᵁ W := by
    rw [Scheme.Hom.comp_preimage,Scheme.Hom.image_preimage_eq_opensRange_inf,
      U.opensRange_ι,inf_eq_right.mpr l]
  have : IsAffine (c ⁻¹ᵁ W).toScheme := by
    change IsAffineOpen (c ⁻¹ᵁ W)
    rw [← e]
    exact (b.preimage _).image_of_isOpenImmersion _
  exact ⟨⟨W,b⟩,v,l,(isContraction_iff_isIso (c ∣_ W)).mp inferInstance⟩
end

section
/-! I, §7.1. The marked chart descends through the contraction with its smoothness. -/
open IsLocalRing
variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem smooth_marked_target (c : X ⟶ Y) [IsContraction c]
    (p : Y ⟶ Spec (.of R)) [IsSeparated p] {π : X ⟶ Spec (.of R)} [IsSeparated π]
    (e : c ≫ p = π) {σ : Spec (.of R) ⟶ X} (s : σ ≫ π = 𝟙 _)
    {V : Y.Opens} (u : c ⁻¹ᵁ V = σ.ker.support.compl) {U : X.affineOpens}
    (m : ⊤ ≤ σ ⁻¹ᵁ U.val) (a : SmoothOfRelativeDimension 1 (U.val.ι ≫ π)) :
    ∃ W : Y.affineOpens, ⊤ ≤ (σ ≫ c) ⁻¹ᵁ W.val ∧ c ⁻¹ᵁ W.val ≤ U.val ∧
      IsIso (c ∣_ W.val) ∧ SmoothOfRelativeDimension 1 (W.val.ι ≫ p) := by
  have := σ.isClosedImmersion_of_comp_eq_id s
  let o := closedPoint R
  have h : ∀ x, c x = c (σ o) → x ∈ U.val := by
    intro x k
    have v : x ∈ (σ.ker.support : Set X) := by
      by_contra t
      have l : x ∈ c ⁻¹ᵁ V := u.ge t
      have j : σ o ∈ c ⁻¹ᵁ V := by
        change c (σ o) ∈ V
        rw [← k]
        exact l
      exact u.le j (show σ o ∈ (σ.ker.support : Set X) by
        rw [σ.support_ker]; exact subset_closure ⟨_,rfl⟩)
    rw [σ.support_ker,σ.isClosedEmbedding.isClosed_range.closure_eq] at v
    obtain ⟨z,rfl⟩ := v
    exact m (show z ∈ (⊤ : (Spec (.of R)).Opens) from trivial)
  obtain ⟨W,n,l,w⟩ := unchanged_near c p _ U.property h
  refine ⟨W,(Scheme.preimage_eq_top_of_closedPoint_mem (σ ≫ c) n).ge,l,w,?_⟩
  let t := c ∣_ W.val
  have h₁ : t ≫ W.val.ι ≫ p = X.homOfLE l ≫ U.val.ι ≫ π := by
    rw [← Category.assoc,← Category.assoc,X.homOfLE_ι,morphismRestrict_ι,Category.assoc,e]
  have h₂ : SmoothOfRelativeDimension 1 (t ≫ W.val.ι ≫ p) := by
    rw [h₁]
    exact smoothOfRelativeDimension_comp (n:=0) (m:=1) _ _
  have : IsIso t := w
  rw [← IsIso.inv_hom_id_assoc t (W.val.ι ≫ p)]
  exact smoothOfRelativeDimension_comp (n:=0) (m:=1) _ _
end

section
/-! I, §7.1. A proper contracted model with a finite cover of the relative line and its standard charts. -/
open EPI.FastChain.Stein
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R]
    {L : InvertibleSheaf X} {U : X.Opens}

/-- The contracted family, retaining the maps and the two opens of the finite cover. -/
structure Contracted (p : Pencil L U) (π : X ⟶ Spec (.of R)) where
  target : Scheme.{u}
  c : X ⟶ target
  F : target ⟶ Proj (graded R)
  contraction : IsContraction c
  finite : IsFinite F
  factor : c ≫ F = p.map π

def Pencil.contract [IsNoetherianRing R] (p : Pencil L U) (π : X ⟶ Spec (.of R)) [IsProper π] : Contracted p π := by
  have := p.proper π
  have : IsLocallyNoetherian (Proj (graded R)) :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecCoeff (graded R))
  exact ⟨model (p.map π),EPI.FastChain.Stein.contract _,finiteMap _,contraction _,
    EPI.FastChain.Stein.finite _,triangle _⟩

variable {p : Pencil L U} {π : X ⟶ Spec (.of R)} (y : Contracted p π)

abbrev Contracted.base := y.F ≫ Proj.toSpecCoeff (graded R)

theorem Contracted.over : y.c ≫ y.base = π := by
  rw [base,← Category.assoc,y.factor,p.above]

theorem Contracted.proper : IsProper y.base := by
  have := y.finite
  unfold base
  infer_instance

abbrev Contracted.chart (i : Fin 2) := y.F ⁻¹ᵁ side R i

theorem Contracted.affine (i : Fin 2) : IsAffineOpen (y.chart i) := by
  have := y.finite
  exact (side_affine R i).preimage y.F

theorem Contracted.chart_eq (i : Fin 2) : y.c ⁻¹ᵁ y.chart i =
    L.obj.nonvanishingLocus (p.s (ULift.up i)) := by
  rw [chart,← Scheme.Hom.comp_preimage,y.factor,p.open_eq]

theorem Contracted.outside : y.c ⁻¹ᵁ y.chart 0 = U := (y.chart_eq 0).trans p.first
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
