import EPIPaperIActualPlaneChartZeroSectionReadback
import EPIOneMarkedReesActualIdealPushforward
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The characteristic-zero Chebyshev mark for k = 1 on the polynomial projective chart, before blowing up. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace EPIPaperI.ActualPlaneChartZero.OriginalChebyshevPaperMarkOne

open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback
open EPIOneMarkedRees EPIOneMarkedRees.IdealSections EPIOneMarkedRees.IdealSections.Principal

noncomputable section
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type u} [Field K]

/-- For Paper I's label k=1: (T₅(t₁), T₆(t₁)), with primitive sixtieth root ω. -/
def paperMarkOneCoords (ω : K) (_hω : IsPrimitiveRoot ω 60) : K × K :=
  ((ω ^ 5 + (ω ^ 5)⁻¹) / 2, (ω ^ 6 + (ω ^ 6)⁻¹) / 2)

def paperMarkOneEval (ω : K) (hω : IsPrimitiveRoot ω 60) : R K →ₐ[K] K :=
  MvPolynomial.aeval (markCoordinate (paperMarkOneCoords ω hω))

/-- Its actual affine Spec point in the polynomial coordinates of the original chart. -/
def paperMarkOneAffine (ω : K) (hω : IsPrimitiveRoot ω 60) :
    Spec (CommRingCat.of K) ⟶ affinePlane K :=
  Spec.map (CommRingCat.ofHom (paperMarkOneEval ω hω).toRingHom)

/-- The same mark on the true open D₊(X₀), not on a replacement affine plane. -/
def paperMarkOneChart (ω : K) (hω : IsPrimitiveRoot ω 60) :
    Spec (CommRingCat.of K) ⟶ (originalOpen K).toScheme :=
  paperMarkOneAffine ω hω ≫ (originalX₀ChartIso K).inv

def paperMarkOnePlane (ω : K) (hω : IsPrimitiveRoot ω 60) :
    Spec (CommRingCat.of K) ⟶ originalPlane K :=
  paperMarkOneAffine ω hω ≫ parameterization K

theorem paperMarkOnePlane_factors (ω : K) (hω : IsPrimitiveRoot ω 60) :
    paperMarkOnePlane ω hω = paperMarkOneChart ω hω ≫ (originalOpen K).ι := by
  change paperMarkOneAffine ω hω ≫ parameterization K =
    (paperMarkOneAffine ω hω ≫ (originalX₀ChartIso K).inv) ≫ (originalOpen K).ι
  exact (congrArg (fun f : affinePlane K ⟶ originalPlane K => paperMarkOneAffine ω hω ≫ f)
    (parameterization_eq_inv_comp_ι K)).trans
      (Category.assoc (paperMarkOneAffine ω hω) (originalX₀ChartIso K).inv (originalOpen K).ι).symm

private theorem paperMarkOneEval_ker (ω : K) (hω : IsPrimitiveRoot ω 60) :
    RingHom.ker (paperMarkOneEval ω hω).toRingHom =
      markedIdeal (paperMarkOneCoords ω hω) := by
  let p := paperMarkOneCoords ω hω
  let I := markedIdeal p
  let e := paperMarkOneEval ω hω
  let q : R K →ₐ[K] (R K ⧸ I) := Ideal.Quotient.mkₐ K I
  let c : K →ₐ[K] (R K ⧸ I) := Algebra.ofId K (R K ⧸ I)
  have hq : q = c.comp e := by
    apply MvPolynomial.algHom_ext
    intro i
    have hz : q (markedGenerator p i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (markedGenerator_mem p i)
    have hz' : q (MvPolynomial.X i) - q (MvPolynomial.C (markCoordinate p i)) = 0 :=
      ((map_sub q (MvPolynomial.X i) (MvPolynomial.C (markCoordinate p i))).symm).trans hz
    have hc : q (MvPolynomial.C (markCoordinate p i)) = c (markCoordinate p i) :=
      q.commutes (markCoordinate p i)
    have he : e (MvPolynomial.X i) = markCoordinate p i := MvPolynomial.aeval_X _ i
    exact (sub_eq_zero.mp hz').trans (hc.trans (congrArg c he.symm))
  change RingHom.ker e.toRingHom = I
  apply le_antisymm
  · intro f hf
    have hf0 : e f = 0 := hf
    have hqf : q f = c (e f) :=
      congrArg (fun ψ : R K →ₐ[K] (R K ⧸ I) => ψ f) hq
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (hqf.trans ((congrArg c hf0).trans (map_zero c)))
  · change Ideal.span (Set.range (markedGenerator p)) ≤ RingHom.ker e.toRingHom
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change e (MvPolynomial.X i - MvPolynomial.C (markCoordinate p i)) = 0
    rw [map_sub]
    have hX : e (MvPolynomial.X i) = markCoordinate p i := MvPolynomial.aeval_X _ i
    have hC : e (MvPolynomial.C (markCoordinate p i)) = markCoordinate p i :=
      MvPolynomial.aeval_C _ (markCoordinate p i)
    rw [hX, hC, sub_self]

theorem paperMarkOneAffine_ker (ω : K) (hω : IsPrimitiveRoot ω 60) :
    (paperMarkOneAffine ω hω).ker = baseWeightedIdeal (paperMarkOneCoords ω hω) 1 := by
  let p := paperMarkOneCoords ω hω
  let A := CommRingCat.of (R K)
  let L := CommRingCat.of K
  let e := CommRingCat.ofHom (paperMarkOneEval ω hω).toRingHom
  let f := paperMarkOneAffine ω hω
  let α := (Scheme.ΓSpecIso A).inv
  let β := (Scheme.ΓSpecIso L).inv
  have hnat : α ≫ f.appTop = e ≫ β := (Scheme.ΓSpecIso_inv_naturality e).symm
  have hα : Function.Bijective α.hom := ConcreteCategory.bijective_of_isIso α
  have hβ : Function.Injective β.hom := (ConcreteCategory.bijective_of_isIso β).1
  have hker : RingHom.ker f.appTop.hom = (markedIdeal p).map α.hom := by
    ext y
    obtain ⟨x, rfl⟩ := hα.surjective y
    have heval : f.appTop.hom (α.hom x) = β.hom (e.hom x) :=
      congrArg (fun a : A ⟶ Γ(Spec L, ⊤) => a.hom x) hnat
    have hmem : α.hom x ∈ (markedIdeal p).map α.hom ↔ x ∈ markedIdeal p := by
      change x ∈ ((markedIdeal p).map α.hom).comap α.hom ↔ x ∈ markedIdeal p
      rw [Ideal.comap_map_of_bijective _ hα]
    change f.appTop.hom (α.hom x) = 0 ↔ α.hom x ∈ (markedIdeal p).map α.hom
    have hpker : markedIdeal p = RingHom.ker e.hom := (paperMarkOneEval_ker ω hω).symm
    rw [heval, hmem, hpker]
    change β.hom (e.hom x) = 0 ↔ e.hom x = 0
    exact ⟨fun z => hβ (z.trans (map_zero β.hom).symm),
      fun z => (congrArg β.hom z).trans (map_zero β.hom)⟩
  change f.ker = baseWeightedIdeal p 1
  rw [Scheme.ker_of_isAffine, hker, baseWeightedIdeal, pow_one]

theorem paperMarkOneChart_ker (ω : K) (hω : IsPrimitiveRoot ω 60) :
    (paperMarkOneChart ω hω).ker =
      (baseWeightedIdeal (paperMarkOneCoords ω hω) 1).map (originalX₀ChartIso K).inv := by
  let m := paperMarkOneAffine ω hω
  let e := (originalX₀ChartIso K).inv
  let C := baseWeightedIdeal (paperMarkOneCoords ω hω) 1
  change (m ≫ e).ker = C.map e
  exact (Scheme.Hom.ker_comp m e).trans
    (congrArg (fun I : (affinePlane K).IdealSheafData => I.map e) (paperMarkOneAffine_ker ω hω))

theorem paperMarkOneAffine_isClosedImmersion (ω : K) (hω : IsPrimitiveRoot ω 60) :
    IsClosedImmersion (paperMarkOneAffine ω hω) := by
  let e : CommRingCat.of (R K) ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (paperMarkOneEval ω hω).toRingHom
  change IsClosedImmersion (Spec.map e)
  refine IsClosedImmersion.spec_of_surjective e ?_
  intro t
  refine ⟨MvPolynomial.C t, ?_⟩
  change paperMarkOneEval ω hω (MvPolynomial.C t) = t
  exact MvPolynomial.aeval_C _ t

theorem paperMarkOneChart_isClosedImmersion (ω : K) (hω : IsPrimitiveRoot ω 60) :
    IsClosedImmersion (paperMarkOneChart ω hω) := by
  let _ : IsClosedImmersion (paperMarkOneAffine ω hω) := paperMarkOneAffine_isClosedImmersion ω hω
  change IsClosedImmersion (paperMarkOneAffine ω hω ≫ (originalX₀ChartIso K).inv)
  infer_instance

theorem paperMarkOne_plane_top_le_preimage (ω : K) (hω : IsPrimitiveRoot ω 60) :
    ⊤ ≤ (paperMarkOnePlane ω hω) ⁻¹ᵁ originalOpen K := by
  let m := paperMarkOneAffine ω hω
  let j := parameterization K
  let U := originalOpen K
  change ⊤ ≤ (m ≫ j) ⁻¹ᵁ U
  have hcomp : (m ≫ j) ⁻¹ᵁ U = m ⁻¹ᵁ (j ⁻¹ᵁ U) := Scheme.Hom.comp_preimage m j U
  have hfull : j ⁻¹ᵁ U = ⊤ := preimage_originalOpen K
  exact (hcomp.trans ((congrArg (fun W : (affinePlane K).Opens => m ⁻¹ᵁ W) hfull).trans
    (Scheme.Hom.preimage_top m))).ge

/-- Evaluation of the two true sections X₁/X₀ and X₂/X₀ at this same original mark. -/
theorem paperMarkOne_original_ratio_value (ω : K) (hω : IsPrimitiveRoot ω 60) (i : Fin 2) :
    ((paperMarkOnePlane ω hω).appLE (originalOpen K) ⊤
      (paperMarkOne_plane_top_le_preimage ω hω)).hom
        ((Proj.awayToSection (grade K) (planeX₀ K)).hom (coordinateRatio K i)) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (markCoordinate (paperMarkOneCoords ω hω) i) := by
  let f := paperMarkOneAffine ω hω
  let g := parameterization K
  let e := CommRingCat.ofHom (paperMarkOneEval ω hω).toRingHom
  let s := (Proj.awayToSection (grade K) (planeX₀ K)).hom (coordinateRatio K i)
  have hf : f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app
  have hcomp := Scheme.Hom.appLE_comp_appLE f g (originalOpen K) ⊤ ⊤
    (top_le_preimage_originalOpen K) le_top
  have hmaps : (paperMarkOnePlane ω hω).appLE (originalOpen K) ⊤
      (paperMarkOne_plane_top_le_preimage ω hω) =
      g.appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K) ≫ f.appTop := by
    rw [← hf]
    exact hcomp.symm
  have hnat : (Scheme.ΓSpecIso (CommRingCat.of (R K))).inv ≫ f.appTop =
      e ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    (Scheme.ΓSpecIso_inv_naturality e).symm
  have hv := congrArg (fun a : Γ(originalPlane K, originalOpen K) ⟶ Γ(Spec (CommRingCat.of K), ⊤) =>
    a.hom s) hmaps
  refine hv.trans ?_
  change f.appTop.hom ((g.appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K)).hom s) = _
  rw [show (g.appLE (originalOpen K) ⊤ (top_le_preimage_originalOpen K)).hom s =
      (Scheme.ΓSpecIso (CommRingCat.of (R K))).inv.hom (MvPolynomial.X i) from
    parameterization_appLE_coordinateRatio K i]
  have hval := congrArg (fun a : CommRingCat.of (R K) ⟶ Γ(Spec (CommRingCat.of K), ⊤) =>
    a.hom (MvPolynomial.X i)) hnat
  exact hval.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    (MvPolynomial.aeval_X _ i))

end
end EPIPaperI.ActualPlaneChartZero.OriginalChebyshevPaperMarkOne
