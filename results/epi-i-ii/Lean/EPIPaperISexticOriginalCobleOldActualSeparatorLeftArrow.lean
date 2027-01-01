import EPIPaperISexticOriginalCobleOldLeftSeparatorImage
import EPICobleReesSeparatorCutEquiv

/-! The actual old separator affine arrow to the left arm, with its
precise map to the original affine plane, and its range on the same
globally glued old arm. No exceptional-fibre calculation here. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory BiranII
open EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev L := OriginalCobleOldLeftReesArm K
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev j := originalCobleOldLeftEmbedding K

abbrev originalCobleOldActualSeparatorLeftArrow (t : actualReesIndex (I K)) (s : Poly₂ K) :
    Spec (CommRingCat.of (Cut (I K) t s)) ⟶ L K :=
  Spec.map (CommRingCat.ofHom (includeChart (I K) t s)) ≫ originalCobleOldReesAffineToLeft K t

theorem originalCobleOldActualSeparatorLeftArrow_openImmersion (t : actualReesIndex (I K)) (s : Poly₂ K) :
    IsOpenImmersion (originalCobleOldActualSeparatorLeftArrow K t s) := by
  let l : Spec (CommRingCat.of (Cut (I K) t s)) ⟶ Spec (CommRingCat.of (actualReesChart (I K) t)) :=
    Spec.map (CommRingCat.ofHom (includeChart (I K) t s))
  let hL : IsOpenImmersion l :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (actualReesChart (I K) t))
      (algebraMap (Poly₂ K) (actualReesChart (I K) t) s)
  let a := originalCobleOldReesAffineToLeft K t
  let hA : IsOpenImmersion a := by
    change IsOpenImmersion (Proj.awayι (reesAlgebra.grade (I K))
      (actualReesMonomial (I K) t) (reesAlgebra.monomialDegreeOne_mem_grade t.property.1) Nat.one_pos)
    rw [← Proj.basicOpenIsoSpec_inv_ι]
    infer_instance
  exact @IsOpenImmersion.comp _ _ _ l a hL hA

theorem originalCobleOldActualSeparatorLeftArrow_over_affine (t : actualReesIndex (I K)) (s : Poly₂ K) :
    originalCobleOldActualSeparatorLeftArrow K t s ≫ πL K =
      Spec.map (CommRingCat.ofHom (coefficient (I K) t s)) := by
  let f := CommRingCat.ofHom (algebraMap (Poly₂ K) (actualReesChart (I K) t))
  let g := CommRingCat.ofHom (includeChart (I K) t s)
  change (Spec.map g ≫ originalCobleOldReesAffineToLeft K t) ≫ πL K = _
  have h := reesActualChart_awayι_projToBaseSpec (I K) t
  calc
    _ = Spec.map g ≫ (originalCobleOldReesAffineToLeft K t ≫ πL K) := Category.assoc _ _ _
    _ = Spec.map g ≫ Spec.map f := congrArg (fun x => Spec.map g ≫ x) h
    _ = Spec.map (f ≫ g) := (Spec.map_comp f g).symm
    _ = _ := rfl

theorem originalCobleOldActualSeparatorLeftArrow_range_on_glued_old
    (t : actualReesIndex (I K)) (s : Poly₂ K) :
    let l := originalCobleOldActualSeparatorLeftArrow K t s
    let _ : IsOpenImmersion l := originalCobleOldActualSeparatorLeftArrow_openImmersion K t s
    let _ : IsOpenImmersion (j K) := originalCobleOldLeftEmbedding_isOpenImmersion K
    (l ≫ j K).opensRange = (originalCobleOldSeparatorAffineOpen K t s).val := by
  intro l hL hJ
  let n := Spec.map (CommRingCat.ofHom (includeChart (I K) t s))
  let a := originalCobleOldReesAffineToLeft K t
  let hG := originalCobleOldReesAffineToGlued_isOpenImmersion K t
  let hN : IsOpenImmersion n :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (actualReesChart (I K) t))
      (algebraMap (Poly₂ K) (actualReesChart (I K) t) s)
  have h : l ≫ j K = n ≫ originalCobleOldReesAffineToGlued K t := Category.assoc n a (j K)
  let H := fun f : Spec (CommRingCat.of (Cut (I K) t s)) ⟶ OriginalCobleGluedOldArm K =>
    Set.range f = ((originalCobleOldSeparatorAffineOpen K t s).val : Set (OriginalCobleGluedOldArm K))
  have hh : H (n ≫ originalCobleOldReesAffineToGlued K t) := by
    let _ : IsOpenImmersion n := hN
    let _ : IsOpenImmersion (originalCobleOldReesAffineToGlued K t) := hG
    exact congrArg (fun U : (OriginalCobleGluedOldArm K).Opens => (U : Set (OriginalCobleGluedOldArm K)))
      (originalCobleOldSeparatorAffineOpen_range K t s)
  exact TopologicalSpace.Opens.ext ((congrArg H h).mpr hh)

end EPIPaperISexticProj.E0AlgebraicSpecialization
