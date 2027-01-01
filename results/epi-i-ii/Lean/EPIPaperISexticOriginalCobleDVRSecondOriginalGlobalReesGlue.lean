import EPIPaperISexticOriginalCobleDVRSecondOriginalAffineReesTransition
import Mathlib.AlgebraicGeometry.RelativeGluing
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! The whole original second blowup, glued via the canonical native
Rees maps on the actual original first-family directed affine cover.
The centre is the same schematic Γ. The exceptional ideal and its
power sheaf live on this resulting global scheme. No divisor frame or
old-component identification is asserted by this glue alone. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev first := originalCobleDVRFirstGlued K v
private abbrev centre := originalCobleDVRSecondCenter K v
private abbrev C := originalCobleDVRSecondAffineOpenCover K v

private theorem second_rees_affine_restriction_id (U : (first K v).affineOpens) :
    originalCobleDVRSecondAffineRestriction K v (le_refl (a := U)) = 𝟙 Γ(first K v,U.val) := by
  have h : (homOfLE (le_refl U.val)).op = 𝟙 (op U.val) := Subsingleton.elim _ _
  exact (congrArg (fun f : op U.val ⟶ op U.val => (first K v).presheaf.map f) h).trans
    ((first K v).presheaf.map_id (op U.val))

private theorem second_rees_affine_restriction_comp {U V W : (first K v).affineOpens}
    (hVU : V ≤ U) (hWV : W ≤ V) :
    originalCobleDVRSecondAffineRestriction K v hVU ≫ originalCobleDVRSecondAffineRestriction K v hWV =
      originalCobleDVRSecondAffineRestriction K v (hWV.trans hVU) := by
  have e : (homOfLE (show V.val ≤ U.val from hVU)).op ≫
      (homOfLE (show W.val ≤ V.val from hWV)).op =
        (homOfLE (show W.val ≤ U.val from hWV.trans hVU)).op := Subsingleton.elim _ _
  exact ((first K v).presheaf.map_comp _ _).symm.trans
    (congrArg (fun f : op U.val ⟶ op W.val => (first K v).presheaf.map f) e)

private theorem second_rees_affine_graded_id (U : (first K v).affineOpens) :
    originalCobleDVRSecondNativeAffineReesGradedMap K v (le_refl (a := U)) =
      GradedRingHom.id (reesAlgebra.grade ((centre K v).ideal U)) := by
  let A := Γ(first K v,U.val)
  let ρ := (originalCobleDVRSecondAffineRestriction K v (le_refl (a := U))).hom
  have hρ : ρ = RingHom.id A := congrArg (fun f : A ⟶ A => f.hom)
    (second_rees_affine_restriction_id K v U)
  apply GradedRingHom.ext
  intro x
  apply Subtype.ext
  change (x : A[X]).map ρ = x.val
  exact (congrArg (fun f => (x : A[X]).map f) hρ).trans Polynomial.map_id

private theorem second_rees_affine_graded_comp {U V W : (first K v).affineOpens}
    (hVU : V ≤ U) (hWV : W ≤ V) :
    (originalCobleDVRSecondNativeAffineReesGradedMap K v hWV).comp
        (originalCobleDVRSecondNativeAffineReesGradedMap K v hVU) =
      originalCobleDVRSecondNativeAffineReesGradedMap K v (hWV.trans hVU) := by
  let A := Γ(first K v,U.val)
  let D := Γ(first K v,W.val)
  let f := (originalCobleDVRSecondAffineRestriction K v hVU).hom
  let g := (originalCobleDVRSecondAffineRestriction K v hWV).hom
  let q := (originalCobleDVRSecondAffineRestriction K v (hWV.trans hVU)).hom
  have he : g.comp f = q := congrArg (fun ρ : A ⟶ D => ρ.hom)
    (second_rees_affine_restriction_comp K v hVU hWV)
  apply GradedRingHom.ext
  intro x
  apply Subtype.ext
  change ((x : A[X]).map f).map g = (x : A[X]).map q
  exact (Polynomial.map_map f g _).trans (congrArg (fun k => (x : A[X]).map k) he)

def originalCobleDVRSecondGlobalReesDiagram : (C K v).I₀ ⥤ Scheme.{u} where
  obj U := OriginalCobleDVRSecondNativeAffineRees K v U
  map f := originalCobleDVRSecondNativeAffineReesTransition K v (leOfHom f)
  map_id U :=
    (Proj.map_congr (second_rees_affine_graded_id K v U) _ _).trans Proj.map_id
  map_comp f g :=
    (Proj.map_congr (second_rees_affine_graded_comp K v (leOfHom g) (leOfHom f)).symm _ _).trans
      (Proj.map_comp _ _ _ _)

def originalCobleDVRSecondGlobalReesNat :
    originalCobleDVRSecondGlobalReesDiagram K v ⟶ (C K v).functorOfLocallyDirected where
  app U := originalCobleDVRSecondNativeAffineReesToOpen K v U
  naturality _ _ f := (originalCobleDVRSecondNativeAffineReesTransition_cartesian K v (leOfHom f)).w

def originalCobleDVRSecondGlobalReesData : (C K v).RelativeGluingData where
  functor := originalCobleDVRSecondGlobalReesDiagram K v
  natTrans := originalCobleDVRSecondGlobalReesNat K v
  equifibered := by
    intro U V f
    exact originalCobleDVRSecondNativeAffineReesTransition_cartesian K v (leOfHom f)

abbrev OriginalCobleDVRSecondGlobalRees :=
  (originalCobleDVRSecondGlobalReesData K v).glued

abbrev originalCobleDVRSecondGlobalProjection :
    OriginalCobleDVRSecondGlobalRees K v ⟶ first K v :=
  (originalCobleDVRSecondGlobalReesData K v).toBase

abbrev originalCobleDVRSecondGlobalReesChart (U : (first K v).affineOpens) :
    OriginalCobleDVRSecondNativeAffineRees K v U ⟶ OriginalCobleDVRSecondGlobalRees K v :=
  colimit.ι (originalCobleDVRSecondGlobalReesData K v).functor U

theorem originalCobleDVRSecondGlobalReesChart_cartesian (U : (first K v).affineOpens) :
    IsPullback (originalCobleDVRSecondNativeAffineReesToOpen K v U)
      (originalCobleDVRSecondGlobalReesChart K v U) U.val.ι
      (originalCobleDVRSecondGlobalProjection K v) :=
  (originalCobleDVRSecondGlobalReesData K v).isPullback_natTrans_ι_toBase U

abbrev originalCobleDVRSecondGlobalExceptionalInclusion :
    pullback (originalCobleDVRSecondGlobalProjection K v) (centre K v).subschemeι ⟶
      OriginalCobleDVRSecondGlobalRees K v :=
  pullback.fst (originalCobleDVRSecondGlobalProjection K v) (centre K v).subschemeι

theorem originalCobleDVRSecondGlobalExceptionalIdeal :
    (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker =
      (centre K v).comap (originalCobleDVRSecondGlobalProjection K v) :=
  (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion _ _).trans
    (congrArg (fun J : (first K v).IdealSheafData =>
      J.comap (originalCobleDVRSecondGlobalProjection K v))
        (Scheme.IdealSheafData.ker_subschemeι (centre K v)))

abbrev originalCobleDVRSecondGlobalExceptionalPowerSheaf (q : ℕ) :
    (OriginalCobleDVRSecondGlobalRees K v).Modules :=
  ((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker ^ q).sheaf

end EPIPaperISexticProj.E0AlgebraicSpecialization
