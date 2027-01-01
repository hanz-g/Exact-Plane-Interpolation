import EPIPaperISexticOriginalCobleDVRSecondWLocalReciprocalEulerProjection
import EPIPaperICobleSecondNativeEulerShearedRowRatios
import EPIPaperISexticOriginalCobleDVRSecondWNativeOverlapCartesian

/-! The physical native overlap map followed by the supplied actual
global Euler projection is precisely the local Euler arrow after the
same native quotient restriction. Local map compatibility is explicit,
not an asserted global p_z. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev n (U : (Y K v).affineOpens) := originalCobleDVRSecondNativeExceptionalToGlobalW K v U
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev j (U : (Y K v).affineOpens) := originalCobleDVRSecondCenterAffineChart K v U
private abbrev hW (U : (Y K v).affineOpens) :=
  originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U
private abbrev a (U : (Y K v).affineOpens) (s : actualReesIndex (I K v U)) :=
  nativeExceptionalFibreChart (I K v U) s ≫ (hW K v U).isoPullback.hom

theorem original_Coble_W_reciprocal_overlap_projects_to_actual_local_Euler_arrow
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : Γ(Y K v,U.val))
    (hRow : δ*s.val-t.val ≠ 0) (p_z : W K v ⟶ Proj (grade K))
    (hLocal : pullback.snd (j K v U) (p K v) ≫ p_z =
      originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R (Ideal.Quotient.mk (I K v U) δ)) :
    let J := I K v U
    let t' := reciprocalEulerNativeRow J s t δ hRow
    let l := originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R (Ideal.Quotient.mk J δ)
    originalCobleDVRSecondWNativeOverlapToW K v U s t' ≫ p_z =
      Spec.map (CommRingCat.ofHom (nativeExceptionalOverlapLeft J s t')) ≫ (a K v U s ≫ l) := by
  let J := I K v U
  let t' := reciprocalEulerNativeRow J s t δ hRow
  let φ := CommRingCat.ofHom (nativeExceptionalOverlapLeft J s t')
  let l := originalCobleDVRSecondW_localReciprocalEulerProjection K v U t s R (Ideal.Quotient.mk J δ)
  let W₀ := (hW K v U).isoPullback.hom
  let f := nativeExceptionalFibreChart J s
  have hn : W₀ ≫ pullback.snd (j K v U) (p K v) = n K v U := (hW K v U).isoPullback_hom_snd
  have hN : n K v U ≫ p_z = W₀ ≫ l :=
    (congrArg (fun u => u ≫ p_z) hn.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (fun u => W₀ ≫ u) hLocal))
  change ((Spec.map φ ≫ f) ≫ n K v U) ≫ p_z = Spec.map φ ≫ ((f ≫ W₀) ≫ l)
  simp only [Category.assoc,hN]

end EPIPaperISexticProj.E0AlgebraicSpecialization
