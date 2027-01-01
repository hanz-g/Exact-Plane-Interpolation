import EPIPaperISexticOriginalCobleDVRSecondGlobalWLocallyBinaryProj
import EPIPaperICobleStandardBinaryProjIntegral

/-! Actual open cover of the original W by the local binary Proj models over the affine
neighbourhoods of original Gamma. The arrows are the literal pullback projections. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v
private abbrev j (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  originalCobleDVRSecondCenterAffineChart K v r.U
private abbrev D (r : OriginalCobleDVRSecondCentralPairIndex K v) :=
  OriginalCobleDVRSecondCentreAffineRing K v r.U

theorem originalCobleDVRSecondGlobalW_pair_fst_surjective
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    Function.Surjective (pullback.fst (j K v r) (p K v)) := by
  obtain ⟨e, he⟩ := originalCobleDVRSecondGlobalW_binaryProj_on_pair K v r
  intro x
  obtain ⟨z, hz⟩ := standardBinaryProjection_surjective (D K v r) x
  let a := e.inv z
  have h₀ : e.hom a = z :=
    (Scheme.Hom.comp_apply e.inv e.hom z).symm.trans
      (congrArg (fun f : standardBinaryProj (D K v r) ⟶ standardBinaryProj (D K v r) => f z)
        e.inv_hom_id)
  have h₁ := congrArg (fun f : pullback (j K v r) (p K v) ⟶ Spec (CommRingCat.of (D K v r)) =>
    f a) he
  exact ⟨a,h₁.symm.trans ((Scheme.Hom.comp_apply e.hom (standardBinaryProjection (D K v r)) a).trans
    ((congrArg (standardBinaryProjection (D K v r)) h₀).trans hz))⟩

theorem originalCobleDVRSecondGlobalW_projection_surjective :
    Function.Surjective (p K v) := by
  intro x
  obtain ⟨r,hx,_⟩ := originalCobleDVRSecondGlobalW_locally_binaryProj_over_Gamma K v x
  obtain ⟨u,hu⟩ := hx
  obtain ⟨z,hz⟩ := originalCobleDVRSecondGlobalW_pair_fst_surjective K v r u
  let f := pullback.fst (j K v r) (p K v)
  let g := pullback.snd (j K v r) (p K v)
  have h := congrArg (fun a : pullback (j K v r) (p K v) ⟶ OriginalCobleActualStrictTransform K =>
    a z) (pullback.condition (f := j K v r) (g := p K v))
  exact ⟨g z,(Scheme.Hom.comp_apply g (p K v) z).symm.trans
    (h.symm.trans ((Scheme.Hom.comp_apply f (j K v r) z).trans ((congrArg (j K v r) hz).trans hu)))⟩

def originalCobleDVRSecondGlobalW_nativePairOpenCover : (W K v).OpenCover where
  I₀ := OriginalCobleDVRSecondCentralPairIndex K v
  X r := pullback (j K v r) (p K v)
  f r := pullback.snd (j K v r) (p K v)
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_,?_⟩
    · intro w
      obtain ⟨r,hr,_⟩ := originalCobleDVRSecondGlobalW_locally_binaryProj_over_Gamma K v (p K v w)
      refine ⟨r,?_⟩
      rw [Scheme.Pullback.range_snd]
      exact hr
    · intro r
      change IsOpenImmersion (pullback.snd (j K v r) (p K v))
      let _ : IsOpenImmersion (j K v r) := originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v r.U
      infer_instance

end EPIPaperISexticProj.E0AlgebraicSpecialization
