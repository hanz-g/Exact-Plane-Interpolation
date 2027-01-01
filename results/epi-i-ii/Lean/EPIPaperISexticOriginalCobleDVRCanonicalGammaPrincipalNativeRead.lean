import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaSections
import EPIPaperISexticOriginalCobleActualGammaABranchCofinalRationalRead

/-! On every genuine principal Γ_A refinement, the actual whole
canonical moving-chart section has the same native generic coefficient.
The readback goes through the exact Γ_A immersion, then the actual generic
point, not through chosen stalk representatives. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open EPIOneMarkedRees HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev U (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev E (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedSectionsEquiv K v t 1 (U K v t) rfl
private abbrev A := CommRingCat.of (SrcA K)
private abbrev L := CommRingCat.of (RatFunc K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev w := originalCobleGammaConormalAChart K ≫ originalCobleDVRSecondCenterInclusion K v
private abbrev D (e : SrcA K) : (Spec (A K)).Opens := PrimeSpectrum.basicOpen e

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleActualGammaA_principal_generic_from_global_value
    (e : SrcA K) (he : e ≠ 0) (z : Γ(Spec (A K),⊤)) :
    (Scheme.ΓSpecIso (L K)).hom
      ((originalCobleActualGammaA_principal_generic K e he).appTop ((D K e).ι.appTop z)) =
        literalRatPointSource K ((Scheme.ΓSpecIso (A K)).hom z) := by
  let q := originalCobleActualGammaA_principal_generic K e he
  let h := CommRingCat.ofHom (literalRatPointSource K)
  have hq : (D K e).ι.appTop ≫ q.appTop = (Spec.map h).appTop :=
    (Scheme.Hom.comp_appTop q (D K e).ι).symm.trans
      (congrArg Scheme.Hom.appTop (originalCobleActualGammaA_principal_generic_over K e he))
  exact (congrArg (Scheme.ΓSpecIso (L K)).hom (ConcreteCategory.congr_hom hq z)).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality h) z)

theorem originalCobleDVRCanonicalNativeGamma_principal_generic_read
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v))
    (ht : (ρ K) t.val=s.val) (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (e : SrcA K) (he : e ≠ 0)
    (h : (⊤ : (D K e).toScheme.Opens) ≤ ((D K e).ι ≫ w K v) ⁻¹ᵁ (U K v t).val)
    (x : Γ(Y K v,(U K v t).val)) :
    (Scheme.ΓSpecIso (L K)).hom ((originalCobleActualGammaA_principal_generic K e he).appTop
      (((D K e).ι ≫ w K v).appLE (U K v t).val ⊤ h x)) =
      literalRatPointSource K (originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp (E K v t x)) := by
  let j := (D K e).ι
  let q := originalCobleActualGammaA_principal_generic K e he
  let Ω := (U K v t).val
  let tTop : (⊤ : (D K e).toScheme.Opens) ≤ j ⁻¹ᵁ (⊤ : (Spec (A K)).Opens) :=
    j.preimage_top.symm.le
  obtain ⟨h₀,hRead⟩ := originalCobleDVRCanonicalNativeGamma_sections_read K v s t ht hn hp x
  let a := (w K v).appLE Ω ⊤ h₀
  have hj : j.appLE ⊤ ⊤ tTop = j.appTop := j.appLE_eq_app
  have hc : a ≫ j.appTop = (j ≫ w K v).appLE Ω ⊤ h :=
    (congrArg (fun r => a ≫ r) hj.symm).trans
      (Scheme.Hom.appLE_comp_appLE j (w K v) Ω ⊤ ⊤ h₀ tTop)
  calc
    _ = (Scheme.ΓSpecIso (L K)).hom (q.appTop (j.appTop (a x))) :=
      congrArg (fun z => (Scheme.ΓSpecIso (L K)).hom (q.appTop z))
        (ConcreteCategory.congr_hom hc x).symm
    _ = literalRatPointSource K ((Scheme.ΓSpecIso (A K)).hom (a x)) :=
      originalCobleActualGammaA_principal_generic_from_global_value K e he (a x)
    _ = _ := congrArg (literalRatPointSource K) hRead

end EPIPaperISexticProj.E0AlgebraicSpecialization
