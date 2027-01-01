import EPIPaperISexticOriginalCobleDVRSecondGlobalWAffineOverGamma
import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs
import EPIPaperICobleSecondNativeExceptionalPolynomialActualRatio
import EPIPaperICobleSecondNativeExceptionalBinaryIso

/-! Every point of the actual original Gamma has an affine chart over
which the actual global W is the literal standard binary Proj. The
two polynomial coordinates are the existing native generator ratios.
No global triviality or fixed transition outside an affine chart is asserted. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (F K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v

theorem originalCobleDVRSecondGlobalW_binaryProj_on_pair
    (r : OriginalCobleDVRSecondCentralPairIndex K v) :
    ∃ E : pullback (j K v r.U) (p K v) ≅ standardBinaryProj (D K v r.U),
      E.hom ≫ standardBinaryProjection (D K v r.U) =
        pullback.fst (j K v r.U) (p K v) := by
  let U := r.U
  let A := Γ(F K v,U.val)
  let I := J K v U
  let t := r.tτ
  let s := r.tg
  have hI : I = seamPairIdeal t.val s.val := r.pair
  have hS : I = seamPairIdeal s.val t.val := hI.trans (seamPairIdeal_symm _ _)
  have hSpan : Ideal.span (insert t.val (Set.singleton s.val)) = I := hI.symm
  have hCover := nativeExceptionalFibreTwoCharts_covering I t s
    (actualRees_pair_opens_cover I t.val s.val hSpan t.property.1 s.property.1)
  obtain ⟨e,he,heX⟩ :=
    @nativeExceptionalChart_polynomial_of_actualPair A _ r.domain I t.val s.val hI t s rfl rfl r.g_regular
  obtain ⟨f,hf,hfX⟩ :=
    @nativeExceptionalChart_polynomial_of_actualPair A _ r.domain I s.val t.val hS s t rfl rfl r.tau_regular
  obtain ⟨E,hE⟩ := nativeExceptionalFibre_iso_binaryProj_overCentre I t s hCover e f he hf heX hfX
  have h := originalCobleDVRSecondGlobalW_affine_over_Gamma_cartesian K v U
  let eW := h.isoPullback
  let q := pullback.fst (j K v U) (p K v)
  let d := nativeExceptionalFibreToCentre I
  have hq : eW.hom ≫ q = d := h.isoPullback_hom_fst
  have hd : eW.inv ≫ d = q :=
    (congrArg (fun a => eW.inv ≫ a) hq).symm.trans (Iso.inv_hom_id_assoc eW q)
  refine ⟨eW.symm ≪≫ E,?_⟩
  change (eW.inv ≫ E.hom) ≫ standardBinaryProjection (D K v U) = q
  exact (Category.assoc _ _ _).trans ((congrArg (fun a => eW.inv ≫ a) hE).trans hd)

theorem originalCobleDVRSecondGlobalW_locally_binaryProj_over_Gamma
    (x : OriginalCobleActualStrictTransform K) :
    ∃ r : OriginalCobleDVRSecondCentralPairIndex K v,
      x ∈ Set.range (j K v r.U) ∧
      ∃ E : pullback (j K v r.U) (p K v) ≅ standardBinaryProj (D K v r.U),
        E.hom ≫ standardBinaryProjection (D K v r.U) =
          pullback.fst (j K v r.U) (p K v) := by
  let g := originalCobleActualStrictTransformInclusion K
  let u := originalCobleDVROldToFirst K v
  obtain ⟨U,hU,hD,tτ,tg,hτ,hI,hgτ,hτg⟩ :=
    originalCobleDVRSecondCenter_nativePair_every_old_point K v (g x)
  let r : OriginalCobleDVRSecondCentralPairIndex K v := ⟨U,tτ,tg,hD,hτ,hI,hgτ,hτg⟩
  have hi : originalCobleDVRSecondCenterInclusion K v x ∈ U.val := by
    change (g ≫ u) x ∈ U.val
    exact (congrArg (fun y : F K v => y ∈ U.val) (Scheme.Hom.comp_apply g u x)).mpr hU
  have h := originalCobleDVRSecondCenterAffineChart_range K v U
  have hx : x ∈ Set.range (j K v U) := (congrArg (fun Z => x ∈ Z) h).mpr hi
  exact ⟨r,hx,originalCobleDVRSecondGlobalW_binaryProj_on_pair K v r⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
