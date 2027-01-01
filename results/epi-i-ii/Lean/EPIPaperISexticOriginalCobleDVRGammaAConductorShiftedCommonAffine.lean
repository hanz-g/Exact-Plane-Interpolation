import EPIPaperISexticOriginalCobleDVRActualGammaACanonicalMovingChart
import EPIPaperISexticOriginalCobleDVRActualGammaASameArcCorrectionCover

/-! One actual first-family affine on which the whole-Γ_A conductor
radius and the actual moving marked radius coexist. The rational
correction remains the one chosen from the same original arc. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] originalCobleGammaConormalAChart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev A := Spec (CommRingCat.of (SrcA K))
private abbrev D (d : SrcA K) : (A K).Opens := PrimeSpectrum.basicOpen d
private abbrev g := originalCobleGammaConormalAChart K
private abbrev i := originalCobleDVRSecondCenterInclusion K v
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev O (t : actualReesIndex (J K v)) := originalCobleDVRSelectedGluedAffineOpen K v t 1
private abbrev S (m : Fin 10) (c : K) := originalCobleDVRShiftedRadialOpen K v m c
private abbrev a := (g K ≫ originalCobleActualStrictTransformInclusion K) ≫ originalCobleDVROldToFirst K v

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleActualGammaA_generic_read_principal_restriction
    (d e : SrcA K) (hd : d ≠ 0) (he : e ≠ 0) (h : D K e ≤ D K d)
    (z : Γ((D K d).toScheme,⊤)) :
    (originalCobleActualGammaA_principal_generic K e he).appTop
      (((A K).homOfLE h).appTop z) =
        (originalCobleActualGammaA_principal_generic K d hd).appTop z := by
  let f := originalCobleActualGammaA_principal_generic K e he
  let k := originalCobleActualGammaA_principal_generic K d hd
  let j := (A K).homOfLE h
  have hEq : f ≫ j = k := by
    apply (cancel_mono (D K d).ι).mp
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => f ≫ t) (Scheme.homOfLE_ι _ _)).trans
        ((originalCobleActualGammaA_principal_generic_over K e he).trans
          (originalCobleActualGammaA_principal_generic_over K d hd).symm))
  exact ConcreteCategory.congr_hom
    ((Scheme.Hom.comp_appTop f j).symm.trans (congrArg Scheme.Hom.appTop hEq)) z

theorem originalCobleDVR_conductor_and_shifted_common_affine
    (t : actualReesIndex (J K v))
    (hO : i K v ⁻¹ᵁ (O K v t).val = (g K).opensRange)
    (m : Fin 10) (c : K) (q : PrimeSpectrum (SrcA K))
    (d : SrcA K) (hd : d ≠ 0) (hq : q ∈ D K d)
    (hD : D K d ≤ originalCobleDVRActualGammaAShiftedOpen K v m c)
    (z : Γ((D K d).toScheme,⊤)) :
    ∃ (U : (Y K v).affineOpens) (e : SrcA K) (he : e ≠ 0),
      U.val ≤ (O K v t).val ∧ U.val ≤ (S K v m c).val ∧
      q ∈ D K e ∧ D K e ≤ a K v ⁻¹ᵁ U.val ∧
      ∃ z' : Γ((D K e).toScheme,⊤),
        (originalCobleActualGammaA_principal_generic K e he).appTop z' =
          (originalCobleActualGammaA_principal_generic K d hd).appTop z := by
  have h₀ : g K q ∈ (g K).opensRange := Scheme.Hom.mem_opensRange.mpr ⟨q,rfl⟩
  have hq₀ : i K v (g K q) ∈ (O K v t).val :=
    (Scheme.Hom.mem_preimage (i K v)).mp
      ((congrArg (fun Q => g K q ∈ Q) hO).mpr h₀)
  have hG : a K v = g K ≫ i K v := Category.assoc _ _ _
  have hValue : a K v q = i K v (g K q) :=
    (congrArg (fun f : A K ⟶ Y K v => f q) hG).trans (Scheme.Hom.comp_apply _ _ _)
  let V := (O K v t).val ⊓ (S K v m c).val
  have hq₁ : a K v q ∈ (S K v m c).val := (Scheme.Hom.mem_preimage (a K v)).mp (hD hq)
  have hqV : a K v q ∈ V :=
    ⟨(congrArg (fun y => y ∈ (O K v t).val) hValue).mpr hq₀,hq₁⟩
  obtain ⟨_,⟨W,hW,rfl⟩,hqW,hWV⟩ :=
    (Y K v).isBasis_affineOpens.exists_subset_of_mem_open hqV V.isOpen
  let U : (Y K v).affineOpens := ⟨W,hW⟩
  let E := D K d ⊓ (a K v ⁻¹ᵁ U.val)
  have hqE : q ∈ E := ⟨hq,(Scheme.Hom.mem_preimage (a K v)).mpr hqW⟩
  obtain ⟨_,⟨e,rfl⟩,hqe,heE⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := SrcA K)).exists_subset_of_mem_open hqE E.isOpen
  have he : e ≠ 0 := fun hh => (PrimeSpectrum.mem_basicOpen e q).mp hqe
    ((congrArg (fun z : SrcA K => z ∈ q.asIdeal) hh).mpr q.asIdeal.zero_mem)
  let heD : D K e ≤ D K d := heE.trans inf_le_left
  exact ⟨U,e,he,hWV.trans inf_le_left,hWV.trans inf_le_right,hqe,heE.trans inf_le_right,
    ((A K).homOfLE heD).appTop z,
      originalCobleActualGammaA_generic_read_principal_restriction K d e hd he heD z⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
