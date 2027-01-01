import EPIPaperISexticOriginalCobleDVRActualEulerBranchAmbientContact

/-! On the actual corrected ambient chart, the literal old exceptional
contact point is inside its affine open T. The marked label is the
true original FinTenOrder of k, with no reordered or replaced marks. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev X := OriginalCobleDVRSecondGlobalRees K (v K)
private abbrev D := OriginalCobleDVRActualGammaAEulerFrameData K
private abbrev U (A : D K) := originalCobleDVRActualGammaAFrameUnitOpen K A
private abbrev Q₀ (A : D K) := OriginalCobleDVRActualGammaAFiniteEulerOrderedData K A
private abbrev C (A : D K) := OriginalCobleDVRSecondCentreAffineRing K (v K) (U K A)
private abbrev T (A : D K) (Q : Q₀ K A) := originalCobleDVRSecondOldAmbientGPairAffineOpen K (v K)
  (originalCobleDVRActualGammaAFiniteCentralPair K A Q)
private abbrev j (A : D K) := originalCobleDVRSecondCenterAffineChart K (v K) (U K A)
private abbrev i (b : Bool) (k : Fin 10) : ActualE0BranchIndex := (b,originalCobleFinTenOrder k)
private abbrev p (b : Bool) (k : Fin 10) := originalCobleGammaAOrderedContactToExceptional K (i b k)
private abbrev f (k : Fin 10) :=
  pullback.fst (originalCobleGluedOldProjection K)
    (originalCobleGluedOldMarkedPlaneFieldPoint K (originalCobleFinTenOrder k))≫
      originalCobleDVRSecondActualOldAmbientInclusion K (v K)

theorem originalCobleDVRActualEulerBranchAmbientContact_mem_corrected_open
    (A : D K) (Q : Q₀ K A) (e : C K A ≃+* SrcA K) (b : Bool) (k : Fin 10)
    (he : Spec.map (CommRingCat.ofHom e.toRingHom)≫j K A=originalCobleGammaConormalAChart K)
    (z : Spec (CommRingCat.of K)) :
    f K k (p K b k z) ∈ (T K A Q).val := by
  let g := originalCobleDVRActualEulerBranchAmbientOpenArrow K A Q e (i b k)
  let ℓ := Spec.map (CommRingCat.ofHom (originalCobleActualEulerBranchPointRead K (i b k)))
  have hf : ℓ≫g≫(T K A Q).val.ι=p K b k≫f K k :=
    originalCobleDVRActualEulerBranchAmbientPoint_over_old_contact K A Q e (i b k) he
  have hx : f K k (p K b k z)=(T K A Q).val.ι (g (ℓ z)) :=
    (Scheme.Hom.comp_apply (p K b k) (f K k) z).symm.trans
      ((congrArg (fun m => m z) hf.symm).trans
        ((Scheme.Hom.comp_apply ℓ (g≫(T K A Q).val.ι) z).trans
          (Scheme.Hom.comp_apply g (T K A Q).val.ι (ℓ z))))
  have hm : (T K A Q).val.ι (g (ℓ z))∈(T K A Q).val.ι.opensRange :=
    Scheme.Hom.mem_opensRange.mpr ⟨g (ℓ z),rfl⟩
  have hm' : (T K A Q).val.ι (g (ℓ z))∈(T K A Q).val :=
    (congrArg (fun V : (X K).Opens => (T K A Q).val.ι (g (ℓ z))∈V)
      (Scheme.Opens.opensRange_ι (T K A Q).val)).mp hm
  exact (congrArg (fun q : X K => q∈(T K A Q).val) hx).mpr hm'

end EPIPaperISexticProj.E0AlgebraicSpecialization
