import EPIPaperISexticOriginalCobleDVRSecondGlobalReesIntegral
import EPIPaperISexticOriginalCobleDVRSecondGlobalLocallyNoetherian
import EPIPaperISexticOriginalCobleDVRSecondExtendingHomTorsionFree
import EPIPaperISexticOriginalCobleDVRSecondNativeWActualGeometryKernel
import EPIActualNativeDenseFrame
import EPIActualNativeKrullFrame

/-! No element of the actual extending Hom is infinitely τ-divisible
unless it is zero. The Noetherian affine test open is chosen through
the image of an actual point of the old central component, so the real coefficient is a
nonunit there. The same actual A/B frames are used in the Krull test. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualOpenModuleFrame
open EPI.ActualNativeHomScalar EPI.ActualNativeDenseFrame EPI.ActualNativeKrullFrame
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev X := OriginalCobleDVRSecondGlobalRees K v
private abbrev Z := OriginalCobleDVRSecondCentralFibre K v
private abbrev j := originalCobleDVRSecondCentralToGlobal K v
private abbrev τ := originalCobleDVRSecondGlobalParameter K v
private abbrev A (t : ℕ) := originalCobleDVRSecondExtendingSource K v t
private abbrev B (d q : ℕ) := originalCobleDVRSecondExtendingTarget K v d q

theorem originalCobleDVRSecond_actual_parameter_nonunit_at_central
    (p : Z K v) (U : (X K v).Opens) (hp : j K v p ∈ U) :
    ¬ IsUnit ((X K v).presheaf.map U.leTop.op (τ K v)) := by
  intro hUnit
  have hIm : j K v p ∉ (X K v).basicOpen (τ K v) := by
    intro h
    have h' := (Scheme.Hom.mem_preimage (j K v)).mpr h
    rw [Scheme.preimage_basicOpen_top,originalCobleDVRSecond_actual_parameter_dies K v,
      Scheme.basicOpen_zero] at h'
    exact h'
  have hOpen : (X K v).basicOpen ((X K v).presheaf.map U.leTop.op (τ K v)) = U :=
    (X K v).basicOpen_of_isUnit hUnit
  have hp' : j K v p ∈ (X K v).basicOpen ((X K v).presheaf.map U.leTop.op (τ K v)) :=
    hOpen.symm ▸ hp
  have hR : (X K v).basicOpen ((X K v).presheaf.map U.leTop.op (τ K v)) =
      U ⊓ (X K v).basicOpen (τ K v) := (X K v).basicOpen_res (τ K v) U.leTop.op
  exact hIm ((hR.le hp').2)

theorem originalCoble_extending_Hom_tau_adic_separated (d q t : ℕ)
    (a : A K v t ⟶ B K v d q) :
    letI := originalCobleExtendingHomDVRModule K v d q t
    (∀ n : ℕ, ∃ b : A K v t ⟶ B K v d q, (PowerSeries.X : PowerSeries K) ^ n • b = a) →
    a = 0 := by
  let _ := originalCobleExtendingHomDVRModule K v d q t
  refine fun (h : ∀ n : ℕ, ∃ b : A K v t ⟶ B K v d q,
    (PowerSeries.X : PowerSeries K) ^ n • b = a) => ?_
  let _ : IsIntegral (X K v) := originalCobleDVRSecondGlobalRees_isIntegral K v
  let _ : IsLocallyNoetherian (X K v) := originalCobleDVRSecondGlobalRees_isLocallyNoetherian K v
  obtain ⟨p⟩ := originalCobleOldLeftOverlap_nonempty K
  let z : Z K v := originalCobleDVRSecondCentralOldInclusion K v
    (originalCobleOldLeftEmbedding K p.val)
  let x : X K v := j K v z
  let MA := A K v t
  let MB := B K v d q
  have hA := originalCobleDVRSecondExtendingSource_hasNativeCofinalFrames K v t
  have hB := originalCobleDVRSecondExtendingTarget_hasNativeCofinalFrames K v d q
  obtain ⟨V,_,hxV,⟨eA⟩⟩ := hA ⊤ x (Opens.mem_top x)
  obtain ⟨W,hWV,hxW,⟨eB⟩⟩ := hB V x hxV
  obtain ⟨U,hUa,hxU,hUW⟩ := exists_isAffineOpen_mem_and_subset hxW
  let fA := restrictNativeFrame MA (homOfLE (hUW.trans hWV)) eA
  let fB := restrictNativeFrame MB (homOfLE hUW) eB
  let _ : Nonempty U := ⟨⟨x,hxU⟩⟩
  let _ : IsDomain Γ(X K v,U) := inferInstance
  let _ : IsNoetherianRing Γ(X K v,U) :=
    IsLocallyNoetherian.component_noetherian ⟨U,hUa⟩
  apply native_hom_zero_of_frame_value hB U ⟨x,hxU⟩ fA a
  apply native_hom_value_eq_zero_of_scalar_powers U fB (τ K v)
    (originalCobleDVRSecond_actual_parameter_nonunit_at_central K v z U hxU)
  intro n
  obtain ⟨b,hb⟩ := h n
  refine ⟨b,?_⟩
  have hp : originalCobleSecondDVRScalars K v ((PowerSeries.X : PowerSeries K) ^ n) = (τ K v) ^ n :=
    map_pow (originalCobleSecondDVRScalars K v) PowerSeries.X n
  exact (congrArg (fun c : Γ(X K v,⊤) => b ≫ MB.globalSectionsSmul c) hp.symm).trans
    ((actual_nativeHom_smul (originalCobleSecondDVRScalars K v)
      ((PowerSeries.X : PowerSeries K) ^ n) b).symm.trans hb)

end EPIPaperISexticProj.E0AlgebraicSpecialization
