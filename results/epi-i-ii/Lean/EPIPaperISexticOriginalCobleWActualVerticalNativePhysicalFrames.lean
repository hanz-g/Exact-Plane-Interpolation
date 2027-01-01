import EPIPaperISexticOriginalCobleDVRSecondWNormalizedOrderedVerticalPhysicalTransition
import EPIPaperISexticOriginalCobleDVRSecondWNormalizedPhysicalFrameIdentity

/-! Exact original normalized vertical transition on one same native
physical overlap, expressed directly in the original chosen target
frames, not just the normalized auxiliary record. This is used for a
single nonempty reference Gamma_A overlap in each horizontal axis. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open AlgebraicGeometry.Scheme.Modules EPI.ActualSignedProjPulledFrames
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev F := originalCobleDVRFirstGlued K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev V (U : (F K v).affineOpens) (t : actualReesIndex (I K v U)) :=
  (originalCobleDVRSecondGlobalPrincipalOpen K v U t).val
private abbrev O (Z : Scheme.{u}) : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev M (d q : ℕ) := originalCobleDVRSecondExtendingAmbient K v d q
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K v
private abbrev p := originalCobleDVRSecondWToBinaryGamma K v
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev C (p_z : W K v ⟶ Proj (grade K)) (i j : Fin 2) :=
  originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev E (p_z : W K v ⟶ Proj (grade K)) (i j k : Fin 2) := C K v p_z i j⊓C K v p_z i k
private abbrev coord (j k : Fin 2) := Proj.awayToSection (grade K) (MvPolynomial.X j)
  (TauCeti.MvPolynomial.awayXRatio (R := K) j k)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_vertical_native_physical_frames_transition
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : H K v U t s≤V K v U t) (hs : H K v U t s≤V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁)
    (p_z : W K v ⟶ Proj (grade K)) (i j k : Fin 2)
    (h₀ : (f K v) ⁻¹ᵁ H K v U t s ≤ p_z ⁻¹ᵁ Xo K j)
    (h : (originalCobleWNativeOverlapRatioElementData K v U t s).closed =
      ((f K v) ⁻¹ᵁ H K v U t s).topIso.inv
        (p_z.appLE (Xo K j) ((f K v) ⁻¹ᵁ H K v U t s) h₀ (coord K j k)))
    (S : (W K v).Opens)
    (l : S≤(f K v)⁻¹ᵁ H K v U t s) (hS : S≤E K v p_z i j k) :
    let c := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q i S
      (hS.trans (inf_le_left.trans inf_le_left))
    let z := ((W K v).homOfLE hS).appTop
      (↑(originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j k ^ q) : Γ((E K v p_z i j k).toScheme,⊤))
    (originalCobleWNativeTargetFrameOnPhysicalOpen K v U s d q e₁ b₁ S
      (l.trans ((f K v).preimage_mono hs)) c).hom =
      (O S.toScheme).globalSectionsSmul z≫
      (originalCobleWNativeTargetFrameOnPhysicalOpen K v U t d q e₀ b₀ S
        (l.trans ((f K v).preimage_mono ht)) c).hom := by
  let hY := hS.trans (inf_le_left.trans inf_le_left : E K v p_z i j k≤(p K v)⁻¹ᵁ Xo K i)
  let c := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q i S hY
  let D := originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁
  obtain ⟨hL,hR⟩ := original_Coble_W_normalized_physical_frames_are_actual K v U t s d q ht hs e₀ e₁ b₀ b₁ S l c c
  let ρ := ((W K v).homOfLE hS).appTop
  let u := originalCobleWNamedBidegreeModelVerticalUnit K v p_z i j k
  let z := Units.map ρ.hom.toMonoidHom u
  have hz : ρ (↑(u^q) : Γ((E K v p_z i j k).toScheme,⊤))=(↑(z^q) : Γ(S.toScheme,⊤)) :=
    congrArg (fun r : (Γ(S.toScheme,⊤))ˣ => (↑r : Γ(S.toScheme,⊤)))
      (map_pow (Units.map ρ.hom.toMonoidHom) u q)
  have hT := original_Coble_W_normalized_ordered_vertical_physical_transition K v p_z U t s d q
    ht hs e₀ e₁ b₀ b₁ i j k h₀ h S l hS hY
  exact (congrArg Iso.hom hR.symm).trans (hT.trans
    (congrArg₂ (fun x e => (O S.toScheme).globalSectionsSmul x≫e) hz.symm (congrArg Iso.hom hL)))

end EPIPaperISexticProj.E0AlgebraicSpecialization
