import EPIPaperISexticOriginalCobleDVRSecondWNormalizedHorizontalPhysicalTransition
import EPIPaperISexticOriginalCobleDVRSecondWNormalizedPhysicalFrameIdentity
import EPIPaperISexticOriginalCobleWNamedModelHorizontalUnitPhysicalReadback

/-! The normalized horizontal transition is the exact transition of the two actual native
physical target frames, with the literal named model scalar restricted to that same original W
open. Orientation is original horizontal Z to original horizontal X. -/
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
private abbrev e := originalCobleDVRSecondAxisNativeToBinary K v
private abbrev Xo (i : Fin 2) := Proj.basicOpen (grade K) (MvPolynomial.X i)
private abbrev C (p_z : W K v ⟶ Proj (grade K)) (i j : Fin 2) :=
  originalCobleDVRSecondWActualEulerCell K v p_z i j
private abbrev E (p_z : W K v ⟶ Proj (grade K)) (j : Fin 2) := C K v p_z 1 j⊓C K v p_z 0 j
private theorem y_le (p_z : W K v ⟶ Proj (grade K)) (j : Fin 2) :
    E K v p_z j≤(p K v)⁻¹ᵁ (Xo K 1⊓Xo K 0) := by
  rw [Scheme.Hom.preimage_inf]
  exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
attribute [local instance] originalCobleDVRSecondGlobalAmbientNativeOverlap_isOpenImmersion

set_option maxRecDepth 1600 in
theorem original_Coble_W_actual_horizontal_native_physical_frames_transition
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (ht : H K v U t s≤V K v U t) (hs : H K v U t s≤V K v U s)
    (e₀ : O (V K v U t).toScheme ≅ (M K v d q).restrict (V K v U t).ι)
    (e₁ : O (V K v U s).toScheme ≅ (M K v d q).restrict (V K v U s).ι)
    (b₀ : OriginalCobleNativeExtendingProductSection K v U t d q e₀)
    (b₁ : OriginalCobleNativeExtendingProductSection K v U s d q e₁)
    (B : (Proj (grade K)).Opens) (hB : ⊤≤(e K v U)⁻¹ᵁ B)
    (hZ : B≤Xo K 1) (hX : B≤Xo K 0) (a : Γ(F K v,U.val))
    (ha : Ideal.Quotient.mk (I K v U) a=originalCobleDVRSecondAxisNativePolyRead K v U B hB 1 hZ Polynomial.X)
    (hRows : s.val-a^2*t.val∈(I K v U)^2)
    (p_z : W K v ⟶ Proj (grade K)) (j : Fin 2) (S : (W K v).Opens)
    (l : S≤(f K v)⁻¹ᵁ H K v U t s) (hS : S≤E K v p_z j) :
    let hY := hS.trans (y_le K v p_z j)
    let c₀ := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q 1 S
      (hY.trans ((p K v).preimage_mono inf_le_left))
    let c₁ := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q 0 S
      (hY.trans ((p K v).preimage_mono inf_le_right))
    let z := ((W K v).homOfLE hS).appTop
      (↑(originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 j ^ (6*(d : ℤ)-38*(q : ℤ))) :
        Γ((E K v p_z j).toScheme,⊤))
    (originalCobleWNativeTargetFrameOnPhysicalOpen K v U s d q e₁ b₁ S
      (l.trans ((f K v).preimage_mono hs)) c₁).hom =
      (O S.toScheme).globalSectionsSmul z≫
      (originalCobleWNativeTargetFrameOnPhysicalOpen K v U t d q e₀ b₀ S
        (l.trans ((f K v).preimage_mono ht)) c₀).hom := by
  let hY := hS.trans (y_le K v p_z j)
  let P := originalCobleWCanonicalAmbientPhysicalPairData K v d q S hY
  let D := originalCobleWNativeNormalizedOverlapDataSplit K v U t s d q ht hs e₀ e₁ b₀ b₁
  let c₀ := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q 1 S
    (hY.trans ((p K v).preimage_mono inf_le_left))
  let c₁ := originalCobleWCanonicalAmbientFrameOnPhysicalOpen K v d q 0 S
    (hY.trans ((p K v).preimage_mono inf_le_right))
  let eL := originalCobleWNativeTargetFrameOnPhysicalOpen K v U t d q e₀ b₀ S
    (l.trans ((f K v).preimage_mono ht)) c₀
  let eR := originalCobleWNativeTargetFrameOnPhysicalOpen K v U s d q e₁ b₁ S
    (l.trans ((f K v).preimage_mono hs)) c₁
  obtain ⟨hL,hR⟩ := original_Coble_W_normalized_physical_frames_are_actual K v U t s d q ht hs e₀ e₁ b₀ b₁ S l
    P.lowerFrame P.upperFrame
  have hL' : D.lowerRefinedFrame l P.lowerFrame=eL := hL.trans
    (congrArg (originalCobleWNativeTargetFrameOnPhysicalOpen K v U t d q e₀ b₀ S
      (l.trans ((f K v).preimage_mono ht))) (original_Coble_W_physical_ambient_pair_lower_is_original_frame K v d q S hY))
  have hR' : D.upperRefinedFrame l P.upperFrame=eR := hR.trans
    (congrArg (originalCobleWNativeTargetFrameOnPhysicalOpen K v U s d q e₁ b₁ S
      (l.trans ((f K v).preimage_mono hs))) (original_Coble_W_physical_ambient_pair_upper_is_original_frame K v d q S hY))
  let ρ := ((W K v).homOfLE hS).appTop
  let u := originalCobleWNamedBidegreeModelHorizontalUnit K v p_z 1 0 j
  let n := 6*(d : ℤ)-38*(q : ℤ)
  have hU : Units.map ρ.hom.toMonoidHom u=P.coordinate :=
    (original_Coble_W_named_model_horizontal_unit_physical_readback K v p_z j S hS).trans
      (original_Coble_W_physical_ambient_pair_coordinate_is_actual_XZ K v d q S hY).symm
  have hz : ρ (↑(u^n) : Γ((E K v p_z j).toScheme,⊤))=(↑(P.coordinate^n) : Γ(S.toScheme,⊤)) :=
    congrArg (fun z : (Γ(S.toScheme,⊤))ˣ => (↑z : Γ(S.toScheme,⊤)))
      ((map_zpow (Units.map ρ.hom.toMonoidHom) u n).trans (congrArg (·^n) hU))
  have hT := original_Coble_W_normalized_horizontal_physical_transition K v U t s d q ht hs e₀ e₁ b₀ b₁
    B hB hZ hX a ha hRows S l hY
  exact (congrArg Iso.hom hR'.symm).trans (hT.trans
    (congrArg₂ (fun z e => (O S.toScheme).globalSectionsSmul z≫e) hz.symm (congrArg Iso.hom hL')))
end EPIPaperISexticProj.E0AlgebraicSpecialization
