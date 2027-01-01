import BiranIINativeTwoArmPrincipalDifference
import BiranIINativeSubopenFrameIso
import BiranIINativeIntegralAffineQuotient

/-! Actual epi section lifts over each principal inverse image in a
two-affine-arm marked chart. The three smaller denominator maps are
those of the same base coefficient. Every new local basis is a
restriction of the original native frame, not an additional premise. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
open BiranII.NativeTwoArmPrincipalDifference BiranII.NativeTwoArmPrincipalPreimage
open BiranII.NativeSubopenFrameIso BiranII.NativeIntegralAffineQuotient
open BiranII.NativeTwoOpenSectionLift EPI.ActualOpenModuleFrame

namespace BiranII.NativeTwoArmPrincipalQuotientLift
universe u
set_option autoImplicit false
noncomputable section

theorem actual_native_two_arm_principal_quotient_lift
    {X Y : Scheme.{u}} [IsIntegral X] (p : X ⟶ Y)
    (D : Y.Opens) (s : Γ(Y,D)) (S : ShortComplex X.Modules) (hE : S.Exact)
    [Mono S.f] [Epi S.g] (U V : X.Opens)
    (hu : U ≤ p ⁻¹ᵁ D) (hv : V ≤ p ⁻¹ᵁ D) (hCov : U ⊔ V = p ⁻¹ᵁ D)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen (U ⊓ V))
    (eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ S.X₁.restrict U.ι)
    (eV : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ S.X₁.restrict V.ι)
    (hD : Function.Surjective (fun z : Γ(S.X₁,U) × Γ(S.X₁,V) =>
      S.X₁.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op z.1 -
      S.X₁.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op z.2)) :
    Function.Surjective (S.g.app (p ⁻¹ᵁ (Y.basicOpen s))) := by
  let M := S.X₁
  let W := U ⊓ V
  let a := p.appLE D U hu s
  let b := p.appLE D V hv s
  let c := p.appLE D W (inf_le_left.trans hu) s
  let U' := X.basicOpen a
  let V' := X.basicOpen b
  let W' := X.basicOpen c
  let eW := native_restricted_frame_iso M U eU W inf_le_left
  let xU := ambientCompatibleFrameSection M U eU
  let xV := ambientCompatibleFrameSection M V eV
  let xW := ambientCompatibleFrameSection M W eW
  have hd := actual_native_two_arm_principal_difference p D s M U V hu hv hCov hU hV hW
    xU xV xW (native_frame_top_bijective M U eU) (native_frame_top_bijective M V eV)
    (native_frame_top_bijective M W eW) hD
    (ambientCompatibleFrameSection_bijective M U eU U' (X.basicOpen_le a))
    (ambientCompatibleFrameSection_bijective M V eV V' (X.basicOpen_le b))
    (ambientCompatibleFrameSection_bijective M W eW W' (X.basicOpen_le c))
  let eU' := native_restricted_frame_iso M U eU U' (X.basicOpen_le a)
  let eV' := native_restricted_frame_iso M V eV V' (X.basicOpen_le b)
  have hu' : Function.Surjective (S.g.app U') :=
    native_framed_affine_quotient_lifts_on_integral S hE U' (hU.basicOpen a) eU'
  have hv' : Function.Surjective (S.g.app V') :=
    native_framed_affine_quotient_lifts_on_integral S hE V' (hV.basicOpen b) eV'
  obtain ⟨hCover,_,_,_⟩ := actual_native_two_arm_principal_preimage p D s U V hu hv hCov
  let Q := p ⁻¹ᵁ (Y.basicOpen s)
  have hCover' : U' ⊔ V' = Q := hCover
  let i : U' ⟶ Q := homOfLE ((show U' ≤ U' ⊔ V' from le_sup_left).trans hCover'.le)
  let j : V' ⟶ Q := homOfLE ((show V' ≤ U' ⊔ V' from le_sup_right).trans hCover'.le)
  have hex : Function.Exact (S.f.app (U' ⊓ V')) (S.g.app (U' ⊓ V')) :=
    native_sections_exact_of_mono_exact S hE (U' ⊓ V')
  exact native_sections_lift_of_two_open_difference S.f S.g S.zero U' V' Q i j
    hCover'.ge hu' hv' hex hd

end
end BiranII.NativeTwoArmPrincipalQuotientLift
