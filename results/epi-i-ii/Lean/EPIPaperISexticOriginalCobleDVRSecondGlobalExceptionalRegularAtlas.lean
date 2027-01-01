import EPIPaperISexticOriginalCobleDVRSecondGlobalPowerPrincipalChart
import EPIPaperICobleSecondNativeAllDegreeOneCover
import EPIPaperISexticOriginalCobleDVRFirstGluedIntegral

/-! Every point of the actual global second Rees lies in an actual
affine chart with a regular generator of the global exceptional
ideal power. At q=1 this is the effective-Cartier local condition.
No new line bundle or closed pullback is included in this statement. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev B := OriginalCobleDVRSecondGlobalRees K v

theorem originalCobleDVRSecondGlobalExceptionalPower_regularPrincipal_everywhere
    (q : ℕ) (x : B K v) :
    ∃ V : (B K v).affineOpens, x ∈ V.val ∧
      ∃ c : Γ(B K v,V.val), IsRegular c ∧
        (((originalCobleDVRSecondGlobalExceptionalInclusion K v).ker) ^ q).ideal V =
          Ideal.span (Set.singleton c) := by
  let D := originalCobleDVRSecondGlobalReesData K v
  obtain ⟨U,y,hy⟩ := D.cover.exists_eq x
  let I := (originalCobleDVRSecondCenter K v).ideal U
  let a := originalCobleDVRSecondGlobalReesChart K v U
  let W := (nativeReesDegreeOneOpenCover I)
  obtain ⟨t,z,hz⟩ := W.exists_eq y
  let T := nativeExceptionalPowerActualChartOpen I t
  let V := originalCobleDVRSecondGlobalPrincipalOpen K v U t
  have hy' : a y = x := hy
  have hz' : ambientNativeChartArrow I t z = y := hz
  have hyT : y ∈ T := ⟨z,Set.mem_univ _,hz'⟩
  have hxV : x ∈ V.val := ⟨y,hyT,hy'⟩
  let b : U.val := originalCobleDVRSecondNativeAffineReesToOpen K v U y
  have hD : IsDomain Γ(F K v,U.val) :=
    originalCobleDVRFirst_nonempty_affine_sections_domain K v U b.val b.property
  exact ⟨V,hxV,originalCobleDVRSecondGlobalExceptionalPower_regularPrincipal_on_chart K v U t hD q⟩

theorem originalCobleDVRSecondGlobalExceptionalIdeal_regularPrincipal_everywhere
    (x : B K v) :
    ∃ V : (B K v).affineOpens, x ∈ V.val ∧
      ∃ c : Γ(B K v,V.val), IsRegular c ∧
        (originalCobleDVRSecondGlobalExceptionalInclusion K v).ker.ideal V =
          Ideal.span (Set.singleton c) := by
  simpa only [pow_one] using
    originalCobleDVRSecondGlobalExceptionalPower_regularPrincipal_everywhere K v 1 x

end EPIPaperISexticProj.E0AlgebraicSpecialization
