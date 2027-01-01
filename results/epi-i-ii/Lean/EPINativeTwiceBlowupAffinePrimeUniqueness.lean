import TauCeti.AlgebraicGeometry.Blowup.Restriction

/-! The actual original two-stage off-centre prime lift is unique.
The forward and reverse polynomial valuation theorems retain its
location; here equality of the affine prime ideals forces equality
of the actual points in the two original blowups. No independently
chosen prime or assumed uniqueness is used. -/
namespace EPI.NativeTwiceBlowupAffinePrimeUniqueness
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

private theorem same_off_centre_fibre
    {P : Scheme.{u}} (I : P.IdealSheafData)
    {x y : I.blowup}
    (hx : I.blowupToBase x ∉ I.support) (hy : I.blowupToBase y ∉ I.support)
    (h : I.blowupToBase x = I.blowupToBase y) : x = y := by
  let U : P.Opens := I.support.compl
  let V : I.blowup.Opens := I.blowupToBase ⁻¹ᵁ U
  let r : V.toScheme ⟶ U.toScheme := I.blowupToBase ∣_ U
  let _ : IsIso r := I.isIso_blowupToBase_restrict_compl_support
  let j : V.toScheme ⟶ P := V.ι ≫ I.blowupToBase
  have hj : r ≫ U.ι = j := morphismRestrict_ι I.blowupToBase U
  let _ : IsOpenImmersion j := by
    rw [← hj]
    infer_instance
  let xV : V.toScheme := ⟨x,hx⟩
  let yV : V.toScheme := ⟨y,hy⟩
  have hV : j xV = j yV := h
  exact congrArg V.ι (j.isOpenEmbedding.injective hV)

/-- Any two actual points outside the two original pulled centres
with the same affine height-one ideal are the same point of the
original twice-blown-up surface. This applies to the same chart
points retained by actual forward and reverse valuation readback. -/
theorem actual_native_twice_blowup_affine_prime_lift_unique
    {P : Scheme.{u}} {R : Type u} [CommRing R]
    (I : P.IdealSheafData) (J : I.blowup.IdealSheafData)
    (j : Spec (CommRingCat.of R) ⟶ P)
    (η θ : PrimeSpectrum R) (hPrime : η.asIdeal = θ.asIdeal)
    (z w : J.blowup)
    (hzJ : J.blowupToBase z ∉ J.support)
    (hwJ : J.blowupToBase w ∉ J.support)
    (hzI : (J.blowupToBase ≫ I.blowupToBase) z ∉ I.support)
    (hwI : (J.blowupToBase ≫ I.blowupToBase) w ∉ I.support)
    (hz : (J.blowupToBase ≫ I.blowupToBase) z = j (show ↥(Spec (CommRingCat.of R)) from η))
    (hw : (J.blowupToBase ≫ I.blowupToBase) w = j (show ↥(Spec (CommRingCat.of R)) from θ)) :
    z = w := by
  have hη : η = θ := PrimeSpectrum.ext_iff.mpr hPrime
  have hLoc : (J.blowupToBase ≫ I.blowupToBase) z =
      (J.blowupToBase ≫ I.blowupToBase) w :=
    hz.trans ((congrArg (fun v : PrimeSpectrum R =>
      j (show ↥(Spec (CommRingCat.of R)) from v)) hη).trans hw.symm)
  have hY : J.blowupToBase z = J.blowupToBase w :=
    same_off_centre_fibre I hzI hwI hLoc
  exact same_off_centre_fibre J hzJ hwJ hY

end
end EPI.NativeTwiceBlowupAffinePrimeUniqueness
