import EPIPaperISexticOriginalCobleDVRSecondWNativeProductClosedTransition

/-! The same original W→second ambient overlap ring map factors the
known product transition. Inputs to the normalized branches are the
actual readbacks of the Rees ratio and ambient scalar, not arbitrary
replacement transitions between unrelated frames. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite BiranII
open AlgebraicGeometry.Scheme.Modules EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev f := originalCobleDVRSecondGlobalWToSecond K v
private abbrev I (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev H (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  originalCobleDVRSecondGlobalAmbientNativeOverlapOpen K v U t s
private abbrev Wₒ (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :=
  f K v ⁻¹ᵁ H K v U t s

abbrev originalCobleDVRSecondWTargetOverlapScalarMap
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    Γ((H K v U t s).toScheme,⊤) →+* Γ((Wₒ K v U t s).toScheme,⊤) :=
  (morphismRestrict (f K v) (H K v U t s)).appTop.hom

abbrev originalCobleDVRSecondWTargetOverlapAmbientRatio
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) :
    Γ((H K v U t s).toScheme,⊤) :=
  let C := originalCobleDVRSecondGlobalAmbientNativeOverlapCoordinates K v U t s
  (H K v U t s).topIso.inv
    (C.inv (reesOverlapLeftRing (I K v U) t s (reesChartRatio (I K v U) t s)))

theorem original_Coble_W_target_overlap_scalar_factors
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (q : ℕ)
    (r : Γ((H K v U t s).toScheme,⊤)) :
    let ρ := originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
    let z := originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s
    ρ (z^q*r) = (ρ z)^q * ρ r := by
  let ρ := originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
  let z := originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s
  exact (map_mul ρ (z^q) r).trans
    (congrArg (fun x => x * ρ r) (map_pow ρ z q))

theorem original_Coble_W_target_overlap_vertical_scalar
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (q : ℕ)
    (r : Γ((H K v U t s).toScheme,⊤))
    (ζ : Γ((Wₒ K v U t s).toScheme,⊤))
    (hz : originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
      (originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s) = ζ)
    (hr : originalCobleDVRSecondWTargetOverlapScalarMap K v U t s r = 1) :
    originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
      ((originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s)^q*r) = ζ^q := by
  simpa only [hz,hr,mul_one] using
    original_Coble_W_target_overlap_scalar_factors K v U t s q r

private theorem horizontal_product {R : Type u} [CommRing R] (y : Rˣ) (d q : ℕ) :
    (↑(y^(2*(q : ℤ))) : R) * ((↑(y^(-(40*(q : ℤ)))) : R) * (↑(y^(6*(d : ℤ))) : R)) =
      (↑(y^(6*(d : ℤ)-38*(q : ℤ))) : R) := by
  rw [← Units.val_mul,← Units.val_mul,← zpow_add,← zpow_add]
  exact congrArg (fun b : ℤ => (↑(y^b) : R)) (by ring)

theorem original_Coble_W_target_overlap_horizontal_scalar
    (U : (F K v).affineOpens) (t s : actualReesIndex (I K v U)) (d q : ℕ)
    (r : Γ((H K v U t s).toScheme,⊤))
    (y : (Γ((Wₒ K v U t s).toScheme,⊤))ˣ)
    (hz : originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
      (originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s) = ↑(y^(2 : ℤ)))
    (hr : originalCobleDVRSecondWTargetOverlapScalarMap K v U t s r =
      (↑(y^(-(40*(q : ℤ)))) : Γ((Wₒ K v U t s).toScheme,⊤)) *
        (↑(y^(6*(d : ℤ))) : Γ((Wₒ K v U t s).toScheme,⊤))) :
    originalCobleDVRSecondWTargetOverlapScalarMap K v U t s
      ((originalCobleDVRSecondWTargetOverlapAmbientRatio K v U t s)^q*r) =
        ↑(y^(6*(d : ℤ)-38*(q : ℤ))) := by
  let R := Γ((Wₒ K v U t s).toScheme,⊤)
  have hy : (↑(y^(2 : ℤ)) : R)^q = (↑(y^(2*(q : ℤ))) : R) := by
    rw [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val]
  have h := original_Coble_W_target_overlap_scalar_factors K v U t s q r
  exact h.trans ((congrArg₂ (· * ·)
    ((congrArg (fun a : R => a^q) hz).trans hy) hr).trans (horizontal_product y d q))

end EPIPaperISexticProj.E0AlgebraicSpecialization
