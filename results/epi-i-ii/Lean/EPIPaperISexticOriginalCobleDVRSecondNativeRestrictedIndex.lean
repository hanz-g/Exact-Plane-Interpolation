import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerProjection

/-! On a nonempty common affine of the actual integral first family,
a nonzero native second Rees index stays nonzero under restriction.
The actual reduced centre coefficient restriction preserves the same
K scalar from the fixed original DVR. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory Opposite BiranII
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev ρ {U V : (Y K v).affineOpens} (h : V≤U) :=
  (originalCobleDVRSecondAffineRestriction K v h).hom

theorem originalCobleDVRSecondAffineRestriction_injective
    {U V : (Y K v).affineOpens} (h : V≤U) (x : Y K v) (hx : x∈V.val) :
    Function.Injective (ρ K v h) := by
  let _ : IsIntegral (Y K v) := originalCobleDVRFirstGlued_isIntegral K v
  let _ : Nonempty V.val := ⟨⟨x,hx⟩⟩
  exact AlgebraicGeometry.map_injective_of_isIntegral (Y K v) (homOfLE (show V.val≤U.val from h))

def originalCobleDVRSecondNativeRestrictedIndex
    {U V : (Y K v).affineOpens} (h : V≤U) (x : Y K v) (hx : x∈V.val)
    (s : actualReesIndex (I K v U)) :
    actualReesIndex (I K v V) :=
  ⟨ρ K v h s.val, (congrArg (fun L : Ideal (Γ(Y K v,V.val)) => ρ K v h s.val∈L)
    (originalCobleDVRSecondCentre_restriction_eq K v h)).mp (Ideal.mem_map_of_mem _ s.property.1),
    fun he => s.property.2 (originalCobleDVRSecondAffineRestriction_injective K v h x hx
      (he.trans (map_zero (ρ K v h)).symm))⟩

theorem originalCobleDVRSecondNativeRestrictedIndex_val
    {U V : (Y K v).affineOpens} (h : V≤U) (x : Y K v) (hx : x∈V.val)
    (s : actualReesIndex (I K v U)) :
    (originalCobleDVRSecondNativeRestrictedIndex K v h x hx s).val=ρ K v h s.val := rfl

def originalCobleDVRSecondNativeCentreRestriction
    {U V : (Y K v).affineOpens} (h : V≤U) : D K v U →+* D K v V :=
  Ideal.quotientMap (I K v V) (ρ K v h)
    (Ideal.map_le_iff_le_comap.mp (originalCobleDVRSecondCentre_restriction_eq K v h).le)

theorem originalCobleDVRSecondNativeCentreRestriction_mk
    {U V : (Y K v).affineOpens} (h : V≤U) (s : Γ(Y K v,U.val)) :
    originalCobleDVRSecondNativeCentreRestriction K v h (Ideal.Quotient.mk (I K v U) s) =
      Ideal.Quotient.mk (I K v V) (ρ K v h s) := rfl

theorem originalCobleDVRSecondNativeCentreRestriction_K
    {U V : (Y K v).affineOpens} (h : V≤U) (a : K) :
    originalCobleDVRSecondNativeCentreRestriction K v h (originalCobleDVRSecondCentreActualKRing K v U a)=
      originalCobleDVRSecondCentreActualKRing K v V a := by
  let p := originalCobleDVRFirstCoefficientProjection K v
  let c := (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv (PowerSeries.C a)
  have hc : ρ K v h (originalCobleDVRSecondAffineCoeff K v U (PowerSeries.C a)) =
      originalCobleDVRSecondAffineCoeff K v V (PowerSeries.C a) :=
    ConcreteCategory.congr_hom (p.appLE_map (le_top : U.val≤p⁻¹ᵁ ⊤)
      (homOfLE (show V.val≤U.val from h)).op) c
  exact (originalCobleDVRSecondNativeCentreRestriction_mk K v h
    (originalCobleDVRSecondAffineCoeff K v U (PowerSeries.C a))).trans
      (congrArg (Ideal.Quotient.mk (I K v V)) hc)

end EPIPaperISexticProj.E0AlgebraicSpecialization
