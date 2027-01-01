import EPIPaperIActualOriginalPairZeroRadialRatio
import EPIPaperISeamCoordinates

/-! Exact native radial lift of the original normalized zero-node overlap.
The same two branch evaluations are retained after inverting the first
radial ratio and the originally chosen separating mask. -/
namespace EPI.Incidence.Coble.FirstNormalNativeConductor
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble EPI.Incidence.Coble.ProjectiveMarks
open EPI.Incidence.Coble.ProjCoordinates EPI.Incidence.Coble.FirstNormalNativeLine
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.BlowCenter EPI.Incidence.Coble.Copies
open EPI.Incidence.Coble.ReesChange EPI.Incidence.Coble.RadialChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)
private abbrev a₀ := actualOriginalPairZeroEndpointAxis
private abbrev S (b : Bool) := OriginalFrontConductorOverlap K e (a₀ b)
private abbrev ep (b : Bool) := actualOriginalPairZeroEndpointEval K e b
private abbrev φ (b : Bool) := originalFrontConductorOverlapPlaneMap K e (a₀ b)
private abbrev R₀ (b : Bool) (k : Fin 2) := actualOriginalPairZeroRadialRatio K e (a₀ b) k
private abbrev v (b : Bool) := SlowContacts.endVector (point e) b
private abbrev d₀ (b : Bool) := if b then (1 : K) else point e 0
private abbrev G := markedBinaryGrade K

private theorem endpointScalar (b : Bool) (x : K) :
    ep K e b (algebraMap K (S K e b) x) = x := by
  unfold ep actualOriginalPairZeroEndpointEval
  change Away.lift (G K) (MvPolynomial.eval (Image.branch (point e) (none,b))) _
    (algebraMap (G K 0) (S K e b) (algebraMap K (G K 0) x)) = x
  rw [Away.lift_algebraMap,SetLike.GradeZero.coe_algebraMap]
  exact MvPolynomial.eval_C x

private theorem endpointPlaneX (b : Bool) (k : Fin 2) :
    ep K e b (φ K e b (X k)) = 0 := by
  have hIdx : (0 : Fin 3).succAbove k = k.succ := by fin_cases k <;> rfl
  have hφ : φ K e b (X k) =
      originalFrontConductorOverlapFromForm K e (a₀ b) (markedSexticFormRatio K e 0 k.succ) := by
    change originalFrontConductorOverlapFromForm K e (a₀ b)
      (markedSexticAffineCoordinates K e 0 (X k)) = _
    rw [markedSexticAffineCoordinates,aeval_X,hIdx]
  rw [hφ]
  let f : MvPolynomial (Fin 2) K →+* K := MvPolynomial.eval (Image.branch (point e) (none,b))
  have hf : IsUnit (f (markedSexticForm K e 0)) := by
    cases b
    · change IsUnit (MvPolynomial.eval ![0,1] (Image.V (point e) 0))
      rw [Cusp.v_start]
      exact isUnit_iff_ne_zero.mpr (opens e).base
    · change IsUnit (MvPolynomial.eval ![1,0] (Image.V (point e) 0))
      rw [Cusp.v_end]
      exact isUnit_one
  have hDen : IsUnit (f (originalFrontConductorOverlapDen K e (a₀ b))) := by
    cases b
    · change IsUnit (MvPolynomial.eval ![0,1] (Image.V (point e) 0 * X (1 : Fin 2)))
      rw [map_mul,Cusp.v_start,eval_X]
      change IsUnit (point e 0 * 1)
      rw [mul_one]
      exact isUnit_iff_ne_zero.mpr (opens e).base
    · change IsUnit (MvPolynomial.eval ![1,0] (Image.V (point e) 0 * X (0 : Fin 2)))
      simp [Cusp.v_end]
  have hRaw := Away.lift_comp_awayMap (𝒜 := G K) f (ProjCoordinates.lin K (a₀ b))
    (rfl : originalFrontConductorOverlapDen K e (a₀ b) = _) hDen hf
  have hLift : (ep K e b).comp (originalFrontConductorOverlapFromForm K e (a₀ b)).toRingHom =
      Away.lift (G K) f hf := hRaw
  have hApp := RingHom.congr_fun hLift (markedSexticFormRatio K e 0 k.succ)
  change ep K e b (originalFrontConductorOverlapFromForm K e (a₀ b)
    (markedSexticFormRatio K e 0 k.succ)) = _ at hApp
  rw [hApp,markedSexticFormRatio,Away.lift_mk,
    actual_original_marked_pair_zero_factor K e k, map_mul,
    actual_original_marked_pair_zero_polynomial K e]
  have hZero : f (-((X 0 : MvPolynomial (Fin 2) K) * X 1)) = 0 := by
    cases b <;> simp [f,Image.branch]
  rw [hZero,zero_mul,zero_mul]

/-- Evaluation on both old front branches is the literal origin of
the old plane, before taking the radial direction. -/
theorem actual_original_pair_zero_endpoint_plane_eval (b : Bool) :
    (ep K e b).comp (φ K e b).toRingHom = MvPolynomial.eval (0 : Fin 2 → K) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    change ep K e b (φ K e b (C x)) = MvPolynomial.eval (0 : Fin 2 → K) (C x)
    rw [eval_C]
    change ep K e b (φ K e b (algebraMap K (MvPolynomial (Fin 2) K) x)) = x
    rw [AlgHom.commutes]
    exact endpointScalar K e b x
  · intro k
    change ep K e b (φ K e b (X k)) = MvPolynomial.eval 0 (X k)
    rw [endpointPlaneX K e b,eval_X]
    rfl

private theorem d₀ne (b : Bool) : d₀ K e b ≠ 0 := by
  cases b
  · exact (opens e).base
  · exact one_ne_zero

private theorem v₀ne [CharZero K] (b : Bool) : v K e b 0 ≠ 0 := by
  cases b
  · norm_num [v,SlowContacts.endVector]
  · exact (opens e).top

/-- The localization inverts only the true first radial ratio and
the original chosen window's separating mask. -/
def actualOriginalPairZeroWindowDen (b : Bool) (L : ProjectiveMarks.Window (specialList e) 0) :
    S K e b := R₀ K e b 0 * φ K e b L.mask

abbrev ActualOriginalPairZeroRadialWindow (b : Bool) (L : ProjectiveMarks.Window (specialList e) 0) :=
  Localization.Away (actualOriginalPairZeroWindowDen K e b L)

private theorem originalZero : specialList e 0 = (0 : Fin 2 → K) := by
  change EPIOneMarkedRees.markCoordinate (site (point e) 0) = _
  rw [Cusp.first_site]
  funext k
  fin_cases k <;> rfl

/-- Exact affine lift to the same old radial chart; both the plane
composite and the actual endpoint slope are read in the same rings.
No choice of new branch or new normalized sextic. -/
theorem actual_original_pair_zero_radial_window_lift [CharZero K]
    (b : Bool) (L : ProjectiveMarks.Window (specialList e) 0) :
    let A := ActualOriginalPairZeroRadialWindow K e b L
    let α : S K e b →+* A := algebraMap _ _
    ∃ (σ : RingOf L 0 →+* A) (ε : A →+* K),
      ε.comp α = ep K e b ∧
      (σ.comp (restrictRing L 0)).comp (radial (specialList e 0) 0) = α.comp (φ K e b).toRingHom ∧
      ε.comp (σ.comp (restrictRing L 0)) =
        MvPolynomial.eval ![0,v K e b 1 / v K e b 0] := by
  let δ := actualOriginalPairZeroWindowDen K e b L
  let A := ActualOriginalPairZeroRadialWindow K e b L
  let α : S K e b →+* A := algebraMap _ _
  have hRVal (k : Fin 2) : ep K e b (R₀ K e b k) = -v K e b k / d₀ K e b :=
    actual_original_marked_pair_zero_radial_endpoint_value K e b k
  have hMask : ep K e b (φ K e b L.mask) = 1 := by
    have h := RingHom.congr_fun (actual_original_pair_zero_endpoint_plane_eval K e b) L.mask
    change ep K e b (φ K e b L.mask) = MvPolynomial.eval 0 L.mask at h
    exact h.trans (by simpa only [originalZero K e] using L.one)
  have hDen : IsUnit (ep K e b δ) := by
    change IsUnit (ep K e b (R₀ K e b 0 * φ K e b L.mask))
    rw [map_mul,hMask,mul_one,hRVal]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr (v₀ne K e b)) (d₀ne K e b))
  let ε : A →+* K := IsLocalization.Away.lift δ hDen
  have hε : ε.comp α = ep K e b := IsLocalization.Away.lift_comp (S := A) (g := ep K e b) δ hDen
  have hε' (x : S K e b) : ε (α x) = ep K e b x := RingHom.congr_fun hε x
  have hU : IsUnit (α (R₀ K e b 0) * α (φ K e b L.mask)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := A) δ
  have hR : IsUnit (α (R₀ K e b 0)) := isUnit_of_mul_isUnit_left hU
  let invR : A := ↑(hR.unit⁻¹)
  have hInv : α (R₀ K e b 0) * invR = 1 := by
    change α (R₀ K e b 0) * ↑(hR.unit⁻¹) = 1
    calc
      _ = (↑hR.unit : A) * ↑(hR.unit⁻¹) :=
        congrArg (fun x : A => x * (↑(hR.unit⁻¹) : A)) hR.unit_spec.symm
      _ = 1 := Units.mul_inv hR.unit
  let w : Fin 2 → A := ![α (φ K e b (X 0)), α (R₀ K e b 1) * invR]
  let ρ : Polys K →+* A := MvPolynomial.eval₂Hom (α.comp (algebraMap K (S K e b))) w
  let p := originalFrontConductorOverlapDehom K e (a₀ b) (actualOriginalMarkedPairForm K e 0)
  have hFac (k : Fin 2) : α (φ K e b (X k)) = α p * α (R₀ K e b k) := by
    rw [← map_mul]
    exact congrArg α (actual_original_marked_pair_zero_radial_ratio K e (a₀ b) k).symm
  have hProd : w 0 * w 1 = α (φ K e b (X 1)) := by
    change α (φ K e b (X 0)) * (α (R₀ K e b 1) * invR) = _
    rw [hFac 0,hFac 1]
    calc
      _ = α p * α (R₀ K e b 1) * (α (R₀ K e b 0) * invR) := by ring
      _ = _ := by rw [hInv,mul_one]
  have hρ : ρ.comp (radial (specialList e 0) 0) = α.comp (φ K e b).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change ρ (radial (specialList e 0) 0 (C x)) = α (φ K e b (C x))
      rw [radial_C]
      rw [show ρ (C x) = (α.comp (algebraMap K (S K e b))) x from MvPolynomial.eval₂Hom_C _ _ _]
      change α (algebraMap K (S K e b) x) = α (φ K e b (algebraMap K (Polys K) x))
      rw [AlgHom.commutes]
    · intro k
      change ρ (radial (specialList e 0) 0 (X k)) = α (φ K e b (X k))
      rw [radial_X,originalZero K e]
      fin_cases k
      · simp [ρ,PlaneBlowup.ray,w]
      · simpa [ρ,PlaneBlowup.ray] using hProd
  have hρMask : ρ (filterPoly L 0) = α (φ K e b L.mask) := RingHom.congr_fun hρ L.mask
  have hρU : IsUnit (ρ (filterPoly L 0)) := hρMask.symm ▸ isUnit_of_mul_isUnit_right hU
  let σ : RingOf L 0 →+* A := IsLocalization.Away.lift (filterPoly L 0) hρU
  have hσ : σ.comp (restrictRing L 0) = ρ :=
    IsLocalization.Away.lift_comp (S := RingOf L 0) (g := ρ) (filterPoly L 0) hρU
  have hslope : ε (w 1) = v K e b 1 / v K e b 0 := by
    have hP : w 1 * α (R₀ K e b 0) = α (R₀ K e b 1) := by
      change (α (R₀ K e b 1) * invR) * α (R₀ K e b 0) = _
      calc
        _ = α (R₀ K e b 1) * (α (R₀ K e b 0) * invR) := by ring
        _ = _ := by rw [hInv,mul_one]
    have hP' := congrArg ε hP
    rw [map_mul,hε',hε',hRVal,hRVal] at hP'
    apply (eq_div_iff (v₀ne K e b)).mpr
    field_simp [d₀ne K e b] at hP'
    linear_combination -hP'
  have hεσ : ε.comp ρ = MvPolynomial.eval ![0,v K e b 1 / v K e b 0] := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change ε (ρ (C x)) = MvPolynomial.eval ![0,v K e b 1 / v K e b 0] (C x)
      rw [eval_C,show ρ (C x) = α (algebraMap K (S K e b) x) from MvPolynomial.eval₂Hom_C _ _ _]
      rw [hε',endpointScalar]
    · intro k
      change ε (ρ (X k)) = MvPolynomial.eval ![0,v K e b 1 / v K e b 0] (X k)
      rw [show ρ (X k) = w k from MvPolynomial.eval₂Hom_X' _ _ _,eval_X]
      fin_cases k
      · change ε (α (φ K e b (X 0))) = 0
        rw [hε',endpointPlaneX]
      · exact hslope
  exact ⟨σ,ε,hε,(congrArg (fun f : Polys K →+* A => f.comp (radial (specialList e 0) 0)) hσ).trans hρ,
    (congrArg (fun f : Polys K →+* A => ε.comp f) hσ).trans hεσ⟩

end
end EPI.Incidence.Coble.FirstNormalNativeConductor
