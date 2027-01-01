import EPIPaperISexticActualE0FiveLiftRoster
import EPIPaperISexticActualAffineImageE0CotangentMap

/-! All ten original §13.6 image points on the affine image are distinct. The equality test
crosses the literal two denominators before using R→ZMod 1021. There is no map from the
characteristic-zero fraction field to ZMod 1021. -/
noncomputable section

open HomogeneousLocalization

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

private def e0Numerator {S : Type*} [CommRing S] (j : Fin 2) (a : S) : S :=
  if j = 0 then a^6+a else 89*a^5+1

private theorem e0Numerator_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (j : Fin 2) (a : R) : f (e0Numerator j a) = e0Numerator j (f a) := by
  by_cases h : j = 0
  · simp only [e0Numerator, ite_eq_left h, map_add, map_pow]
  · simp only [e0Numerator, ite_eq_right h, map_add, map_mul, map_pow, map_ofNat, map_one]

private theorem actualE0Factor_coordinate_B (K : Type*) [Field K] :
    actualImageFactorRing K (actualAffineImageJetCoord K 0) = ratioBA K := by
  have h := RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.X (0 : Fin 2))
  change actualImageFactorRing K (actualAffineImageJetCoord K 0) =
    affinePlaneMap K (MvPolynomial.X (0 : Fin 2)) at h
  change actualImageFactorRing K (actualAffineImageJetCoord K 0) =
    chartPullback K ((planeWrite K) (MvPolynomial.X (0 : Fin 2))) at h
  rw [planeWrite, MvPolynomial.aeval_X] at h
  have hFin : Fin.succ (0 : Fin 2) = (1 : Fin 3) := by decide
  rw [hFin] at h
  exact h.trans (chartPullback_Y1 K)

private theorem actualE0Factor_coordinate_C (K : Type*) [Field K] :
    actualImageFactorRing K (actualAffineImageJetCoord K 1) = ratioCA K := by
  have h := RingHom.congr_fun (actualImageFactorRing_comp K) (MvPolynomial.X (1 : Fin 2))
  change actualImageFactorRing K (actualAffineImageJetCoord K 1) =
    affinePlaneMap K (MvPolynomial.X (1 : Fin 2)) at h
  change actualImageFactorRing K (actualAffineImageJetCoord K 1) =
    chartPullback K ((planeWrite K) (MvPolynomial.X (1 : Fin 2))) at h
  rw [planeWrite, MvPolynomial.aeval_X] at h
  have hFin : Fin.succ (1 : Fin 2) = (2 : Fin 3) := by decide
  rw [hFin] at h
  exact h.trans (chartPullback_Y2 K)

private theorem actualE0Read_cleared (K : Type*) [Field K]
    (a : K) (u : IsUnit a) (j : Fin 2) :
    actualAffineImageParamRead K a u (actualAffineImageJetCoord K j) * a^2 =
      e0Numerator j a := by
  rcases ((show ∀ l : Fin 2, l = 0 ∨ l = 1 from by decide) j) with rfl | rfl
  · rw [e0Numerator, ite_eq_left rfl]
    change paramAtA (RingHom.id K) u
      (actualImageFactorRing K (actualAffineImageJetCoord K 0)) * a^2 = _
    rw [actualE0Factor_coordinate_B K]
    have h := away_ratio_mul (grade K) (paramPolynomial (RingHom.id K) a)
      (unitA (RingHom.id K) u) (a := formB K) (formA_grade K)
      (by simpa only [one_nsmul] using formB_grade K)
    change paramAtA (RingHom.id K) u (ratioBA K) *
      paramPolynomial (RingHom.id K) a (formA K) =
      paramPolynomial (RingHom.id K) a (formB K) at h
    rw [param_A, param_B] at h
    exact h
  · rw [e0Numerator, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change paramAtA (RingHom.id K) u
      (actualImageFactorRing K (actualAffineImageJetCoord K 1)) * a^2 = _
    rw [actualE0Factor_coordinate_C K]
    have h := away_ratio_mul (grade K) (paramPolynomial (RingHom.id K) a)
      (unitA (RingHom.id K) u) (a := formC K) (formA_grade K)
      (by simpa only [one_nsmul] using formC_grade K)
    change paramAtA (RingHom.id K) u (ratioCA K) *
      paramPolynomial (RingHom.id K) a (formA K) =
      paramPolynomial (RingHom.id K) a (formC K) at h
    rw [param_A, param_C] at h
    exact h

private theorem e0Clear_pair {K : Type*} [Field K] (a b : K)
    (u : IsUnit a) (v : IsUnit b)
    (h : actualAffineImageParamRead K a u = actualAffineImageParamRead K b v) (j : Fin 2) :
    e0Numerator j a * b^2 = e0Numerator j b * a^2 := by
  have hX := RingHom.congr_fun h (actualAffineImageJetCoord K j)
  calc
    _ = (actualAffineImageParamRead K a u (actualAffineImageJetCoord K j) * a^2) * b^2 :=
      congrArg (fun x : K => x*b^2) (actualE0Read_cleared K a u j).symm
    _ = (actualAffineImageParamRead K b v (actualAffineImageJetCoord K j) * b^2) * a^2 := by
      rw [hX]
      ring
    _ = _ := congrArg (fun x : K => x*a^2) (actualE0Read_cleared K b v j)

local instance : Fact (Nat.Prime 1021) := ⟨PaperIFiveSextic.prime1021⟩

private def residualE0Coordinate (j : Fin 2) (a : PaperIFiveSextic.F) : PaperIFiveSextic.F :=
  if j = 0 then PaperIFiveSextic.f a else PaperIFiveSextic.g a

private theorem residualE0Coordinate_clear (j : Fin 2) (a : PaperIFiveSextic.F) (ha : a ≠ 0) :
    residualE0Coordinate j a * a^2 = e0Numerator j a := by
  by_cases h : j = 0
  · simp only [residualE0Coordinate, e0Numerator, ite_eq_left h, PaperIFiveSextic.f]
    calc
      _ = a^6 + a*(a*a⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ha, mul_one]
  · simp only [residualE0Coordinate, e0Numerator, ite_eq_right h, PaperIFiveSextic.g]
    calc
      _ = 89*a^5+(a*a⁻¹)^2 := by ring
      _ = _ := by rw [mul_inv_cancel₀ ha, one_pow]

private theorem residualE0Coordinate_eq_of_cross
    (j : Fin 2) {a b : PaperIFiveSextic.F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : e0Numerator j a * b^2 = e0Numerator j b * a^2) :
    residualE0Coordinate j a = residualE0Coordinate j b := by
  have ua : IsUnit a := isUnit_iff_ne_zero.mpr ha
  have ub : IsUnit b := isUnit_iff_ne_zero.mpr hb
  apply ((ua.pow 2).mul (ub.pow 2)).mul_right_cancel
  calc
    _ = (residualE0Coordinate j a * a^2) * b^2 := by ring
    _ = e0Numerator j a * b^2 :=
      congrArg (fun x : PaperIFiveSextic.F => x*b^2) (residualE0Coordinate_clear j a ha)
    _ = e0Numerator j b * a^2 := hc
    _ = (residualE0Coordinate j b * b^2) * a^2 :=
      congrArg (fun x : PaperIFiveSextic.F => x*a^2) (residualE0Coordinate_clear j b hb).symm
    _ = _ := by ring

namespace ActualE0FiveLiftRoster

variable {R K : Type*} [CommRing R] [Field K] {red : R →+* PaperIFiveSextic.F}
  (d : ActualE0FiveLiftRoster R red) (inc : R →+* K) (hinj : Function.Injective inc)

private theorem residual_nonzero_left (i : ActualE0PairIndex) :
    PaperIFiveSextic.left i ≠ 0 :=
  PaperIFiveSextic.nonzero20 (false,i)

/-- Different original pair labels have different field-valued ring reads on the actual affine
image, using the authentic ten-images certificate. -/
theorem ten_affineImage_reads_injective :
    Function.Injective (fun i : ActualE0PairIndex =>
      actualAffineImageParamRead K (inc (d.left i)) (d.left_unit inc hinj i)) := by
  intro i k he
  have hcross (j : Fin 2) :
      e0Numerator j (PaperIFiveSextic.left i) * (PaperIFiveSextic.left k)^2 =
      e0Numerator j (PaperIFiveSextic.left k) * (PaperIFiveSextic.left i)^2 := by
    have hK := e0Clear_pair (inc (d.left i)) (inc (d.left k))
      (d.left_unit inc hinj i) (d.left_unit inc hinj k) he j
    have hR : e0Numerator j (d.left i) * (d.left k)^2 =
        e0Numerator j (d.left k) * (d.left i)^2 := by
      apply hinj
      simpa only [map_mul, map_pow, e0Numerator_map] using hK
    have hF := congrArg red hR
    simpa only [map_mul, map_pow, e0Numerator_map, d.left_residue] using hF
  apply PaperIFiveSextic.ten_images
  exact Prod.ext
    (residualE0Coordinate_eq_of_cross 0 (residual_nonzero_left i) (residual_nonzero_left k) (hcross 0))
    (residualE0Coordinate_eq_of_cross 1 (residual_nonzero_left i) (residual_nonzero_left k) (hcross 1))

/-- The actual affine scheme point, not a branch parameter or its value
under a replacement normalization map. -/
def affineImagePoint (i : ActualE0PairIndex) : PrimeSpectrum (AffineImageRing K) :=
  ⟨RingHom.ker (actualAffineImageParamRead K (inc (d.left i)) (d.left_unit inc hinj i)),
    RingHom.ker_isPrime _⟩

theorem affineImagePoint_asIdeal (i : ActualE0PairIndex) :
    (d.affineImagePoint inc hinj i).asIdeal =
      RingHom.ker (actualAffineImageParamRead K (inc (d.left i)) (d.left_unit inc hinj i)) := rfl

/-- The ten original (paired) images are distinct even as actual underlying
prime points, because their K-valued evaluations fix the same K scalars. -/
theorem ten_affineImage_points_injective :
    Function.Injective (d.affineImagePoint inc hinj) := by
  intro i k h
  let u := d.left_unit inc hinj i
  let v := d.left_unit inc hinj k
  let e : AffineImageRing K →+* K := actualAffineImageParamRead K (inc (d.left i)) u
  let f : AffineImageRing K →+* K := actualAffineImageParamRead K (inc (d.left k)) v
  have hker : RingHom.ker e = RingHom.ker f :=
    congrArg (fun p : PrimeSpectrum (AffineImageRing K) => p.asIdeal) h
  apply d.ten_affineImage_reads_injective inc hinj
  change e = f
  apply RingHom.ext
  intro x
  let z : AffineImageRing K := x-algebraMap K (AffineImageRing K) (e x)
  have hz : z ∈ RingHom.ker e := by
    apply RingHom.mem_ker.mpr
    change e (x-algebraMap K (AffineImageRing K) (e x)) = 0
    rw [map_sub]
    have hc : e (algebraMap K (AffineImageRing K) (e x)) = e x :=
      actualAffineImageParamRead_scalar K (inc (d.left i)) u (e x)
    rw [hc, sub_self]
  have hz' : z ∈ RingHom.ker f := hker ▸ hz
  have hf := RingHom.mem_ker.mp hz'
  change f (x-algebraMap K (AffineImageRing K) (e x)) = 0 at hf
  have hc : f (algebraMap K (AffineImageRing K) (e x)) = e x :=
    actualAffineImageParamRead_scalar K (inc (d.left k)) v (e x)
  rw [map_sub, hc] at hf
  exact (sub_eq_zero.mp hf).symm

end ActualE0FiveLiftRoster
end EPIPaperISexticProj
