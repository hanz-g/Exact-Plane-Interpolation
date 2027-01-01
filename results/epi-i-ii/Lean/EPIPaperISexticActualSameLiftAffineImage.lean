import EPIPaperISexticAffineImageSpec
import EPIPaperISexticActualAChartPointParamReadback
import PaperISexticSameLift

/-! Original E0 reciprocal-quartic pair, on the actual prime affine image. This is a
scheme-point statement on Y₀, not an identification with the global Q or a statement about B or
the branch stalks. -/
noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type*) [Field K]

/-- Restrict the actual source evaluation to the existing prime affine
image through its actual inclusion into the normalization A chart. -/
def actualAffineImageParamRead (a : K) (u : IsUnit a) : AffineImageRing K →+* K :=
  (paramAtA (RingHom.id K) u).comp (actualImageFactorRing K)

private theorem actualAffineImageParamRead_comp_mk (a : K) (u : IsUnit a) :
    (actualAffineImageParamRead K a u).comp (Ideal.Quotient.mk (affineImageIdeal K)) =
      ((actualAChartPointAt K a u).comp (affinePlaneMap K)).toRingHom := by
  apply RingHom.ext
  intro p
  exact congrArg (paramAtA (RingHom.id K) u) (RingHom.congr_fun (actualImageFactorRing_comp K) p)

private theorem actualAffineImageParamRead_BA (a : K) (u : IsUnit a) :
    actualAffineImageParamRead K a u
      (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (0 : Fin 2))) * a^2 =
      a^6 + a := by
  have hh := RingHom.congr_fun (actualAffineImageParamRead_comp_mk K a u)
    (MvPolynomial.X (0 : Fin 2))
  change actualAffineImageParamRead K a u
      (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (0 : Fin 2))) =
    paramAtA (RingHom.id K) u (affinePlaneMap K (MvPolynomial.X (0 : Fin 2))) at hh
  have hp : affinePlaneMap K (MvPolynomial.X (0 : Fin 2)) = ratioBA K := by
    change chartPullback K ((planeWrite K) (MvPolynomial.X (0 : Fin 2))) = ratioBA K
    rw [planeWrite, MvPolynomial.aeval_X]
    exact chartPullback_Y1 K
  rw [hh,hp]
  have hm := away_ratio_mul (grade K) (paramPolynomial (RingHom.id K) a)
    (unitA (RingHom.id K) u) (a := formB K) (formA_grade K)
    (by simpa only [one_nsmul] using formB_grade K)
  change paramAtA (RingHom.id K) u (ratioBA K) * paramPolynomial (RingHom.id K) a (formA K) =
    paramPolynomial (RingHom.id K) a (formB K) at hm
  rw [param_A,param_B] at hm
  exact hm

private theorem actualAffineImageParamRead_CA (a : K) (u : IsUnit a) :
    actualAffineImageParamRead K a u
      (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (1 : Fin 2))) * a^2 =
      89*a^5 + 1 := by
  have hh := RingHom.congr_fun (actualAffineImageParamRead_comp_mk K a u)
    (MvPolynomial.X (1 : Fin 2))
  change actualAffineImageParamRead K a u
      (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X (1 : Fin 2))) =
    paramAtA (RingHom.id K) u (affinePlaneMap K (MvPolynomial.X (1 : Fin 2))) at hh
  have hp : affinePlaneMap K (MvPolynomial.X (1 : Fin 2)) = ratioCA K := by
    change chartPullback K ((planeWrite K) (MvPolynomial.X (1 : Fin 2))) = ratioCA K
    rw [planeWrite, MvPolynomial.aeval_X]
    exact chartPullback_Y2 K
  rw [hh,hp]
  have hm := away_ratio_mul (grade K) (paramPolynomial (RingHom.id K) a)
    (unitA (RingHom.id K) u) (a := formC K) (formA_grade K)
    (by simpa only [one_nsmul] using formC_grade K)
  change paramAtA (RingHom.id K) u (ratioCA K) * paramPolynomial (RingHom.id K) a (formA K) =
    paramPolynomial (RingHom.id K) a (formC K) at hm
  rw [param_A,param_C] at hm
  exact hm

private theorem cancel_original_two_square_denominators {a b p q n m : K}
    (u : IsUnit a) (v : IsUnit b) (hL : p * a^2 = n) (hR : q * b^2 = m)
    (hc : n * b^2 = m * a^2) : p = q := by
  apply ((u.pow 2).mul (v.pow 2)).mul_right_cancel
  calc
    p * (a^2*b^2) = (p*a^2)*b^2 := (mul_assoc _ _ _).symm
    _ = n*b^2 := congrArg (fun x : K => x*b^2) hL
    _ = m*a^2 := hc
    _ = (q*b^2)*a^2 := congrArg (fun x : K => x*a^2) hR.symm
    _ = q*(a^2*b^2) := by rw [mul_assoc, mul_comm (b^2) (a^2)]

/-- Both original homogeneous matching equations descend to equality of the
actual affine image evaluations, not only their underlying image points. -/
theorem actualSameLiftAffineImage_read_eq (a ρ : K) (u : IsUnit a) (v : IsUnit (ρ*a))
    (ha : a^5 * PaperISexticLift.U ρ = 1) (hρ : PaperISexticLift.quartic ρ = 0) :
    actualAffineImageParamRead K a u = actualAffineImageParamRead K (ρ*a) v := by
  have hp := PaperISexticLift.originalPair a ρ ha hρ
  have hX (j : Fin 2) :
      actualAffineImageParamRead K a u (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j)) =
      actualAffineImageParamRead K (ρ*a) v (Ideal.Quotient.mk (affineImageIdeal K) (MvPolynomial.X j)) := by
    rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) j) with rfl | rfl
    · exact cancel_original_two_square_denominators K u v
        (actualAffineImageParamRead_BA K a u) (actualAffineImageParamRead_BA K (ρ*a) v) hp.1
    · exact cancel_original_two_square_denominators K u v
        (actualAffineImageParamRead_CA K a u) (actualAffineImageParamRead_CA K (ρ*a) v) hp.2
  let f := (actualAChartPointAt K a u).comp (affinePlaneMap K)
  let g := (actualAChartPointAt K (ρ*a) v).comp (affinePlaneMap K)
  have hpol : f = g := by
    apply MvPolynomial.algHom_ext
    intro j
    exact (RingHom.congr_fun (actualAffineImageParamRead_comp_mk K a u) (MvPolynomial.X j)).symm.trans
      ((hX j).trans (RingHom.congr_fun (actualAffineImageParamRead_comp_mk K (ρ*a) v) (MvPolynomial.X j)))
  apply RingHom.ext
  intro y
  have hs : Function.Surjective (Ideal.Quotient.mk (affineImageIdeal K)) := Ideal.Quotient.mk_surjective
  obtain ⟨p,rfl⟩ := hs y
  exact (RingHom.congr_fun (actualAffineImageParamRead_comp_mk K a u) p).trans
    ((DFunLike.congr_fun hpol p).trans
      (RingHom.congr_fun (actualAffineImageParamRead_comp_mk K (ρ*a) v) p).symm)

theorem actualAffineImageParamRead_Spec_factor (a : K) (u : IsUnit a) :
    Spec.map (CommRingCat.ofHom (actualAffineImageParamRead K a u)) =
      Spec.map (CommRingCat.ofHom (paramAtA (RingHom.id K) u)) ≫
        Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) :=
  Spec.map_comp (CommRingCat.ofHom (actualImageFactorRing K))
    (CommRingCat.ofHom (paramAtA (RingHom.id K) u))

theorem actualSameLiftAffineImage_Spec_eq (a ρ : K) (u : IsUnit a) (v : IsUnit (ρ*a))
    (ha : a^5 * PaperISexticLift.U ρ = 1) (hρ : PaperISexticLift.quartic ρ = 0) :
    Spec.map (CommRingCat.ofHom (paramAtA (RingHom.id K) u)) ≫
        Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) =
      Spec.map (CommRingCat.ofHom (paramAtA (RingHom.id K) v)) ≫
        Spec.map (CommRingCat.ofHom (actualImageFactorRing K)) :=
  (actualAffineImageParamRead_Spec_factor K a u).symm.trans
    ((congrArg (fun f : AffineImageRing K →+* K => Spec.map (CommRingCat.ofHom f))
      (actualSameLiftAffineImage_read_eq K a ρ u v ha hρ)).trans
      (actualAffineImageParamRead_Spec_factor K (ρ*a) v))

end EPIPaperISexticProj
