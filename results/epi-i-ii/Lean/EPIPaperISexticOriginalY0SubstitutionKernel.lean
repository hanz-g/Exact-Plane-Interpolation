import EPIPaperISexticActualChart

/-! The real target Y₀-chart pulls back the homogeneous numerator by
the literal binary sextic substitution. No putative quotient is used. -/
noncomputable section

namespace EPIPaperISexticProj
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K]

def literalSexticSubstitution : MvPolynomial (Fin 3) K →+* Poly K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (forms K)

theorem literalSexticSubstitution_Y (i : Fin 3) :
    literalSexticSubstitution K (planeY K i) = forms K i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem literalSexticSubstitution_homogeneous (n : ℕ)
    (p : MvPolynomial (Fin 3) K) (hp : p ∈ planeGrade K n) :
    literalSexticSubstitution K p ∈ grade K (6*n) := by
  change MvPolynomial.IsHomogeneous p n at hp
  exact hp.eval₂ MvPolynomial.C (forms K)
    (fun c => MvPolynomial.isHomogeneous_C (Fin 2) c) (forms_grade K)

abbrev OrdA (K : Type u) [Field K] := Localization.Away (formA K)

private abbrev j : Poly K →+* OrdA K := algebraMap (Poly K) (OrdA K)
private abbrev v : SrcA K →+* OrdA K := algebraMap (SrcA K) (OrdA K)
private abbrev c : K →+* OrdA K := (j K).comp MvPolynomial.C

private theorem v_coeff :
    (v K).comp (algebraMap K (SrcA K)) = c K := by
  apply RingHom.ext
  intro x
  change (algebraMap K (SrcA K) x).val = j K (MvPolynomial.C x)
  calc
    (algebraMap K (SrcA K) x).val = algebraMap K (OrdA K) x :=
      HomogeneousLocalization.val_algebraMap (grade K) (Submonoid.powers (formA K)) x
    _ = j K (algebraMap K (Poly K) x) :=
      IsScalarTower.algebraMap_apply K (Poly K) (OrdA K) x
    _ = j K (MvPolynomial.C x) := by rw [MvPolynomial.algebraMap_eq]

private theorem ordinaryFraction_mul_den (s : Poly K) (hs : s ∈ grade K 6) :
    (v K) (Away.mk (grade K) (formA_grade K) 1 s
      (by simpa only [one_nsmul] using hs)) * (j K (formA K)) = j K s := by
  rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk'_apply]
  have h := IsLocalization.mk'_spec (OrdA K) s
    (⟨formA K ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (formA K))
  simpa only [pow_one] using h

private theorem ordinaryCoords (i : Fin 3) :
    j K (forms K i) = j K (formA K) * v K (chartCoordinates K i) := by
  rcases ((show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i) with rfl | rfl | rfl
  · change j K (formA K) = j K (formA K) * v K 1
    rw [map_one, mul_one]
  · change j K (formB K) = j K (formA K) * v K (ratioBA K)
    rw [mul_comm]
    exact (ordinaryFraction_mul_den K (formB K) (formB_grade K)).symm
  · change j K (formC K) = j K (formA K) * v K (ratioCA K)
    rw [mul_comm]
    exact (ordinaryFraction_mul_den K (formC K) (formC_grade K)).symm

private theorem ordinaryScaling (n : ℕ) (p : MvPolynomial (Fin 3) K)
    (hp : p ∈ planeGrade K n) :
    j K (literalSexticSubstitution K p) =
      (j K (formA K))^n * v K (chartPolynomial K p) := by
  change MvPolynomial.IsHomogeneous p n at hp
  have hm := (hp.map (c K)).eval_smul (j K (formA K))
    (fun i => v K (chartCoordinates K i))
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map] at hm
  have he :
      (j K (formA K) • (fun i : Fin 3 => v K (chartCoordinates K i))) =
        (fun i : Fin 3 => j K (forms K i)) := by
    funext i
    exact (ordinaryCoords K i).symm
  rw [he] at hm
  change j K (MvPolynomial.eval₂Hom MvPolynomial.C (forms K) p) =
    j K (formA K)^n *
      v K (MvPolynomial.eval₂Hom (algebraMap K (SrcA K)) (chartCoordinates K) p)
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom, v_coeff]
  exact hm

theorem chartPullback_Y0_clear_numerator (n : ℕ) (p : MvPolynomial (Fin 3) K)
    (hp : p ∈ planeGrade K (n • 1)) :
    algebraMap (SrcA K) (OrdA K)
        (chartPullback K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp)) *
      (algebraMap (Poly K) (OrdA K) (formA K))^n =
      algebraMap (Poly K) (OrdA K) (literalSexticSubstitution K p) := by
  have hu : (targetDenom K).unit = 1 := by
    apply Units.ext
    have hh : chartPolynomial K (planeY K 0) = 1 := by
      rw [chartPolynomial_Y]
      rfl
    exact (IsUnit.unit_spec (targetDenom K)).trans hh
  change v K (Away.lift (planeGrade K) (chartPolynomial K) (targetDenom K)
      (Away.mk (planeGrade K) (planeY_grade K 0) n p hp)) * (j K (formA K))^n = _
  rw [Away.lift_mk, hu, one_pow, inv_one]
  change v K (chartPolynomial K p * 1) * (j K (formA K))^n = _
  rw [mul_one, mul_comm]
  have hdeg : n • (1 : ℕ) = n :=
    (Nat.nsmul_eq_mul n 1).trans (Nat.mul_one n)
  have hp' : p ∈ planeGrade K n := by simpa only [hdeg] using hp
  exact (ordinaryScaling K n p hp').symm

private theorem formA_nonzero : formA K ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (0 : Fin 2)))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero (R := K) (1 : Fin 2)))

private theorem ordinaryInjective : Function.Injective (j K) := by
  intro x y he
  apply sub_eq_zero.mp
  have hz : j K (x-y) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨m, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (formA K)) (OrdA K) (x-y)).mp hz
  obtain ⟨d, hd⟩ := m.property
  have hn : (m : Poly K) ≠ 0 := hd ▸ pow_ne_zero d (formA_nonzero K)
  exact (mul_eq_zero.mp hm).resolve_left hn

theorem chartPullback_Y0_eq_zero_iff (n : ℕ) (p : MvPolynomial (Fin 3) K)
    (hp : p ∈ planeGrade K (n • 1)) :
    chartPullback K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp) = 0 ↔
      literalSexticSubstitution K p = 0 := by
  let z : SrcA K := chartPullback K (Away.mk (planeGrade K) (planeY_grade K 0) n p hp)
  have h : v K z * (j K (formA K))^n = j K (literalSexticSubstitution K p) :=
    chartPullback_Y0_clear_numerator K n p hp
  have u : IsUnit (j K (formA K)) := by
    exact IsLocalization.map_units (OrdA K)
      (⟨formA K, ⟨1, pow_one _⟩⟩ : Submonoid.powers (formA K))
  change z = 0 ↔ literalSexticSubstitution K p = 0
  constructor
  · intro hz
    rw [hz, map_zero, zero_mul] at h
    exact ordinaryInjective K (h.symm.trans (map_zero _).symm)
  · intro hp0
    rw [hp0, map_zero] at h
    exact (show Function.Injective (v K) from val_injective _)
      (((u.pow n).mul_left_eq_zero.mp h).trans (map_zero _).symm)

end EPIPaperISexticProj
