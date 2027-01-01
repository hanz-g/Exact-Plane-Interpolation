import EPIPaperISexticOriginalCobleActualSexticArbitraryPlaneFraction
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-! On each of the three literal normalization charts, the pullback of a homogeneous plane
fraction p/Yᵢⁿ has numerator p(Φ) and denominator Φᵢⁿ. The scalar homogeneity argument uses the
actual original substitution and the native ring maps. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj HomogeneousLocalization
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

theorem original_coble_literalPolynomial_clears_homogeneous_denominator
    (i : Fin 3) (n : ℕ) (p : planeGrade K n) :
    let L := Localization.Away (forms K i)
    let m : Poly K →+* L := algebraMap _ _
    let f : FormChart K i →+* L := algebraMap _ _
    f (literalPolynomial K i p.val) * (m (forms K i))^n = m (literalSexticSubstitution K p.val) := by
  let L := Localization.Away (forms K i)
  let m : Poly K →+* L := algebraMap _ _
  let f : FormChart K i →+* L := algebraMap _ _
  let c : K →+* L := algebraMap _ _
  let q : Fin 3 → L := fun j => f (formRatio K i j)
  let u : L := m (forms K i)
  let d : Submonoid.powers (forms K i) := ⟨forms K i,⟨1,pow_one _⟩⟩
  have hCoe : f.comp (algebraMap K (FormChart K i)) = c :=
    RingHom.ext (HomogeneousLocalization.val_algebraMap (grade K) (Submonoid.powers (forms K i)))
  have hC : m.comp MvPolynomial.C = c := by
    apply RingHom.ext
    intro a
    exact (IsScalarTower.algebraMap_apply K (Poly K) L a).symm
  have hq : u • q = fun j : Fin 3 => m (forms K j) := by
    funext j
    have he : q j = Localization.mk (forms K j) d := by
      change (formRatio K i j).val = _
      rw [formRatio,Away.val_mk]
      exact congrArg (fun b : Submonoid.powers (forms K i) => Localization.mk (forms K j) b)
        (Subtype.ext (pow_one _))
    change u * q j = m (forms K j)
    rw [he,Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec' L (forms K j) d
  have hp : p.val.IsHomogeneous n := p.property
  have hS : (MvPolynomial.map c p.val).IsHomogeneous n := hp.map c
  have hx : f (literalPolynomial K i p.val) = MvPolynomial.eval q (MvPolynomial.map c p.val) := by
    change f (MvPolynomial.eval₂Hom (algebraMap K (FormChart K i)) (formRatio K i) p.val) = _
    exact (MvPolynomial.map_eval₂Hom (algebraMap K (FormChart K i)) (formRatio K i) f p.val).trans
      ((congrArg (fun b => p.val.eval₂ b q) hCoe).trans (MvPolynomial.eval₂_eq_eval_map c q p.val))
  have hy : m (literalSexticSubstitution K p.val) =
      MvPolynomial.eval (u • q) (MvPolynomial.map c p.val) := by
    change m (MvPolynomial.eval₂Hom MvPolynomial.C (forms K) p.val) = _
    exact (MvPolynomial.map_eval₂Hom MvPolynomial.C (forms K) m p.val).trans
      ((congrArg₂ (fun b g => p.val.eval₂ b g) hC hq.symm).trans
        (MvPolynomial.eval₂_eq_eval_map c (u • q) p.val))
  exact ((congrArg (fun a : L => a*u^n) hx).trans
    ((mul_comm _ _).trans (hS.eval_smul u q).symm)).trans hy.symm

theorem original_coble_actual_homogeneous_fraction_in_all_three_charts
    (i : Fin 3) (n : ℕ) (p : planeGrade K n)
    (hp : p.val ∈ planeGrade K (n • (1 : ℕ)))
    (hΦ : literalSexticSubstitution K p.val ∈ grade K (n • (6 : ℕ))) :
    literalPullback K i (Away.mk (planeGrade K) (planeY_grade K i) n p.val hp) =
      Away.mk (grade K) (forms_grade K i) n (literalSexticSubstitution K p.val) hΦ := by
  let j := literalPolynomial K i
  have hu : (literalUnit K i).unit = (1 : (FormChart K i)ˣ) :=
    Units.ext ((literalUnit K i).unit_spec.trans (literalPolynomial_Y_self K i))
  change Away.lift (planeGrade K) j (literalUnit K i)
      (Away.mk (planeGrade K) (planeY_grade K i) n p.val hp) = _
  rw [Away.lift_mk,hu,one_pow,inv_one]
  change j p.val * (1 : FormChart K i) = _
  rw [mul_one]
  apply val_injective (Submonoid.powers (forms K i))
  rw [Away.val_mk]
  let L := Localization.Away (forms K i)
  rw [Localization.mk_eq_mk']
  refine (IsLocalization.eq_mk'_iff_mul_eq (S := L)).mpr ?_
  change (j p.val).val * algebraMap (Poly K) L ((forms K i)^n) =
    algebraMap (Poly K) L (literalSexticSubstitution K p.val)
  rw [map_pow]
  exact original_coble_literalPolynomial_clears_homogeneous_denominator K i n p

end EPIPaperISexticProj.E0AlgebraicSpecialization
