import EPIPaperICriticalProjectiveX0WeightFrame

/-! The exact affine open used by original relative Rees geometry.
Promote the verified polynomial parameterization to an open immersion
with range D₊X₀, including over DVR/(t²). No substitute affine object. -/
namespace EPIPaperI.CriticalProperRelativeProjectiveX0Affine
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open EPIPaperI.CriticalProjectiveX0WeightFrame
open scoped AlgebraicGeometry

set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (R : Type u) [CommRing R]

abbrev NativeChart := Away (planeGrading R) (xZero R)
abbrev AffinePlane := Spec (CommRingCat.of (MvPolynomial (Fin 2) R))

private theorem dehom_full_normalized_eval (F : MvPolynomial (Fin 3) R) :
    xZeroDehom R (MvPolynomial.aeval
      (TauCeti.MvPolynomial.awayXRatio (R := R) (0 : Fin 3)) F) =
      TauCeti.dehomogenize (R := R) (0 : Fin 3) F :=
  DFunLike.congr_fun (RingHom.lift_comp_aeval_awayXRatio
    (TauCeti.dehomogenize (R := R) (0 : Fin 3)).toRingHom 0 (dehom_xZero R)) F

theorem xZeroDehom_coeff (r : R) :
    xZeroDehom R (algebraMap R (NativeChart R) r) = MvPolynomial.C r := by
  have he : MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := R) (0 : Fin 3))
      (MvPolynomial.C r) = algebraMap R (NativeChart R) r := MvPolynomial.aeval_C _ _
  exact (congrArg (xZeroDehom R) he.symm).trans
    ((dehom_full_normalized_eval R (MvPolynomial.C r)).trans
      ((TauCeti.dehomogenize (R := R) (0 : Fin 3)).commutes r))

def xZeroDehomAlg : NativeChart R →ₐ[R] MvPolynomial (Fin 2) R where
  toRingHom := xZeroDehom R
  commutes' := xZeroDehom_coeff R

def xZeroNormalize : MvPolynomial (Fin 2) R →ₐ[R] NativeChart R :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ TauCeti.MvPolynomial.awayXRatio (R := R) (0 : Fin 3) i.succ)

theorem xZeroDehom_xZeroNormalize :
    (xZeroDehomAlg R).comp (xZeroNormalize R) = AlgHom.id R (MvPolynomial (Fin 2) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  change xZeroDehom R (xZeroNormalize R (X i)) = X i
  rw [xZeroNormalize, MvPolynomial.aeval_X]
  have he : MvPolynomial.aeval (TauCeti.MvPolynomial.awayXRatio (R := R) (0 : Fin 3))
    (X i.succ : MvPolynomial (Fin 3) R) =
      TauCeti.MvPolynomial.awayXRatio (R := R) (0 : Fin 3) i.succ :=
    MvPolynomial.aeval_X (R := R) (S₁ := NativeChart R)
      (TauCeti.MvPolynomial.awayXRatio (R := R) (0 : Fin 3)) i.succ
  rw [← he, dehom_full_normalized_eval, TauCeti.dehomogenize_X, ← Fin.succAbove_zero_apply,
    Fin.insertNth_apply_succAbove]

theorem xZeroNormalize_surjective : Function.Surjective (xZeroNormalize R) := by
  intro f
  have hle : Algebra.adjoin R
      (Set.range (TauCeti.MvPolynomial.awayXRatio (R := R) (0 : Fin 3))) ≤
      (xZeroNormalize R).range := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun z ↦ ?_) j
    · rw [TauCeti.MvPolynomial.awayXRatio_self]
      exact (xZeroNormalize R).range.one_mem
    · exact ⟨X z, MvPolynomial.aeval_X _ _⟩
  apply hle
  rw [TauCeti.MvPolynomial.adjoin_range_awayXRatio]
  exact (show f ∈ (Set.univ : Set (NativeChart R)) from Set.mem_univ f)

theorem xZeroDehom_bijective : Function.Bijective (xZeroDehom R) := by
  have he (f : MvPolynomial (Fin 2) R) : xZeroDehom R (xZeroNormalize R f) = f :=
    DFunLike.congr_fun (xZeroDehom_xZeroNormalize R) f
  constructor
  · intro z w h
    obtain ⟨f, rfl⟩ := xZeroNormalize_surjective R z
    obtain ⟨g, rfl⟩ := xZeroNormalize_surjective R w
    rw [he, he] at h
    exact congrArg (xZeroNormalize R) h
  · intro f
    exact ⟨xZeroNormalize R f, he f⟩

def projectiveXZeroRingIso : CommRingCat.of (NativeChart R) ≅ CommRingCat.of (MvPolynomial (Fin 2) R) :=
  (RingEquiv.ofBijective (xZeroDehom R) (xZeroDehom_bijective R)).toCommRingCatIso

def projectiveXZeroAffineIso : AffinePlane R ≅ (XZeroOpen R).toScheme :=
  Scheme.Spec.mapIso (projectiveXZeroRingIso R).op ≪≫
    (Proj.basicOpenIsoSpec (planeGrading R) (xZero R) (xZero_degree R) Nat.zero_lt_one).symm

theorem projectiveXZeroAffineIso_hom_over_actual_plane :
    (projectiveXZeroAffineIso R).hom ≫ (XZeroOpen R).ι = xZeroParameterization R := by
  change (Spec.map (CommRingCat.ofHom (xZeroDehom R)) ≫
    (Proj.basicOpenIsoSpec (planeGrading R) (xZero R) (xZero_degree R) Nat.zero_lt_one).inv) ≫
    (XZeroOpen R).ι = _
  exact Category.assoc _ _ _

theorem xZeroParameterization_isOpenImmersion : IsOpenImmersion (xZeroParameterization R) := by
  rw [← projectiveXZeroAffineIso_hom_over_actual_plane]
  infer_instance

theorem xZeroParameterization_over_base :
    xZeroParameterization R ≫ Proj.toSpecCoeff (planeGrading R) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)) := by
  rw [xZeroParameterization, Category.assoc,
    Proj.awayι_toSpecCoeff (planeGrading R) (xZero_degree R) Nat.zero_lt_one, ← Spec.map_comp]
  exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of (MvPolynomial (Fin 2) R) =>
    Spec.map g) (CommRingCat.hom_ext (RingHom.ext (xZeroDehom_coeff R)))

end
end EPIPaperI.CriticalProperRelativeProjectiveX0Affine
