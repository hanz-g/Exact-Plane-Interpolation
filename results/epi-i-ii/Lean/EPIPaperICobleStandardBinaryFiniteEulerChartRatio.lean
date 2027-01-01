import EPIPaperICobleStandardBinaryEulerChangeIso
import EPIPaperICobleStandardBinaryScalarProjection
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! Exact finite Euler coefficient under the already chosen standard
binary Euler map and actual scalar projection: (X0+δ X1)/X1=X0/X1+δ
on the original second affine axis. This is only a coefficient
calculation on the existing schemes, not a construction of W→P¹. -/
noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace
open scoped AlgebraicGeometry
set_option autoImplicit false

namespace EPIPaperI.CobleSecondBlowupChart
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem chart_fraction_under_graded_map
    {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (F : 𝒜 →+*ᵍ ℬ)
    (hF : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map F)
    {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 ((1 : ℕ) • (1 : ℕ)))
    {f' g' : B} (he₀ : F f = f') (he₁ : F g = g')
    (hf' : f' ∈ ℬ 1) (hg' : g' ∈ ℬ ((1 : ℕ) • (1 : ℕ)))
    (h : Proj.basicOpen ℬ f' ≤ Proj.map F hF ⁻¹ᵁ Proj.basicOpen 𝒜 f) :
    (Proj.map F hF).appLE (Proj.basicOpen 𝒜 f) (Proj.basicOpen ℬ f') h
      (Proj.awayToSection 𝒜 f (Away.mk 𝒜 hf 1 g hg)) =
    Proj.awayToSection ℬ f' (Away.mk ℬ hf' 1 g' hg') := by
  subst f'
  subst g'
  exact (ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE F hF hf)
    (Away.mk 𝒜 hf 1 g hg)).trans
      (congrArg (Proj.awayToSection ℬ (F f)).hom (Away.map_mk F f hf 1 g hg))

variable (K D : Type u) [Field K] [CommRing D] [Algebra K D]
private abbrev G (R : Type u) [CommRing R] := MvPolynomial.homogeneousSubmodule (Fin 2) R
private abbrev X (R : Type u) [CommRing R] (i : Fin 2) : MvPolynomial (Fin 2) R := MvPolynomial.X i
private abbrev U (R : Type u) [CommRing R] (i : Fin 2) := Proj.basicOpen (G R) (X R i)
private theorem hX (R : Type u) [CommRing R] (i : Fin 2) : X R i ∈ G R 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X R i)

theorem actual_standardBinaryScalarProjection_chart01 (h : U D 0 ≤ standardBinaryScalarProjection K D ⁻¹ᵁ U K 0) :
    (standardBinaryScalarProjection K D).appLE (U K 0) (U D 0) h
      (Proj.awayToSection (G K) (X K 0) (TauCeti.MvPolynomial.awayXRatio (R := K) 0 1)) =
    Proj.awayToSection (G D) (X D 0) (TauCeti.MvPolynomial.awayXRatio (R := D) 0 1) := by
  let F := standardBinaryScalarGradedMap K D
  change (Proj.map F _).appLE (U K 0) (U D 0) h _ = _
  exact chart_fraction_under_graded_map F _ (hX K 0) (by simpa only [one_nsmul] using hX K 1)
    (MvPolynomial.map_X _ _) (MvPolynomial.map_X _ _) (hX D 0) (by simpa only [one_nsmul] using hX D 1) h

variable (δ : D)
private abbrev N := X D 0 + MvPolynomial.C δ * X D 1
private theorem nHomogeneous : (N D δ).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X D 0).add (MvPolynomial.isHomogeneous_C_mul_X δ 1)

private theorem actualEuler_map_X0 : standardBinaryEulerGraded D δ (X D 0) = X D 1 := by
  let c : Fin 2 → MvPolynomial (Fin 2) D := fun i => if i = 0 then X D 1 else N D δ
  change MvPolynomial.aeval c (X D 0) = X D 1
  exact (MvPolynomial.aeval_X (R := D) c 0).trans (ite_eq_left rfl)

private theorem actualEuler_map_X1 : standardBinaryEulerGraded D δ (X D 1) = N D δ := by
  let c : Fin 2 → MvPolynomial (Fin 2) D := fun i => if i = 0 then X D 1 else N D δ
  change MvPolynomial.aeval c (X D 1) = N D δ
  exact (MvPolynomial.aeval_X (R := D) c 1).trans (ite_eq_right (by decide))

private theorem actualEuler_finite_away :
    Away.mk (G D) (hX D 1) 1 (N D δ)
        (by simpa only [one_nsmul] using (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (nHomogeneous D δ)) =
      TauCeti.MvPolynomial.awayXRatio (R := D) 1 0 + algebraMap D (standardBinaryChartRing D 1) δ := by
  have hh := (nHomogeneous D δ).aeval_awayXRatio (1 : Fin 2)
  refine hh.symm.trans ?_
  simp only [N, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    TauCeti.MvPolynomial.awayXRatio_self, mul_one]

theorem actual_standardBinaryEulerChangeIso_chart01
    (h : U D 1 ≤ (standardBinaryEulerChangeIso D δ).hom ⁻¹ᵁ U D 0) :
    (standardBinaryEulerChangeIso D δ).hom.appLE (U D 0) (U D 1) h
      (Proj.awayToSection (G D) (X D 0) (TauCeti.MvPolynomial.awayXRatio (R := D) 0 1)) =
    Proj.awayToSection (G D) (X D 1)
      (TauCeti.MvPolynomial.awayXRatio (R := D) 1 0 + algebraMap D (standardBinaryChartRing D 1) δ) := by
  let F := standardBinaryEulerGraded D δ
  change (Proj.map F _).appLE (U D 0) (U D 1) h _ = _
  exact (chart_fraction_under_graded_map F _ (hX D 0) (by simpa only [one_nsmul] using hX D 1)
    (actualEuler_map_X0 D δ) (actualEuler_map_X1 D δ) (hX D 1)
    (by simpa only [one_nsmul] using (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (nHomogeneous D δ)) h).trans
    (congrArg (Proj.awayToSection (G D) (X D 1)).hom (actualEuler_finite_away D δ))

theorem actual_standardBinary_finite_Euler_scalar_chart01
    (h : U D 1 ≤ ((standardBinaryEulerChangeIso D δ).hom ≫ standardBinaryScalarProjection K D) ⁻¹ᵁ U K 0) :
    ((standardBinaryEulerChangeIso D δ).hom ≫ standardBinaryScalarProjection K D).appLE (U K 0) (U D 1) h
      (Proj.awayToSection (G K) (X K 0) (TauCeti.MvPolynomial.awayXRatio (R := K) 0 1)) =
    Proj.awayToSection (G D) (X D 1)
      (TauCeti.MvPolynomial.awayXRatio (R := D) 1 0 + algebraMap D (standardBinaryChartRing D 1) δ) := by
  let E := (standardBinaryEulerChangeIso D δ).hom
  let S := standardBinaryScalarProjection K D
  let a := Proj.awayToSection (G K) (X K 0) (TauCeti.MvPolynomial.awayXRatio (R := K) 0 1)
  let hS : U D 0 ≤ S ⁻¹ᵁ U K 0 := (standardBinaryScalarProjection_preimage_coordinate K D 0).ge
  let hE : U D 1 ≤ E ⁻¹ᵁ U D 0 := (standardBinaryEulerChangeIso_preimage D δ).1.ge
  have hC : E.appLE (U D 0) (U D 1) hE (S.appLE (U K 0) (U D 0) hS a) =
      (E ≫ S).appLE (U K 0) (U D 1) h a :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE E S (U K 0) (U D 0) (U D 1) hS hE) a
  exact hC.symm.trans
    ((congrArg (E.appLE (U D 0) (U D 1) hE).hom (actual_standardBinaryScalarProjection_chart01 K D hS)).trans
      (actual_standardBinaryEulerChangeIso_chart01 D δ hE))

end EPIPaperI.CobleSecondBlowupChart
