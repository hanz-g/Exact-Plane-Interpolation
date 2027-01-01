import EPIPaperICobleStandardBinaryProjPolynomialChart
import EPIPaperICobleStandardBinaryProjCoefficient

/-! Equality of genuine standard-binary chart maps, from a single
affine ratio and the actual structural coefficient arrow. This uses
all sections, not equality only on geometric points. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K A : Type u) [CommRing K] [CommRing A]

theorem standardBinaryChart_ringHom_ext (i : Fin 2)
    (f g : standardBinaryChartRing K i →+* A)
    (hc : ∀ k : K, f (algebraMap K (standardBinaryChartRing K i) k) =
      g (algebraMap K (standardBinaryChartRing K i) k))
    (hX : f (TauCeti.MvPolynomial.awayXRatio i i.rev) =
      g (TauCeti.MvPolynomial.awayXRatio i i.rev)) :
    f = g := by
  let F := standardBinaryHomogenizeChart K i
  have e : f.comp F = g.comp F := by
    apply Polynomial.ringHom_ext
    · intro k
      have h : F (Polynomial.C k) = algebraMap K (standardBinaryChartRing K i) k :=
        Polynomial.eval₂_C _ _
      exact (congrArg f h).trans ((hc k).trans (congrArg g h).symm)
    · have h : F Polynomial.X = TauCeti.MvPolynomial.awayXRatio i i.rev :=
        Polynomial.eval₂_X _ _
      exact (congrArg f h).trans (hX.trans (congrArg g h).symm)
  ext x
  obtain ⟨p,hp⟩ := (standardBinaryHomogenize_leftInverse K i).surjective x
  exact (congrArg f hp).symm.trans ((RingHom.congr_fun e p).trans (congrArg g hp))

theorem standardBinaryChart_Spec_morphism_ext (i : Fin 2)
    (f g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (standardBinaryChartRing K i)))
    (hc : (f ≫ standardBinaryChartArrow K i) ≫ standardBinaryProjection K =
      (g ≫ standardBinaryChartArrow K i) ≫ standardBinaryProjection K)
    (hX : (Spec.preimage f) (TauCeti.MvPolynomial.awayXRatio i i.rev) =
      (Spec.preimage g) (TauCeti.MvPolynomial.awayXRatio i i.rev)) :
    f = g := by
  let j := standardBinaryChartArrow K i
  let B := CommRingCat.of (standardBinaryChartRing K i)
  let k : CommRingCat.of K ⟶ B := CommRingCat.ofHom (algebraMap K (standardBinaryChartRing K i))
  have hj : j ≫ standardBinaryProjection K = Spec.map k := standardBinaryChartArrow_over K i
  have he : f ≫ Spec.map k = g ≫ Spec.map k :=
    (congrArg (fun h => f ≫ h) hj).symm.trans
      ((Category.assoc _ _ _).symm.trans (hc.trans ((Category.assoc _ _ _).trans
        (congrArg (fun h => g ≫ h) hj))))
  have hk : k ≫ Spec.preimage f = k ≫ Spec.preimage g := by
    simpa only [Spec.preimage_comp,Spec.preimage_map] using congrArg Spec.preimage he
  apply Spec.preimage_injective
  apply CommRingCat.hom_ext
  exact standardBinaryChart_ringHom_ext K A i (Spec.preimage f).hom (Spec.preimage g).hom
    (fun a => ConcreteCategory.congr_hom hk a) hX

end EPIPaperI.CobleSecondBlowupChart
