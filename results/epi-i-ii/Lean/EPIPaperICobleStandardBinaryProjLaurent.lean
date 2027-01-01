import EPIPaperICobleStandardBinaryProjProductRing
import EPIPaperICobleStandardBinaryProjPolynomialChart

/-! The same Laurent description realizes both projections of the *literal*
binary polynomial Proj intersection. This is the model-side counterpart
of the verified actual exceptional Laurent projections. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped Polynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

variable (D : Type u) [CommRing D]

abbrev standardBinaryLaurentRing := Localization.Away (Polynomial.X : D[X])

abbrev standardBinaryLaurentReverse : D[X] →+* standardBinaryLaurentRing D :=
  Polynomial.eval₂RingHom
    ((algebraMap (D[X]) (standardBinaryLaurentRing D)).comp Polynomial.C)
    (IsLocalization.Away.invSelf (Polynomial.X : D[X]))

private theorem standardBinaryProductLaurent_ring
    (e : standardBinaryChartRing D (0 : Fin 2) ≃+* D[X])
    (f : standardBinaryChartRing D (1 : Fin 2) ≃+* D[X])
    (he : ∀ c : D, e (algebraMap D (standardBinaryChartRing D 0) c) = Polynomial.C c)
    (hf : ∀ c : D, f (algebraMap D (standardBinaryChartRing D 1) c) = Polynomial.C c)
    (heX : e (TauCeti.MvPolynomial.awayXRatio (R := D) (0 : Fin 2) 1) = Polynomial.X)
    (hfX : f (TauCeti.MvPolynomial.awayXRatio (R := D) (1 : Fin 2) 0) = Polynomial.X) :
    ∃ k : standardBinaryProductRing D ≃+* standardBinaryLaurentRing D,
      k.toRingHom.comp (standardBinaryProductLeft D) =
        (algebraMap (D[X]) (standardBinaryLaurentRing D)).comp e.toRingHom ∧
      k.toRingHom.comp (standardBinaryProductRight D) =
        (standardBinaryLaurentReverse D).comp f.toRingHom := by
  let P := D[X]
  let T := standardBinaryLaurentRing D
  let C := standardBinaryProductRing D
  let B := standardBinaryChartRing D (0 : Fin 2)
  let B' := standardBinaryChartRing D (1 : Fin 2)
  let l : B →+* C := standardBinaryProductLeft D
  let r : B' →+* C := standardBinaryProductRight D
  let x : P := Polynomial.X
  let xL : B := TauCeti.MvPolynomial.awayXRatio (R := D) (0 : Fin 2) 1
  let xR : B' := TauCeti.MvPolynomial.awayXRatio (R := D) (1 : Fin 2) 0
  let a : P →+* T := algebraMap P T
  let b : P →+* T := standardBinaryLaurentReverse D
  let : Algebra B C := l.toAlgebra
  let : IsLocalization.Away xL C := standardBinaryProduct_isLocalization D
  have hS : (Submonoid.powers xL).map e.toMonoidHom = Submonoid.powers x :=
    (Submonoid.map_powers e.toMonoidHom xL).trans
      (congrArg (fun z : P => Submonoid.powers z) heX)
  let k : C ≃+* T := IsLocalization.ringEquivOfRingEquiv C T e hS
  have hL (z : B) : k (l z) = a (e z) :=
    IsLocalization.ringEquivOfRingEquiv_eq hS z
  have hR₁ (c : D) : f.symm (Polynomial.C c) = algebraMap D B' c :=
    (congrArg f.symm (hf c).symm).trans (f.symm_apply_apply _)
  let coeff : D →+* T := a.comp (Polynomial.C : D →+* P)
  let w : T := IsLocalization.Away.invSelf x
  have hBC (c : D) : b (Polynomial.C c) = a (Polynomial.C c) :=
    Polynomial.eval₂_C coeff w
  have hBX : b x = w := Polynomial.eval₂_X coeff w
  have hC (c : D) : k (r (f.symm (Polynomial.C c))) = b (Polynomial.C c) := by
    calc
      _ = k (r (algebraMap D B' c)) := congrArg (fun z : B' => k (r z)) (hR₁ c)
      _ = k (l (algebraMap D B c)) := congrArg k ((standardBinaryProductRight_coeff D c).trans
        (standardBinaryProductLeft_coeff D c).symm)
      _ = a (e (algebraMap D B c)) := hL _
      _ = a (Polynomial.C c) := congrArg a (he c)
      _ = b (Polynomial.C c) := (hBC c).symm
  have hInv : a x * k (r xR) = 1 := by
    have hLX : k (l xL) = a x := (hL xL).trans (congrArg a heX)
    calc
      _ = k (l xL) * k (r xR) := congrArg (fun z : T => z * k (r xR)) hLX.symm
      _ = k (l xL * r xR) := (map_mul k _ _).symm
      _ = k 1 := congrArg k (standardBinaryProduct_ratios_mul D)
      _ = 1 := map_one k
  have hX : k (r (f.symm x)) = b x := by
    have hW : a x * w = 1 := IsLocalization.Away.mul_invSelf x
    have hW' : k (r xR) = w := by
      calc
        _ = 1 * k (r xR) := (one_mul _).symm
        _ = (w * a x) * k (r xR) :=
          congrArg (fun z : T => z * k (r xR)) ((mul_comm w (a x)).trans hW).symm
        _ = w * (a x * k (r xR)) := mul_assoc _ _ _
        _ = w * 1 := congrArg (fun z : T => w * z) hInv
        _ = w := mul_one _
    have hFX : f.symm x = xR :=
      (congrArg f.symm hfX.symm).trans (f.symm_apply_apply _)
    exact (congrArg (fun z : B' => k (r z)) hFX).trans
      (hW'.trans hBX.symm)
  have hR : (k.toRingHom.comp r).comp f.symm.toRingHom = b := by
    apply Polynomial.ringHom_ext
    · exact hC
    · exact hX
  refine ⟨k, RingHom.ext hL, ?_⟩
  apply RingHom.ext
  intro z
  exact (congrArg (fun y : B' => k (r y)) (f.symm_apply_apply z)).symm.trans
    (RingHom.congr_fun hR (f z))

theorem standardBinaryProj_intersection_bothLaurentProjections
    (e : standardBinaryChartRing D (0 : Fin 2) ≃+* D[X])
    (f : standardBinaryChartRing D (1 : Fin 2) ≃+* D[X])
    (he : ∀ c : D, e (algebraMap D (standardBinaryChartRing D 0) c) = Polynomial.C c)
    (hf : ∀ c : D, f (algebraMap D (standardBinaryChartRing D 1) c) = Polynomial.C c)
    (heX : e (TauCeti.MvPolynomial.awayXRatio (R := D) (0 : Fin 2) 1) = Polynomial.X)
    (hfX : f (TauCeti.MvPolynomial.awayXRatio (R := D) (1 : Fin 2) 0) = Polynomial.X) :
    let P := D[X]
    let T := standardBinaryLaurentRing D
    ∃ k : Spec (CommRingCat.of T) ≅
      pullback (standardBinaryChartArrow D 0) (standardBinaryChartArrow D 1),
      k.hom ≫ pullback.fst (standardBinaryChartArrow D 0) (standardBinaryChartArrow D 1) =
        Spec.map (CommRingCat.ofHom (algebraMap P T)) ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ∧
      k.hom ≫ pullback.snd (standardBinaryChartArrow D 0) (standardBinaryChartArrow D 1) =
        Spec.map (CommRingCat.ofHom (standardBinaryLaurentReverse D)) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom) := by
  let P := D[X]
  let T := standardBinaryLaurentRing D
  let C := standardBinaryProductRing D
  let B := standardBinaryChartRing D (0 : Fin 2)
  let B' := standardBinaryChartRing D (1 : Fin 2)
  let a : CommRingCat.of P ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap P T)
  let b : CommRingCat.of P ⟶ CommRingCat.of T := CommRingCat.ofHom (standardBinaryLaurentReverse D)
  let l : CommRingCat.of B ⟶ CommRingCat.of C := CommRingCat.ofHom (standardBinaryProductLeft D)
  let r : CommRingCat.of B' ⟶ CommRingCat.of C := CommRingCat.ofHom (standardBinaryProductRight D)
  let e' := CommRingCat.ofHom e.toRingHom
  let f' := CommRingCat.ofHom f.toRingHom
  obtain ⟨q,hL,hR⟩ := standardBinaryProductLaurent_ring D e f he hf heX hfX
  obtain ⟨k,h₀,h₁⟩ := standardBinaryOverlap_productCharts D 0 1
  let q' : CommRingCat.of C ⟶ CommRingCat.of T := CommRingCat.ofHom q.toRingHom
  let E : Spec (CommRingCat.of T) ≅ Spec (CommRingCat.of C) :=
    Scheme.Spec.mapIso q.toCommRingCatIso.op
  have hComm₀ : l ≫ q' = e' ≫ a := CommRingCat.hom_ext hL
  have hComm₁ : r ≫ q' = f' ≫ b := CommRingCat.hom_ext hR
  have hS₀ : E.hom ≫ Spec.map l = Spec.map a ≫ Spec.map e' :=
    (Spec.map_comp l q').symm.trans ((congrArg
      (fun z : CommRingCat.of B ⟶ CommRingCat.of T => Spec.map z) hComm₀).trans
      (Spec.map_comp e' a))
  have hS₁ : E.hom ≫ Spec.map r = Spec.map b ≫ Spec.map f' :=
    (Spec.map_comp r q').symm.trans ((congrArg
      (fun z : CommRingCat.of B' ⟶ CommRingCat.of T => Spec.map z) hComm₁).trans
      (Spec.map_comp f' b))
  refine ⟨E ≪≫ k.symm, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (fun z => E.hom ≫ z) h₀).trans hS₀)
  · exact (Category.assoc _ _ _).trans ((congrArg (fun z => E.hom ≫ z) h₁).trans hS₁)

end EPIPaperI.CobleSecondBlowupChart
