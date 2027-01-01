import EPIPaperICobleSecondNativeExceptionalLaurentBothProjections
import EPIPaperICobleStandardBinaryProjLaurent

/-! The actual exceptional and standard Proj intersections identify with the
same Laurent spectrum. This transports both arrows of the same overlap to
the genuine chart isomorphisms, before gluing either ambient scheme. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open scoped Polynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Comparison of two chart rings with the same literal coordinate, in the
direction of scheme arrows from the actual chart to the standard chart. -/
def exceptionalBinaryChartIso {B C P : Type u} [CommRing B] [CommRing C] [CommRing P]
    (e : B ≃+* P) (f : C ≃+* P) : Spec (CommRingCat.of B) ≅ Spec (CommRingCat.of C) :=
  (Scheme.Spec.mapIso e.toCommRingCatIso.op).symm ≪≫ Scheme.Spec.mapIso f.toCommRingCatIso.op

private theorem bothCharts_from_common {L N S B C P : Scheme.{u}}
    (n : L ≅ N) (s : L ≅ S) (e : P ≅ B) (f : P ≅ C)
    (t : L ⟶ P) (a : N ⟶ B) (b : S ⟶ C)
    (hN : n.hom ≫ a = t ≫ e.hom) (hS : s.hom ≫ b = t ≫ f.hom) :
    (n.symm ≪≫ s).hom ≫ b = a ≫ (e.symm ≪≫ f).hom := by
  apply (cancel_epi n.hom).mp
  change n.hom ≫ (n.inv ≫ s.hom) ≫ b = n.hom ≫ a ≫ e.inv ≫ f.hom
  calc
    _ = s.hom ≫ b := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = t ≫ f.hom := hS
    _ = (t ≫ e.hom) ≫ e.inv ≫ f.hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (n.hom ≫ a) ≫ e.inv ≫ f.hom :=
      congrArg (fun z : L ⟶ B => z ≫ e.inv ≫ f.hom) hN.symm
    _ = _ := Category.assoc _ _ _

variable {A : Type u} [CommRing A] (I : Ideal A) (t s : actualReesIndex I)

/-- One mixed overlap isomorphism, both actual projection identities. -/
theorem nativeExceptionalBinary_mixedOverlap
    (e : nativeExceptionalChartRing I t ≃+* (A ⧸ I)[X])
    (f : nativeExceptionalChartRing I s ≃+* (A ⧸ I)[X])
    (he : ∀ c : A ⧸ I, e (nativeExceptionalChartBase I t c) = Polynomial.C c)
    (hf : ∀ c : A ⧸ I, f (nativeExceptionalChartBase I s c) = Polynomial.C c)
    (heX : e (nativeExceptionalChartQuotient I t (reesChartRatio I t s)) = Polynomial.X)
    (hfX : f (nativeExceptionalChartQuotient I s (reesChartRatio I s t)) = Polynomial.X)
    (u₀ : standardBinaryChartRing (A ⧸ I) (0 : Fin 2) ≃+* (A ⧸ I)[X])
    (u₁ : standardBinaryChartRing (A ⧸ I) (1 : Fin 2) ≃+* (A ⧸ I)[X])
    (h₀ : ∀ c : A ⧸ I, u₀ (algebraMap (A ⧸ I) (standardBinaryChartRing (A ⧸ I) 0) c) =
      Polynomial.C c)
    (h₁ : ∀ c : A ⧸ I, u₁ (algebraMap (A ⧸ I) (standardBinaryChartRing (A ⧸ I) 1) c) =
      Polynomial.C c)
    (h₀X : u₀ (TauCeti.MvPolynomial.awayXRatio (R := A ⧸ I) (0 : Fin 2) 1) = Polynomial.X)
    (h₁X : u₁ (TauCeti.MvPolynomial.awayXRatio (R := A ⧸ I) (1 : Fin 2) 0) = Polynomial.X) :
    let n₀ := nativeExceptionalFibreChart I t
    let n₁ := nativeExceptionalFibreChart I s
    let p₀ := standardBinaryChartArrow (A ⧸ I) 0
    let p₁ := standardBinaryChartArrow (A ⧸ I) 1
    ∃ k : pullback n₀ n₁ ≅ pullback p₀ p₁,
      k.hom ≫ pullback.fst p₀ p₁ = pullback.fst n₀ n₁ ≫ (exceptionalBinaryChartIso e u₀).hom ∧
      k.hom ≫ pullback.snd p₀ p₁ = pullback.snd n₀ n₁ ≫ (exceptionalBinaryChartIso f u₁).hom := by
  let D := A ⧸ I
  let P := D[X]
  let L := Localization.Away (Polynomial.X : P)
  let a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of P) :=
    Spec.map (CommRingCat.ofHom (algebraMap P L))
  let b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of P) :=
    Spec.map (CommRingCat.ofHom (exceptionalLaurentInverse D))
  let n₀ := nativeExceptionalFibreChart I t
  let n₁ := nativeExceptionalFibreChart I s
  let p₀ := standardBinaryChartArrow D 0
  let p₁ := standardBinaryChartArrow D 1
  obtain ⟨n,hn₀,hn₁⟩ := nativeExceptionalFibre_intersection_bothLaurentProjections I t s e f he hf heX hfX
  obtain ⟨p,hp₀,hp₁⟩ := standardBinaryProj_intersection_bothLaurentProjections D u₀ u₁ h₀ h₁ h₀X h₁X
  refine ⟨n.symm ≪≫ p, ?_, ?_⟩
  · exact bothCharts_from_common n p (Scheme.Spec.mapIso e.toCommRingCatIso.op)
      (Scheme.Spec.mapIso u₀.toCommRingCatIso.op) a (pullback.fst n₀ n₁)
      (pullback.fst p₀ p₁) hn₀ hp₀
  · exact bothCharts_from_common n p (Scheme.Spec.mapIso f.toCommRingCatIso.op)
      (Scheme.Spec.mapIso u₁.toCommRingCatIso.op) b (pullback.snd n₀ n₁)
      (pullback.snd p₀ p₁) hn₁ hp₁

end EPIPaperI.CobleSecondBlowupChart
