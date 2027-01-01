import EPIPaperISexticOriginalCobleOldActualSeparatorFibreCartesian
import EPIPaperISexticOriginalCobleOldActualSeparatorLeftArrow

/-! The actual affine-line computation on one exact old separator cut
gives the open affine chart of the whole original left marked fibre.
In particular it does not require treating that scheme as reduced or
abstractly P¹ first. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII EPIOneMarkedRees
open EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.TwoOpenRees
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private abbrev I := OriginalCobleOldCoordinateCenter K
private abbrev p (i : Fin 10) := originalCobleAffineOrderedMark K i
private abbrev m (i : Fin 10) := affineSpecAt (originalCobleOldRosterA K i) (originalCobleOldRosterB K i)
private abbrev πL := actualX₀Projection (originalCobleOldRosterA K) (originalCobleOldRosterB K)
private abbrev A := Spec (CommRingCat.of (Polynomial K))
private abbrev toK : A K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K))

theorem original_actual_old_marked_Ei_separator_affine_open
    (i : Fin 10) (j : Fin 2) (s : Poly₂ K) (t : Fin 2 → actualReesIndex (I K))
    (hs : s ≠ 0) (ht : ∀ k, (t k).val = s * markedGenerator (p K i) k)
    (hI : (I K).map (algebraMap (Poly₂ K) (Localization.Away s)) =
      (markedIdeal (p K i)).map (algebraMap (Poly₂ K) (Localization.Away s)))
    (hKeep : IsCoprime (markedIdeal (p K i)) (Ideal.span (Set.singleton s))) :
    let C := Cut (I K) (t j) s
    ∃ (q : C →+* Polynomial K) (l : A K ⟶ pullback (πL K) (m K i)),
      IsPullback l (Spec.map (CommRingCat.ofHom q)) (pullback.fst (πL K) (m K i))
        (originalCobleOldActualSeparatorLeftArrow K (t j) s) ∧
      IsOpenImmersion l ∧ l ≫ pullback.snd (πL K) (m K i) = toK K ∧
      q (includeChart (I K) (t j) s
        (reesChartRatio (I K) (t j) (t (originalOldOtherNativeIndex j)))) = Polynomial.X := by
  let C := Cut (I K) (t j) s
  let f := originalCobleOldActualSeparatorLeftArrow K (t j) s
  let π := πL K
  let g := m K i
  obtain ⟨q,hq,hr⟩ := original_actual_ten_centre_separator_polynomial_fibre_cartesian K i j s t hs ht hI hKeep
  let Q : A K ⟶ Spec (CommRingCat.of C) := Spec.map (CommRingCat.ofHom q)
  have hProj : f ≫ π = Spec.map (CommRingCat.ofHom (coefficient (I K) (t j) s)) :=
    originalCobleOldActualSeparatorLeftArrow_over_affine K (t j) s
  have H : IsPullback Q (toK K) (f ≫ π) g :=
    (congrArg (fun w => IsPullback Q (toK K) w g) hProj).mpr hq
  let l : A K ⟶ pullback π g :=
    pullback.lift (Q ≫ f) (toK K) ((Category.assoc Q f π).trans H.w)
  have hL : l ≫ pullback.fst π g = Q ≫ f := pullback.lift_fst _ _ _
  have hK : l ≫ pullback.snd π g = toK K := pullback.lift_snd _ _ _
  have HT : IsPullback (l ≫ pullback.snd π g) Q g (f ≫ π) :=
    (congrArg (fun w => IsPullback w Q g (f ≫ π)) hK).mpr H.flip
  have H' : IsPullback l Q (pullback.fst π g) f :=
    IsPullback.of_right HT hL (IsPullback.of_hasPullback π g).flip
  exact ⟨q,l,H',MorphismProperty.of_isPullback H'.flip
    (originalCobleOldActualSeparatorLeftArrow_openImmersion K (t j) s),hK,hr⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
