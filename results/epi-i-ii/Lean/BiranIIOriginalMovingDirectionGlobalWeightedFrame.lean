import BiranIIOriginalMovingDirectionGlobalWeightedLine
import BiranIIOriginalMovingDirectionGlobalSelectedPivot
import BiranIINativeOriginalMovingDirectionWeightedPrincipalFrame
import BiranIINativeFixedMovingMarkedLineRank
import EPIPaperIActualOriginalTenCenterProjectiveSupportCover
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import BiranIIOneFactorPullbackOnFramedOpen

/-! Frame the true original finite weighted global line on precisely
the selected separator and pivot in the original actual first blowup.
The chosen direction map and the coefficient ring are unchanged. -/
namespace BiranII.OriginalMovingDirectionGlobalWeightedFrame
open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.IdealSheafData
open EPIOneMarkedRees EPI.MarkedCenter EPI.CobleReesSeparatorCut
open EPIPaperI.ActualPlaneChartZero
open EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPI.ActualPullbackOpenFrame EPI.ActualSiteTensorSection
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.NativeOriginalMovingDirectionWeightedPrincipalFrame
open BiranII.NativeGlobalSelectedDirectionSectionRank BiranII.NativeFixedMovingMarkedLineRank
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPI.ActualOpenDualFrame
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w z
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Frame the same original signed twist along the actual parameterization,
not a substituted dehomogenized global-section space. -/
private def originalParamTwistFrame (k : Type u) [Field k] (d : ℤ) :
    (pullback (parameterization k)).obj (Proj.twistingSheaf
      (EPIPaperI.ActualPlaneChartZero.grade k) d) ≅ nativeUnit (affinePlane k) := by
  let U := originalOpen k
  let D := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) d
  let x := (originalX₀ChartIso k).inv
  let eU : nativeUnit U.toScheme ≅ D.restrict U.ι :=
    Proj.twistingSheaf.epiThinChartIso (𝒜 := EPIPaperI.ActualPlaneChartZero.grade k)
      d (planeX₀ k) (planeX₀_degree k)
  exact (pullbackCongr (parameterization_eq_inv_comp_ι k)).app D ≪≫
    ((pullbackComp x U.ι).app D).symm ≪≫
    (pullback x).mapIso (((restrictFunctorIsoPullback U.ι).app D).symm ≪≫ eU.symm) ≪≫
    pullbackUnitIso x

theorem actual_original_global_selected_direction_weighted_frame
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k) (hs : s ≠ 0)
    (hOther : ∀ b : ι, b ≠ j → s ∈ markedIdeal (p b))
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) =
      nativeSelectedCutBaseCoeff (p j) i s f)
    (n : ι → ℕ) (d : ℤ) :
    Nonempty ((pullback (originalGlobalSelectedDirectionPivot p j i s a e)).obj
       (originalFiniteProjectiveWeightedLine p n d) ≅
      nativeUnit (Spec (CommRingCat.of (NativeSelectedCutRing (p j) i s)))) := by
  let T := NativeSelectedCutRing (p j) i s
  let S := Spec (CommRingCat.of T)
  let v := originalGlobalSelectedDirectionPivot p j i s a e
  let β := (originalFiniteProjectiveCenter p).blowupToBase
  let H := originalFiniteProjectiveExceptionalWeight p n
  let D := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) d
  let Q := (pullback β).obj D
  let c := nativeSelectedCutBaseCoeff (p j) i s
  let f := Spec.map (CommRingCat.ofHom c)
  let _ : IsOpenImmersion v := actual_original_global_selected_direction_pivot_open p j i s a e
  have hv : v ≫ β = f ≫ parameterization k :=
    actual_original_global_selected_direction_pivot_over_plane p j i s a e hCoe
  let eD : (pullback v).obj Q ≅ nativeUnit S :=
    (pullbackComp v β).app D ≪≫ (pullbackCongr hv).app D ≪≫
      ((pullbackComp f (parameterization k)).app D).symm ≪≫
      (pullback f).mapIso (originalParamTwistFrame k d) ≪≫ pullbackUnitIso f
  let J := (∏ b, markedIdeal (p b) ^ n b).map c
  have hH : H.comap v = ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom) := by
    change ((originalFiniteProjectiveWeight p n).comap β).comap v = _
    rw [← comap_comp,hv]
    exact actual_original_finite_projective_weighted_ideal_comap_coeff p n c
  obtain ⟨eLocal⟩ := actual_native_selected_cut_weighted_ideal_frame p j i s hs hOther n
  let _ : Flat v := inferInstance
  let _ : IsIso (H.pullbackSheafHom v) := Scheme.IdealSheafData.isIso_pullbackSheafHom_of_flat H v
  let eH : (pullback v).obj H.sheaf ≅ nativeUnit S :=
    asIso (H.pullbackSheafHom v) ≪≫ eqToIso (congrArg Scheme.IdealSheafData.sheaf hH) ≪≫ eLocal
  let U := v.opensRange
  let w : U.toScheme ⟶ S := v.isoOpensRange.inv
  have hw : w ≫ v = U.ι := v.isoOpensRange_inv_comp
  let eRange : (restrictFunctor U.ι).obj Q ≅ nativeUnit U.toScheme :=
    (restrictFunctorIsoPullback U.ι).app Q ≪≫ (pullbackCongr hw.symm).app Q ≪≫
      ((pullbackComp w v).app Q).symm ≪≫
      (pullback w).mapIso eD ≪≫ pullbackUnitIso w
  let eT : (pullback v).obj (siteTensor Q H.sheaf) ≅
      siteTensor ((pullback v).obj Q) ((pullback v).obj H.sheaf) :=
    BiranII.OneFactorPullbackOnFramedOpen.oneFactorPullbackIsoOnFramedOpen
      v U v.isoOpensRange.hom v.isoOpensRange_hom_ι Q H.sheaf eRange
  exact ⟨eT ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft S.sheaf eD ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight S.sheaf eH ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft S.sheaf (nativeUnit S)⟩

/-- All actual original first proper weights, all fixed second marks and the one moving second
mark. Choose the same genuine original separator and both native pivot arrows; there is no
frame, finite Γ or moving closedness assumption. The inequality applies to the literal global
weighted ideal line for every allowed slope. -/
theorem actual_original_finite_selected_global_weighted_line_convex
    [CharZero k] (p : ι → k × k) (hp : Function.Injective p) (j : ι)
    (nV : ι → ℕ) (degree : ℤ) {ρ : Type z} [Fintype ρ]
    (q : ρ → (Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup))
    (hq : ∀ b, q b ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)))
    (hDistinct : Function.Injective (fun b => q b (⊥ : PrimeSpectrum k)))
    (nH : ρ → ℕ) :
    let _ : (originalFiniteProjectiveCenter p).blowup.Over (Spec (CommRingCat.of k)) :=
      ⟨originalGlobalFirstGround p⟩
    let L := originalFiniteProjectiveWeightedLine p nV degree
    ∃ s : R k, s ≠ 0 ∧
      ∃ hKeep : MvPolynomial.eval (markCoordinate (p j)) s ≠ 0,
        (∀ b : ι, b ≠ j → s ∈ markedIdeal (p b)) ∧
        ∃ (a : Fin 2 → actualReesIndex (center p))
          (e : ∀ i : Fin 2, Cut (center p) (a i) s ≃+* NativeSelectedCutRing (p j) i s),
          (∀ i, (a i).val = s * markedGenerator (p j) i) ∧
          (∀ i f, e i (coefficient (center p) (a i) s f) = nativeSelectedCutBaseCoeff (p j) i s f) ∧
          ∀ (i : Fin 2) (n : ℕ), ∃ D : Polynomial k, D ≠ 0 ∧ (∃ t : k, D.eval t ≠ 0) ∧
            ∀ t : k, D.eval t ≠ 0 →
              let m := originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep t
              m ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)) ∧
              (∀ b, m (⊥ : PrimeSpectrum k) ≠ q b (⊥ : PrimeSpectrum k)) ∧
              (∀ r : ℕ, Module.Finite k Γ(nativeFixedMovingMarkedLine L q nH m r,⊤)) ∧
              2 * Module.finrank k Γ(nativeFixedMovingMarkedLine L q nH m (n+1),⊤) ≤
                Module.finrank k Γ(nativeFixedMovingMarkedLine L q nH m n,⊤) +
                Module.finrank k Γ(nativeFixedMovingMarkedLine L q nH m (n+2),⊤) + 1 := by
  intro ov L
  let Y := (originalFiniteProjectiveCenter p).blowup
  let _ : Y.Over (Spec (CommRingCat.of k)) := ov
  obtain ⟨hL,hFin⟩ := actual_original_finite_projective_weighted_line_frames_and_finite p hp nV degree
  let _ : Module.Finite k Γ(L,⊤) := hFin
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hClosed (b : ρ) : IsClosedImmersion (q b) :=
    isClosedImmersion_of_comp_eq_id (originalGlobalFirstGround p) (q b) (hq b)
  obtain ⟨s,hs,hKeep,hOther,a,e,hGen,hCoe,_hRatio,hData⟩ :=
    actual_original_finite_selected_global_direction_geometry p hp j
  refine ⟨s,hs,hKeep,hOther,a,e,hGen,hCoe,?_⟩
  intro i n
  let v := originalGlobalSelectedDirectionPivot p j i s (a i) (e i)
  let _ : IsOpenImmersion v := (hData i).1
  have hv : v ≫ (Y ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround (p j) i s)) := (hData i).2.1
  obtain ⟨eL⟩ := actual_original_global_selected_direction_weighted_frame
    p j i s hs hOther (a i) (e i) (hCoe i) nV degree
  let m := originalGlobalSelectedDirectionMark p j i s (a i) (e i) hKeep
  have hMoveClosed (t : k) : IsClosedImmersion (m t) := ((hData i).2.2.1 t).1
  have hMoveInj : Function.Injective (fun t : k => m t (⊥ : PrimeSpectrum k)) := (hData i).2.2.2
  obtain ⟨D,hD,hEx,hRank⟩ := actual_native_fixed_moving_marked_line_discrete_convex
    (p j) i s hKeep v hv L hL eL q nH hClosed hDistinct hMoveClosed hMoveInj n
  refine ⟨D,hD,hEx,?_⟩
  intro t ht
  have hBase : m t ≫ (originalFiniteProjectiveCenter p).blowupToBase =
      originalPointX₀ (p j).1 (p j).2 := ((hData i).2.2.1 t).2
  have hSec : m t ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun x =>
      x ≫ Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)) hBase).trans
      (originalPointX₀_over_coefficients (p j).1 (p j).2))
  exact ⟨hSec,hRank t ht⟩


end
end BiranII.OriginalMovingDirectionGlobalWeightedFrame
