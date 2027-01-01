import BiranIIOriginalMovingDirectionGlobalWeightedFrame
import BiranIINativeOpenWeightedPrincipalScalar

/-! The actual selected original first blowup chart, with its *same*
separator and pivot, has weighted multiplication equal to the true
radial power times a unit in the actual localized coefficient ring.
All frames are constructed on this precise chart; no frame, quotient
or independent choice of marked geometry is assumed. -/
namespace BiranII.OriginalMovingDirectionGlobalWeightedRadialFactor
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
open BiranII.OriginalMovingDirectionGlobalWeightedFrame
open BiranII.NativeOpenWeightedPrincipalScalar BiranII.NativeIdealLineMultiplication
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPI.ActualOpenDualFrame
open EPIPaperI.CriticalNativeUnitPullbackStructural
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

private def selectedParamTwistFrame (k : Type u) [Field k] (d : ℤ) :
    (pullback (parameterization k)).obj
      (Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) d) ≅
      nativeUnit (affinePlane k) := by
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

theorem actual_original_global_selected_direction_weighted_radial_factor
    (p : ι → k × k) (j : ι) (i : Fin 2) (s : R k) (hs : s ≠ 0)
    (hOther : ∀ b : ι, b ≠ j → s ∈ markedIdeal (p b))
    (a : actualReesIndex (center p))
    (e : Cut (center p) a s ≃+* NativeSelectedCutRing (p j) i s)
    (hCoe : ∀ f : R k, e (coefficient (center p) a s f) =
      nativeSelectedCutBaseCoeff (p j) i s f)
    (n : ι → ℕ) (d : ℤ) :
    let T := NativeSelectedCutRing (p j) i s
    let S := Spec (CommRingCat.of T)
    let v := originalGlobalSelectedDirectionPivot p j i s a e
    let β := (originalFiniteProjectiveCenter p).blowupToBase
    let H := originalFiniteProjectiveExceptionalWeight p n
    let D := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) d
    let Q := (pullback β).obj D
    let L := originalFiniteProjectiveWeightedLine p n d
    ∃ (eQ : (pullback v).obj Q ≅ nativeUnit S)
      (eL : (pullback v).obj L ≅ nativeUnit S) (u : Tˣ),
      ∀ z : Γ((pullback v).obj L,⊤),
        (Scheme.ΓSpecIso (CommRingCat.of T)).hom
          (show Γ(S,⊤) from eQ.hom.app ⊤
            (((pullback v).map (nativeIdealLineMultiplication H Q)).app ⊤ z)) =
        (nativeSelectedCutRadius (p j) i s)^n j * (u : T) *
          (Scheme.ΓSpecIso (CommRingCat.of T)).hom
            (show Γ(S,⊤) from eL.hom.app ⊤ z) := by
  intro T S v β H D Q L
  let c := nativeSelectedCutBaseCoeff (p j) i s
  let f := Spec.map (CommRingCat.ofHom c)
  let _ : IsOpenImmersion v := actual_original_global_selected_direction_pivot_open p j i s a e
  have hv : v ≫ β = f ≫ parameterization k :=
    actual_original_global_selected_direction_pivot_over_plane p j i s a e hCoe
  let eQ : (pullback v).obj Q ≅ nativeUnit S :=
    (pullbackComp v β).app D ≪≫ (pullbackCongr hv).app D ≪≫
      ((pullbackComp f (parameterization k)).app D).symm ≪≫
      (pullback f).mapIso (selectedParamTwistFrame k d) ≪≫ pullbackUnitIso f
  obtain ⟨eL⟩ := actual_original_global_selected_direction_weighted_frame
    p j i s hs hOther a e hCoe n d
  let U := v.opensRange
  let w : U.toScheme ⟶ S := v.isoOpensRange.inv
  have hw : w ≫ v = U.ι := v.isoOpensRange_inv_comp
  let eRange : (restrictFunctor U.ι).obj Q ≅ nativeUnit U.toScheme :=
    (restrictFunctorIsoPullback U.ι).app Q ≪≫ (pullbackCongr hw.symm).app Q ≪≫
      ((pullbackComp w v).app Q).symm ≪≫
      (pullback w).mapIso eQ ≪≫ pullbackUnitIso w
  let eU : nativeUnit (v ''ᵁ (⊤ : S.Opens)).toScheme ≅
      Q.restrict (v ''ᵁ (⊤ : S.Opens)).ι := by
    rw [v.image_top_eq_opensRange]
    exact eRange.symm
  let J := (∏ b, markedIdeal (p b) ^ n b).map c
  have hH : H.comap v = ofIdealTop (J.map (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom) := by
    change ((originalFiniteProjectiveWeight p n).comap β).comap v = _
    rw [← comap_comp,hv]
    exact actual_original_finite_projective_weighted_ideal_comap_coeff p n c
  let r : T := (nativeSelectedCutRadius (p j) i s)^n j
  have hJ : J = Ideal.span ({r} : Set T) :=
    actual_native_selected_cut_weighted_ideal_principal p j i s hOther n
  let g := Scheme.ΓSpecIso (CommRingCat.of T)
  let x : Γ(S,⊤) := g.inv r
  have hI : (H.comap v).sections (⊤ : S.Opens) = Ideal.span ({x} : Set Γ(S,⊤)) := by
    rw [hH,sections_ofIdealTop_top,hJ,Ideal.map_span,Set.image_singleton]
  let _ : IsDomain T := actual_native_selected_cut_domain (p j) i s hs
  let _ : IsDomain Γ(S,⊤) := Function.Injective.isDomain g.hom.hom
    (ConcreteCategory.bijective_of_isIso g.hom).injective
  have ex : g.hom x = r := g.inv_hom_id_apply r
  obtain ⟨u,hu⟩ := actual_native_open_weighted_principal_scalar_factor
    v H Q eQ eL x hI eU
  let uT : Tˣ := Units.map g.hom.hom.toMonoidHom u
  refine ⟨eQ,eL,uT,?_⟩
  intro z
  have hz := congrArg g.hom.hom (hu z)
  rw [map_mul,map_mul,ex] at hz
  exact hz

end
end BiranII.OriginalMovingDirectionGlobalWeightedRadialFactor
