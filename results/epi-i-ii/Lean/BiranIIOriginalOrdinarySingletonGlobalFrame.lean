import BiranIIOriginalOrdinarySingletonOffCenter
import BiranIIOriginalMovingDirectionGlobalWeightedFrame
import EPIPaperIModifiedOff
import BiranIIOffSupportIdealModule
import EPIPaperIOriginalLabelledPointDisjointness

/-! Lift the ordinary moving affine line to the SAME original first
official blowup, through its actual off-center Cartesian square.
All actual original proper weights admit the same global-line frame
there, and each marked point projects to the literal ordinary (a,t). -/
namespace BiranII.OriginalOrdinarySingletonGlobalFrame
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules Scheme.IdealSheafData TopologicalSpace
open EPIOneMarkedRees
open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartOne.FiniteRosterOffMark
open EPIPaperI.ActualPlaneChartZero.OriginalTenCenterX0.ProjectiveSupportCover
open EPIPaperI.OriginalX0MarkedPointNativeReadback EPIPaperI.OriginalLabelledPointDisjointness
open EPIPaperI.CriticalNativeUnitPullbackStructural
open EPI.ActualOpenDualFrame EPI.ActualPullbackOpenFrame EPI.ActualSiteTensorSection
open EPI.SchemeWeightedIdealProducts
open BiranII.NativeOriginalMovingDirectionPrincipalChart
open BiranII.NativeGlobalSelectedDirectionSectionRank
open BiranII.OriginalMovingDirectionProjectivePlaneFirstChart
open BiranII.OriginalMovingDirectionGlobalSelectedPivot
open BiranII.OriginalMovingDirectionGlobalWeightedLine
open BiranII.OriginalOrdinarySingletonOffCenter
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w
variable {k : Type u} [Field k] {ι : Type w} [Fintype ι]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_original_ordinary_singleton_plane_chart_open
    (p : ι → k × k) (a : k) :
    IsOpenImmersion (ordinarySingletonPlaneChart p a) := by
  let s := ordinarySingletonSeparator p
  let E : R k ≃+* NativeChart (a,0) 0 := ordinarySingletonCoordinateEquiv a
  let r : R k →+* NativeChart (a,0) 0 := E.toRingHom
  let η : CommRingCat.of (R k) ≅ CommRingCat.of (NativeChart (a,0) 0) := E.toCommRingCatIso
  let c := localizedDirectionCoefficient (a,0) 0 (nativeCoeff (a,0) 0 s)
  let l := Spec.map (CommRingCat.ofHom c)
  let b : Spec (CommRingCat.of (NativeChart (a,0) 0)) ⟶ Spec (CommRingCat.of (R k)) :=
    Spec.map (CommRingCat.ofHom r)
  let f := parameterization k
  let _ : IsOpenImmersion l :=
    Scheme.isOpenImmersion_SpecMap_localizationAway
      (R := CommRingCat.of (NativeChart (a,0) 0)) (nativeCoeff (a,0) 0 s)
  let _ : IsIso b := by
    change IsIso ((Scheme.Spec.mapIso η.op).hom)
    infer_instance
  let _ : IsOpenImmersion b := IsOpenImmersion.of_isIso b
  let _ : IsOpenImmersion f := by
    change IsOpenImmersion (parameterization k)
    rw [parameterization_eq_inv_comp_ι k]
    infer_instance
  have hc : Spec.map (CommRingCat.ofHom (ordinarySingletonCoeff p a)) = l ≫ b := by
    change Spec.map (CommRingCat.ofHom (c.comp r)) = _
    exact (congrArg (fun h : CommRingCat.of (R k) ⟶
      CommRingCat.of (ordinarySingletonRing p a) => Spec.map h)
      (CommRingCat.ofHom_comp r c)).trans
      (Spec.map_comp (CommRingCat.ofHom r) (CommRingCat.ofHom c))
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (ordinarySingletonCoeff p a)) ≫ f)
  rw [hc]
  infer_instance

theorem actual_original_ordinary_singleton_off_center_lift
    (p : ι → k × k) (hp : Function.Injective p) (a : k) :
    ∃ v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶
        (originalFiniteProjectiveCenter p).blowup,
      IsOpenImmersion v ∧
      IsPullback (𝟙 (Spec (CommRingCat.of (ordinarySingletonRing p a)))) v
        (ordinarySingletonPlaneChart p a) (originalFiniteProjectiveCenter p).blowupToBase ∧
      v ≫ (originalFiniteProjectiveCenter p).blowupToBase = ordinarySingletonPlaneChart p a := by
  let I := originalFiniteProjectiveCenter p
  let f := ordinarySingletonPlaneChart p a
  let _ : IsOpenImmersion f := actual_original_ordinary_singleton_plane_chart_open p a
  let J (j : ι) := (originalPointX₀ (p j).1 (p j).2).ker
  have hDisj : Pairwise (fun b c => Disjoint (J b).support (J c).support) :=
    original_markKernel_pairwise_disjoint_support (fun j => (p j).1) (fun j => (p j).2) hp
  have hI : I = originalFiniteProjectiveWeight p (fun _ => 1) := by
    simpa only [I,originalFiniteProjectiveCenter,originalFiniteProjectiveWeight,J,pow_one] using
      (prod_powers_eq_iInf_of_pairwise_disjoint_support J (fun _ => 1) hDisj).symm
  have hTop : I.comap f = ⊤ := by
    rw [hI]
    exact actual_original_ordinary_singleton_plane_chart_weights_top p a (fun _ => 1)
  have hPre := (comap_eq_top_iff I f).mp hTop
  have hOff (x : Spec (CommRingCat.of (ordinarySingletonRing p a))) : f x ∉ I.support :=
    hPre.ge (Opens.mem_top x)
  obtain ⟨v,H⟩ := EPI.Incidence.Coble.ModifiedFamily.away I f hOff
  exact ⟨v,MorphismProperty.of_isPullback (P := @IsOpenImmersion) H
    (inferInstanceAs (IsOpenImmersion f)),H,H.w.symm.trans (Category.id_comp f)⟩

private theorem ordinary_point_eval (a t : k) :
    (pointEval a t).toRingHom = MvPolynomial.eval (markCoordinate (a,t)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact (MvPolynomial.aeval_C _ c).trans (MvPolynomial.eval_C c).symm
  · intro i
    rw [show (pointEval a t).toRingHom (MvPolynomial.X i) =
      (if i=0 then a else t) from MvPolynomial.aeval_X _ i,MvPolynomial.eval_X]
    fin_cases i <;> rfl

theorem actual_original_ordinary_singleton_lift_over_ground
    (p : ι → k × k) (a : k)
    (v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶
      (originalFiniteProjectiveCenter p).blowup)
    (hv : v ≫ (originalFiniteProjectiveCenter p).blowupToBase = ordinarySingletonPlaneChart p a) :
    v ≫ originalGlobalFirstGround p =
      Spec.map (CommRingCat.ofHom (nativeRankChartGround (a,0) 0 (ordinarySingletonSeparator p))) := by
  let q := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let r := ordinarySingletonCoeff p a
  let l := Spec.map (CommRingCat.ofHom r)
  let f := ordinarySingletonPlaneChart p a
  have hParam : parameterization k ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap k (R k))) :=
    originalParameterization_overCoefficients
  have hCoeff : r.comp (algebraMap k (R k)) =
      nativeRankChartGround (a,0) 0 (ordinarySingletonSeparator p) :=
    actual_original_ordinary_singleton_ground_coeff p a
  change v ≫ ((originalFiniteProjectiveCenter p).blowupToBase ≫ q) = _
  calc
    _ = (v ≫ (originalFiniteProjectiveCenter p).blowupToBase) ≫ q := (Category.assoc _ _ _).symm
    _ = f ≫ q := congrArg (fun h => h ≫ q) hv
    _ = l ≫ (parameterization k ≫ q) := Category.assoc _ _ _
    _ = l ≫ Spec.map (CommRingCat.ofHom (algebraMap k (R k))) := congrArg (fun h => l ≫ h) hParam
    _ = Spec.map (CommRingCat.ofHom (r.comp (algebraMap k (R k)))) :=
      (Spec.map_comp (CommRingCat.ofHom (algebraMap k (R k))) (CommRingCat.ofHom r)).symm
    _ = _ := congrArg (fun h : k →+* ordinarySingletonRing p a => Spec.map (CommRingCat.ofHom h)) hCoeff

abbrev originalOrdinarySingletonMark
    (p : ι → k × k) (a : k)
    (hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0)
    (v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶ (originalFiniteProjectiveCenter p).blowup)
    (t : k) : Spec (CommRingCat.of k) ⟶ (originalFiniteProjectiveCenter p).blowup :=
  nativeActualSelectedDirectionChartMark (a,0) 0 (ordinarySingletonSeparator p) hs v t

theorem actual_original_ordinary_singleton_mark_geometry
    (p : ι → k × k) (a : k)
    (hs : MvPolynomial.eval (markCoordinate (a,0)) (ordinarySingletonSeparator p) ≠ 0)
    (v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶ (originalFiniteProjectiveCenter p).blowup)
    (hv : v ≫ (originalFiniteProjectiveCenter p).blowupToBase = ordinarySingletonPlaneChart p a) :
    (∀ t : k, originalOrdinarySingletonMark p a hs v t ≫
        (originalFiniteProjectiveCenter p).blowupToBase = originalPointX₀ a t ∧
      originalOrdinarySingletonMark p a hs v t ≫ originalGlobalFirstGround p =
        𝟙 (Spec (CommRingCat.of k)) ∧ IsClosedImmersion (originalOrdinarySingletonMark p a hs v t)) ∧
      Function.Injective (fun t : k => originalOrdinarySingletonMark p a hs v t (⊥ : PrimeSpectrum k)) := by
  let β := (originalFiniteProjectiveCenter p).blowupToBase
  let q := Proj.toSpecCoeff (EPIPaperI.ActualPlaneChartZero.grade k)
  let m := originalOrdinarySingletonMark p a hs v
  have hm (t : k) : m t ≫ β = originalPointX₀ a t := by
    let ρ := nativeRankChartResidue (a,0) 0 (ordinarySingletonSeparator p) hs t
    let r := ordinarySingletonCoeff p a
    have hR : ρ.comp r = (pointEval a t).toRingHom :=
      (actual_original_ordinary_singleton_residue_coeff p a hs t).trans (ordinary_point_eval a t).symm
    change (Spec.map (CommRingCat.ofHom ρ) ≫ v) ≫ β = _
    rw [Category.assoc,hv]
    change Spec.map (CommRingCat.ofHom ρ) ≫
      (Spec.map (CommRingCat.ofHom r) ≫ parameterization k) = _
    rw [← Category.assoc,← Spec.map_comp,← CommRingCat.ofHom_comp,hR]
    rfl
  have hSection (t : k) : m t ≫ originalGlobalFirstGround p = 𝟙 (Spec (CommRingCat.of k)) :=
    (Category.assoc (m t) β q).symm.trans
      ((congrArg (fun x => x ≫ q) (hm t)).trans (originalPointX₀_over_coefficients a t))
  let _ : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  refine ⟨fun t => ⟨hm t,hSection t,isClosedImmersion_of_comp_eq_id _ _ (hSection t)⟩,?_⟩
  intro t t' h
  let x : Spec (CommRingCat.of k) := (⊥ : PrimeSpectrum k)
  have he : originalPointX₀ a t x = originalPointX₀ a t' x := by
    calc
      _ = β (m t x) :=
        (congrArg (fun l : Spec (CommRingCat.of k) ⟶ originalPlane k => l x) (hm t)).symm.trans
          (Scheme.Hom.comp_apply (m t) β x)
      _ = β (m t' x) := congrArg β h
      _ = _ := (Scheme.Hom.comp_apply (m t') β x).symm.trans
        (congrArg (fun l : Spec (CommRingCat.of k) ⟶ originalPlane k => l x) (hm t'))
  exact congrArg Prod.snd (original_point_eq_forces_coordinates a t a t' x x he)

private def ordinaryParamTwistFrame (k : Type u) [Field k] (d : ℤ) :
    (Scheme.Modules.pullback (parameterization k)).obj (Proj.twistingSheaf
      (EPIPaperI.ActualPlaneChartZero.grade k) d) ≅ nativeUnit (affinePlane k) := by
  let U := originalOpen k
  let D := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) d
  let x := (originalX₀ChartIso k).inv
  let eU : nativeUnit U.toScheme ≅ D.restrict U.ι :=
    Proj.twistingSheaf.epiThinChartIso (𝒜 := EPIPaperI.ActualPlaneChartZero.grade k)
      d (planeX₀ k) (planeX₀_degree k)
  exact (pullbackCongr (parameterization_eq_inv_comp_ι k)).app D ≪≫
    ((pullbackComp x U.ι).app D).symm ≪≫
    (Scheme.Modules.pullback x).mapIso (((restrictFunctorIsoPullback U.ι).app D).symm ≪≫ eU.symm) ≪≫
    pullbackUnitIso x

theorem actual_original_ordinary_singleton_weighted_frame
    (p : ι → k × k) (a : k)
    (v : Spec (CommRingCat.of (ordinarySingletonRing p a)) ⟶ (originalFiniteProjectiveCenter p).blowup)
    [IsOpenImmersion v]
    (hv : v ≫ (originalFiniteProjectiveCenter p).blowupToBase = ordinarySingletonPlaneChart p a)
    (n : ι → ℕ) (d : ℤ) :
    Nonempty ((Scheme.Modules.pullback v).obj (originalFiniteProjectiveWeightedLine p n d) ≅
      nativeUnit (Spec (CommRingCat.of (ordinarySingletonRing p a)))) := by
  let S := Spec (CommRingCat.of (ordinarySingletonRing p a))
  let β := (originalFiniteProjectiveCenter p).blowupToBase
  let H := originalFiniteProjectiveExceptionalWeight p n
  let D := Proj.twistingSheaf (EPIPaperI.ActualPlaneChartZero.grade k) d
  let Q := (Scheme.Modules.pullback β).obj D
  let f := Spec.map (CommRingCat.ofHom (ordinarySingletonCoeff p a))
  have hβ : v ≫ β = f ≫ parameterization k := hv
  let eD : (Scheme.Modules.pullback v).obj Q ≅ nativeUnit S :=
    (pullbackComp v β).app D ≪≫ (pullbackCongr hβ).app D ≪≫
      ((pullbackComp f (parameterization k)).app D).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (ordinaryParamTwistFrame k d) ≪≫ pullbackUnitIso f
  have hH : H.comap v = ⊤ := by
    change ((originalFiniteProjectiveWeight p n).comap β).comap v = _
    rw [← comap_comp,hv]
    exact actual_original_ordinary_singleton_plane_chart_weights_top p a n
  let eH : (Scheme.Modules.pullback v).obj H.sheaf ≅ nativeUnit S :=
    BiranII.OffSupportIdealModule.actual_off_support_ideal_module_pullback_unit H v hH
  let U := v.opensRange
  let w : U.toScheme ⟶ S := v.isoOpensRange.inv
  have hw : w ≫ v = U.ι := v.isoOpensRange_inv_comp
  let eRange : (restrictFunctor U.ι).obj Q ≅ nativeUnit U.toScheme :=
    (restrictFunctorIsoPullback U.ι).app Q ≪≫ (pullbackCongr hw.symm).app Q ≪≫
      ((pullbackComp w v).app Q).symm ≪≫
      (Scheme.Modules.pullback w).mapIso eD ≪≫ pullbackUnitIso w
  let eT : (Scheme.Modules.pullback v).obj (siteTensor Q H.sheaf) ≅
      siteTensor ((Scheme.Modules.pullback v).obj Q) ((Scheme.Modules.pullback v).obj H.sheaf) :=
    BiranII.OneFactorPullbackOnFramedOpen.oneFactorPullbackIsoOnFramedOpen
      v U v.isoOpensRange.hom v.isoOpensRange_hom_ι Q H.sheaf eRange
  exact ⟨eT ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft S.sheaf eD ≪≫
    TauCeti.SheafOfModules.tensorProductCongrRight S.sheaf eH ≪≫
      TauCeti.SheafOfModules.tensorProductUnitIsoLeft S.sheaf (nativeUnit S)⟩

end
end BiranII.OriginalOrdinarySingletonGlobalFrame
