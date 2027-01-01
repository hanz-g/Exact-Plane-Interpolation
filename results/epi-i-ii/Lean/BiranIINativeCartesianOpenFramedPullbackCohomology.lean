import BiranIINativeStructureAppCartesianOpen
import EPIActualPullbackOpenFrame
import BiranIINativeOpenImmersionCohomologyVanishing

/-! Actual same Cartesian open chart: a base line frame on its
literal target open pulls to the literal inverse image, and the
given chart scheme carries this frame via its actual range iso.
Positive cohomology of the unit on that chart consequently gives
positive cohomology of the actual pulled line on the preimage. -/
namespace BiranII.NativeCartesianOpenFramedPullbackCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.NativeOpenImmersionCohomologyVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_cartesian_open_framed_pullback_higher_zero
    {X Y Z S : Scheme.{u}} (p : X ⟶ Y) (q : Z ⟶ S)
    (a : S ⟶ Y) [IsOpenImmersion a] (j : Z ⟶ X)
    (H : IsPullback q j a p) (V : Y.Opens) (hV : a.opensRange = V)
    (N : Y.Modules) (e : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ N.restrict V.ι)
    (n : ℕ) (hZ : Subsingleton (Cohomology (SheafOfModules.unit Z.ringCatSheaf) (n+1))) :
    Subsingleton (cohomologyOn ((Scheme.Modules.pullback p).obj N) (n+1) (p ⁻¹ᵁ V)) := by
  let _ : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) H inferInstance
  have hRange : j.opensRange = p ⁻¹ᵁ V := by
    calc
      _ = (H.flip.isoPullback.inv ≫ j).opensRange :=
        (Scheme.Hom.opensRange_comp_of_isIso H.flip.isoPullback.inv j).symm
      _ = (pullback.fst p a).opensRange := by
        apply TopologicalSpace.Opens.ext
        rw [Scheme.Hom.coe_opensRange,Scheme.Hom.coe_opensRange,H.flip.isoPullback_inv_fst]
      _ = _ := by rw [Scheme.Hom.opensRange_pullbackFst,hV]
  let U := p ⁻¹ᵁ V
  let M := (Scheme.Modules.pullback p).obj N
  have hR : j.opensRange = U.ι.opensRange := hRange.trans (Scheme.Opens.opensRange_ι U).symm
  have hSet : Set.range j = Set.range U.ι :=
    (Scheme.Hom.coe_opensRange j).symm.trans
      ((congrArg (fun W : X.Opens => (W : Set X)) hR).trans (Scheme.Hom.coe_opensRange U.ι))
  let E : Z ≅ U.toScheme := IsOpenImmersion.isoOfRangeEq j U.ι hSet
  have hE : E.hom ≫ U.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j U.ι hSet
  let eU : SheafOfModules.unit U.toScheme.ringCatSheaf ≅ M.restrict U.ι :=
    EPI.ActualPullbackOpenFrame.pullbackOpenFrame p V N e
  let eJ : M.restrict j ≅ SheafOfModules.unit Z.ringCatSheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app M ≪≫
      (Scheme.Modules.pullbackCongr hE.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp E.hom U.ι).app M).symm ≪≫
      (Scheme.Modules.pullback E.hom).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫ eU.symm) ≪≫
      EPI.ActualPullbackOpenFrame.pullbackUnitIso E.hom
  have hJ : Subsingleton (Cohomology (M.restrict j) (n+1)) :=
    (Scheme.Modules.subsingleton_cohomology_congr eJ (n+1)).mpr hZ
  have h := (actual_native_open_immersion_cohomology_succ_zero_iff j M n).mpr hJ
  rw [hRange] at h
  exact h

end
end BiranII.NativeCartesianOpenFramedPullbackCohomology
