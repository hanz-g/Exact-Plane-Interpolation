import BiranIINativeCartesianOpenFramedPullbackCohomology
import BiranIINativeIdealDirectImage
import BiranIINativeProjectionFormulaFramed
import BiranIINativeCofinalSiteTensorFrame
import EPIActualNativeFrameTransport
import BiranIINativeFlatPulledWeightedHOneOverRing

/-! Actual affine-chart local-to-global connector used by the original codimension-three first
Rees family. The very same Cartesian chart packet supplies structural direct image and acyclic
preimage of the framed pulled line. The actual projection formula and ring-linear
generic-resolution H¹ theorem then give the genuine global direct-image comparison. -/
namespace BiranII.NativeAffineAcyclicChartPullbackLine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open BiranII.NativeIdealDirectImage BiranII.SchemeModuleAffineCover
open BiranII.NativeStructureAppCartesianOpen BiranII.NativeProjectionFormulaArrow
open BiranII.NativeProjectionFormulaFramed BiranII.NativeCofinalSiteTensorFrame
open BiranII.NativeCartesianOpenFramedPullbackCohomology
open BiranII.NativeFlatPulledWeightedHOneOverRing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_affine_acyclic_chart_pullback_line
    (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of R))] [Y.Over (Spec (CommRingCat.of R))]
    [IsIntegral X] (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of R))]
    (N : Y.Modules) (hN : HasNativeCofinalFrames N)
    {ι : Type w} (C : ι → Y.Opens) (hCov : (⨆ i, C i) = ⊤)
    (hChart : ∀ (i : ι) (V : Y.affineOpens), V.val ≤ C i →
      ∃ (Z : Scheme.{u}) (q : Z ⟶ Spec Γ(Y,V.val)) (j : Z ⟶ X),
        IsPullback q j V.property.fromSpec p ∧ IsIso q.appTop ∧
          ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit Z.ringCatSheaf) (n+1))) :
    IsIso (nativeStructureDirectImage p) ∧
    Nonempty ((Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback p).obj N) ≅ N) ∧
    Nonempty (Cohomology ((Scheme.Modules.pullback p).obj N) 1 ≃ₗ[R] Cohomology N 1) := by
  classical
  have hη : IsIso (nativeStructureDirectImage p) := by
    apply isIso_of_affine_refinements (nativeStructureDirectImage p) C hCov
    intro i V hV
    obtain ⟨Z,q,j,H,h0,_⟩ := hChart i V hV
    let _ : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
    let _ : IsOpenImmersion j :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) H inferInstance
    let _ : IsIso (p.app V.val) :=
      actual_structure_app_of_native_open_chart p q V.property.fromSpec j H V.val
        V.property.opensRange_fromSpec h0
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ((funext (actual_native_structure_direct_image_app p V.val)).symm ▸
        ConcreteCategory.bijective_of_isIso (p.app V.val))
  let OY := SheafOfModules.unit Y.ringCatSheaf
  let OX := SheafOfModules.unit X.ringCatSheaf
  let eη : OY ≅ (Scheme.Modules.pushforward p).obj OX :=
    @asIso _ _ _ _ (nativeStructureDirectImage p) hη
  let M := (Scheme.Modules.pullback p).obj N
  let φ := nativeProjectionFormulaArrow p N OX
  let _ : IsIso φ := actual_native_projection_formula_isIso p N OX hN
  let eImg : N ≅ (Scheme.Modules.pushforward p).obj M :=
    (TauCeti.SheafOfModules.tensorProductUnitIsoRight Y.sheaf N).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight Y.sheaf (M := N) eη ≪≫
      asIso φ ≪≫ (Scheme.Modules.pushforward p).mapIso
        (TauCeti.SheafOfModules.tensorProductUnitIsoRight X.sheaf M)
  let B := Σ i : ι, {V : Y.affineOpens // V.val ≤ C i ∧
    Nonempty (SheafOfModules.unit V.val.toScheme.ringCatSheaf ≅ N.restrict V.val.ι)}
  let W : B → Y.Opens := fun b => b.2.val.val
  have hB : Opens.IsBasis (Set.range W) := by
    apply Opens.isBasis_iff_nbhd.mpr
    intro U x hx
    have htop : x ∈ (⨆ i, C i) := hCov.symm ▸ Opens.mem_top x
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp htop
    obtain ⟨V,hVU,hxV,eV⟩ := actual_affine_cofinal_native_frames N hN (U ⊓ C i) x ⟨hx,hi⟩
    exact ⟨V.val,⟨⟨i,⟨V,⟨hVU.trans inf_le_right,eV⟩⟩⟩,rfl⟩,hxV,hVU.trans inf_le_left⟩
  have hAcyc (b : B) : Subsingleton (cohomologyOn M 1 (p ⁻¹ᵁ W b)) := by
    let V := b.2.val
    obtain ⟨Z,q,j,H,_,hZ⟩ := hChart b.1 V b.2.property.1
    obtain ⟨eV⟩ := b.2.property.2
    let _ : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
    exact actual_native_cartesian_open_framed_pullback_higher_zero p q V.property.fromSpec j H
      V.val V.property.opensRange_fromSpec N eV 0 (hZ 0)
  have hM : HasNativeCofinalFrames M := pullback_hasNativeCofinalFrames p N hN
  have hHOne := actual_native_ring_generic_resolution_HOne_pushforward_of_acyclic_basis
    R p M N hM W hB hAcyc eImg.symm
  exact ⟨hη,⟨eImg.symm⟩,hHOne⟩

end
end BiranII.NativeAffineAcyclicChartPullbackLine
