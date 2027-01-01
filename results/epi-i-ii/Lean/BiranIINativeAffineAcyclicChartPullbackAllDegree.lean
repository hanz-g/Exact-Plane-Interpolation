import BiranIINativeAffineAcyclicChartPullbackLine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Linear

/-! An actual all-degree DVR-linear (indeed arbitrary coefficient-ring linear) cohomology comparison on the exact affine Cartesian packet via official vanishing of higher direct image on a basis and the actual acyclic-direct-image linear equivalence. The actual direct image iso is the existing strict native one. -/
namespace BiranII.NativeAffineAcyclicChartPullbackAllDegree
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


open BiranII.NativeAffineAcyclicChartPullbackLine

theorem actual_native_ring_acyclic_basis_all_degree_comparison
    (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of R))] [Y.Over (Spec (CommRingCat.of R))]
    (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of R))]
    (M : X.Modules) (N : Y.Modules)
    {ι : Type w} (W : ι → Y.Opens) (hB : Opens.IsBasis (Set.range W))
    (hAcyc : ∀ (i : ι) (q : ℕ), Subsingleton (cohomologyOn M (q+1) (p ⁻¹ᵁ W i)))
    (eImg : (Scheme.Modules.pushforward p).obj M ≅ N) (n : ℕ) :
    Nonempty (Cohomology M n ≃ₗ[R] Cohomology N n) := by
  have hR (q : ℕ) : IsZero ((p.higherDirectImage (q+1)).obj M) :=
    p.isZero_higherDirectImage_succ_of_isBasis M q hB (fun V hV => by
      obtain ⟨b,rfl⟩ := hV
      exact hAcyc b q)
  let e := p.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage R M hR n
  let eN := cohomologyBaseLinearEquivOfIso R eImg n
  exact ⟨e.symm.trans eN⟩

theorem actual_native_affine_acyclic_chart_pullback_all_degree
    (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of R))] [Y.Over (Spec (CommRingCat.of R))]
    [IsIntegral X] (p : X ⟶ Y) [p.IsOver (Spec (CommRingCat.of R))]
    (N : Y.Modules) (hN : HasNativeCofinalFrames N)
    {ι : Type w} (C : ι → Y.Opens) (hCov : (⨆ i, C i) = ⊤)
    (hChart : ∀ (i : ι) (V : Y.affineOpens), V.val ≤ C i →
      ∃ (Z : Scheme.{u}) (q : Z ⟶ Spec Γ(Y,V.val)) (j : Z ⟶ X),
        IsPullback q j V.property.fromSpec p ∧ IsIso q.appTop ∧
          ∀ n : ℕ, Subsingleton (Cohomology (SheafOfModules.unit Z.ringCatSheaf) (n+1))) (n : ℕ) :
    Nonempty (Cohomology ((Scheme.Modules.pullback p).obj N) n ≃ₗ[R] Cohomology N n) := by
  classical
  let M := (Scheme.Modules.pullback p).obj N
  obtain ⟨_hη,⟨eImg⟩,_hHOne⟩ :=
    actual_native_affine_acyclic_chart_pullback_line R p N hN C hCov hChart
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
  have hAcyc (b : B) (q : ℕ) : Subsingleton (cohomologyOn M (q+1) (p ⁻¹ᵁ W b)) := by
    let V := b.2.val
    obtain ⟨Z,a,j,H,_,hZ⟩ := hChart b.1 V b.2.property.1
    obtain ⟨eV⟩ := b.2.property.2
    let _ : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
    exact actual_native_cartesian_open_framed_pullback_higher_zero p a V.property.fromSpec j H
      V.val V.property.opensRange_fromSpec N eV q (hZ q)

  exact actual_native_ring_acyclic_basis_all_degree_comparison R p M N W hB hAcyc eImg n

end
end BiranII.NativeAffineAcyclicChartPullbackAllDegree
