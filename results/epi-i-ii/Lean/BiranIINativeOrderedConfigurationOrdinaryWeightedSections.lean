import BiranIIOriginalSurfaceMarkedOrdinaryWeightedSections
import BiranIINativeOrderedCartesianMarkedSections

/-! For every actual field-valued point of the original ordered
distinct configuration, the canonical sections in its literal
Cartesian surface are the same ordinary blowup marks. Proper/smooth
surface and native line frames transport over the actual square. -/
namespace BiranII.NativeOrderedConfigurationOrdinaryWeightedSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalSurfaceMarkedOrdinaryWeightedSections
open BiranII.NativeOrderedSchemePower BiranII.NativeOrderedDistinctConfiguration
open BiranII.NativeOrderedCartesianMarkedSections EPI.ActualNativeFrameTransport
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u
theorem actual_native_ordered_configuration_ordinary_weighted_sections
    {k F : Type u} [Field k] [Field F] [Algebra k F]
    {X Y : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y.Over (Spec (CommRingCat.of F))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of k))] [IsProper (X ↘ Spec (CommRingCat.of k))]
    (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F))))
    {ι : Type u} [Fintype ι]
    (t : Spec (CommRingCat.of F) ⟶ orderedPower (X ↘ Spec (CommRingCat.of k)) (Fintype.card ι))
    (ht : t ≫ orderedGround (X ↘ Spec (CommRingCat.of k)) (Fintype.card ι) =
      Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (x : Spec (CommRingCat.of F))
    (hd : t x ∈ orderedDistinctOpen (X ↘ Spec (CommRingCat.of k)) (Fintype.card ι))
    (weight : ι → ℕ) (D₀ : X.Modules) (hD₀ : HasNativeCofinalFrames D₀) :
    let p (i : ι) := configurationMark g H t ht i
    let π := Y ↘ Spec (CommRingCat.of F)
    let Q := (Scheme.Modules.pullback g).obj D₀
    let hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of F)) :=
      (actual_ordered_configuration_marks (I := ι) g H t ht x hd).2.1
    ∃ (A : ι → CommRingCat.{u}) (alg : ∀ i, Algebra F (A i)),
      let _ : ∀ i, Algebra F (A i) := alg
      ∃ (v : ∀ i, Spec (A i) ⟶ Y)
        (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap F (A i))))
        (hOpen : ∀ i, IsOpenImmersion (v i)) (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i)),
        let _ : ∀ i, IsOpenImmersion (v i) := hOpen
        ∃ (coord : ∀ i, MvPolynomial (Fin 2) F →ₐ[F] A i)
          (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
          (_hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
          (_hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
            (v := v i) (p := p i) (hp := owns i) (π := π) (hv := hv i) (hpk := hbase i)).toRingHom =
              Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j))),
          let I : (pullback π (originalParameterProjection F)).IdealSheafData :=
            ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker
          let hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker := rfl
          let Zb := originalFirstGluedRees (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
            (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          let proj := originalFirstGluedToProduct (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
            (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          let Ipre : Zb.IdealSheafData := originalFirstPrebaseStrictSurfaceImageIdeal
            (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
            (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          let _ : Y.Over (Spec (CommRingCat.of F)) := ⟨π⟩
          let u : Ipre.subscheme ⟶ Y :=
            Ipre.subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection F))
          let _ : Ipre.subscheme.Over (Spec (CommRingCat.of F)) := ⟨u ≫ π⟩
          let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), ((p a).ker)^weight a
          let H := K.comap u
          let L := siteTensor ((Scheme.Modules.pullback u).obj Q) H.sheaf
          let Lbase := siteTensor Q K.sheaf
          Nonempty (Γ(L,⊤) ≃ₗ[F] Γ(Lbase,⊤)) ∧
          Module.finrank F Γ(L,⊤) = Module.finrank F Γ(Lbase,⊤) ∧
          (Module.Finite F Γ(Lbase,⊤) → Module.Finite F Γ(L,⊤)) := by
  classical
  intro p π Q hbase
  have hProper : IsProper π := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  let _ : IsProper π := hProper
  let _ : SmoothOfRelativeDimension 2 π :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 2) H inferInstance
  have hDisj := (actual_ordered_configuration_marks (I := ι) g H t ht x hd).2.2.2
  have hDistinct : Function.Injective (fun i => p i (⊥ : PrimeSpectrum F)) := by
    intro i j hij
    by_contra hne
    have hi : p i (⊥ : PrimeSpectrum F) ∈ (((p i).ker).support : Set ↥Y) := by
      rw [Scheme.Hom.support_ker]
      exact subset_closure (Set.mem_range_self _)
    have hj : p j (⊥ : PrimeSpectrum F) ∈ (((p j).ker).support : Set ↥Y) := by
      rw [Scheme.Hom.support_ker]
      exact subset_closure (Set.mem_range_self _)
    have hEq : p i (⊥ : PrimeSpectrum F) = p j (⊥ : PrimeSpectrum F) := hij
    have hj' : p i (⊥ : PrimeSpectrum F) ∈ (((p j).ker).support : Set ↥Y) :=
      Eq.mpr (congrArg (fun z : ↥Y => z ∈ (((p j).ker).support : Set ↥Y)) hEq) hj
    exact Set.disjoint_left.mp (hDisj hne) hi hj'
  exact actual_original_surface_marked_ordinary_weighted_sections
    π p hbase hProper hDistinct weight Q (pullback_hasNativeCofinalFrames g D₀ hD₀)

end
end BiranII.NativeOrderedConfigurationOrdinaryWeightedSections
