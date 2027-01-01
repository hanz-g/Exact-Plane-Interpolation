import BiranIINativeOrderedConfigurationOrdinaryWeightedSections
import BiranIIJointConfigurationBounds

/-! Move the same configuration bound through the canonical section
    comparison. The result is for the weighted line on the actual strict
    Rees surface, over the field of the configuration point. -/
namespace BiranII.JointGluing
open BiranII.NativeOrderedConfigurationOrdinaryWeightedSections
open TauCeti.AlgebraicGeometry.Scheme.Modules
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
def ordinaryBoundsAt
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
    (weight : ι → ℕ) (D₀ : X.Modules) (bnd : ℤ) : Prop :=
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
          Module.Finite F Γ(L,⊤) ∧
          (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd ∧
          max ((Module.finrank k Γ(D₀,⊤) : ℤ) - (jetLength weight : ℤ)) 0 ≤
            (Module.finrank F Γ(L,⊤) : ℤ) ∧
          (Subsingleton (Cohomology D₀ 2) →
            max ((Module.finrank k (Cohomology D₀ 0) : ℤ) -
              (Module.finrank k (Cohomology D₀ 1) : ℤ) +
              (Module.finrank k (Cohomology D₀ 2) : ℤ) - (jetLength weight : ℤ)) 0 ≤
              (Module.finrank F Γ(L,⊤) : ℤ))

theorem ordinary_bounds_at_of_ground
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
    (weight : ι → ℕ) (D₀ : X.Modules) (bnd : ℤ) (hD₀ : HasNativeCofinalFrames D₀)
    (hBase :
      let p (i : ι) := configurationMark g H t ht i
      let Q := (Scheme.Modules.pullback g).obj D₀
      let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), ((p a).ker)^weight a
      let L := siteTensor Q K.sheaf
      Module.Finite F Γ(L,⊤) ∧
      (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd ∧
      max ((Module.finrank k Γ(D₀,⊤) : ℤ) - (jetLength weight : ℤ)) 0 ≤
        (Module.finrank F Γ(L,⊤) : ℤ) ∧
      (Subsingleton (Cohomology D₀ 2) →
        max ((Module.finrank k (Cohomology D₀ 0) : ℤ) -
          (Module.finrank k (Cohomology D₀ 1) : ℤ) +
          (Module.finrank k (Cohomology D₀ 2) : ℤ) - (jetLength weight : ℤ)) 0 ≤
          (Module.finrank F Γ(L,⊤) : ℤ))) :
    ordinaryBoundsAt g H t ht x hd weight D₀ bnd := by
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,he,hr,hf⟩ :=
    actual_native_ordered_configuration_ordinary_weighted_sections g H t ht x hd weight D₀ hD₀
  refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,he,hr,hf hBase.1,?_⟩
  rw [hr]
  exact hBase.2

end
end BiranII.JointGluing
