import BiranIINativeFormalWitnessCartesianMarks
import BiranIINativeSelectedFormalWitnessConfigurationBound
import BiranIINativeOrderedConfigurationOrdinaryWeightedSections
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/- The roster is the original dependent sum.
   Keep the general-fibre point, maps, bound and sections fixed. The chart
   frames and smooth surface hypotheses are explicit. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules EPI.ActualOpenDualFrame EPI.ActualSiteTensorSection
open BiranII.NativeAffineMarkParameterRing BiranII.NativeWeightedLineKernel
open BiranII.NativeSelectedFormalWitnessRankOpen BiranII.NativeOriginalRosterConfigurationOpen
open BiranII.NativeOriginalMarkChartDomain BiranII.NativeOrderedSchemePower
open BiranII.NativeOrderedDistinctConfiguration BiranII.NativeOrderedCartesianMarkedSections
open BiranII.NativeMarkedSectionsConfigurationPoint
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u

open BiranII BiranII.NativeSelectedFormalWitnessConfigurationBound
open BiranII.NativeFormalWitnessCartesianMarks

theorem BiranII.JointGluing.configuration_bounds_of_generic_witness {k F₀ : Type u} [Field k] [IsAlgClosed k] [Field F₀] [Algebra k F₀]
    {X Y₀ : Scheme.{u}} [X.Over (Spec (CommRingCat.of k))] [Y₀.Over (Spec (CommRingCat.of F₀))]
    [IsIntegral X] [SmoothOfRelativeDimension 2 (X ↘ Spec (CommRingCat.of k))]
    [IsProper (X ↘ Spec (CommRingCat.of k))]
    (g₀ : Y₀ ⟶ X)
    (iso : Y₀ ≅ pullback (X ↘ Spec (CommRingCat.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k F₀))))
    (hr : iso.hom ≫ pullback.snd _ _ = (Y₀ ↘ Spec (CommRingCat.of F₀)))
    (hg : iso.hom ≫ pullback.fst _ _ = g₀)
    (D₀ : X.Modules) (hD₀ : HasNativeCofinalFrames D₀) [Module.Finite k Γ(D₀,⊤)]
    {ι : Type u} {Marks : ι → Type u} (s : Finset (Σ i, Marks i))
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (hv : ∀ i, v i ≫ (X ↘ Spec (CommRingCat.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (φ : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
    [hφ : ∀ i, Etale (Spec.map (CommRingCat.ofHom (φ i).toRingHom))]
    (e : ∀ i, SheafOfModules.unit (v i).opensRange.toScheme.ringCatSheaf ≅
      D₀.restrict (v i).opensRange.ι)
    (m₀ : (Σ i, Marks i) → (Spec (CommRingCat.of F₀) ⟶ Y₀))
    (hm₀ : ∀ a, m₀ a ≫ (Y₀ ↘ Spec (CommRingCat.of F₀)) = 𝟙 _ ∧ IsClosedImmersion (m₀ a))
    (mq : ∀ a, ∃ q : A a.1 →ₐ[k] F₀, m₀ a ≫ g₀ = Spec.map (CommRingCat.ofHom q.toRingHom) ≫ v a.1)
    (hd : Pairwise (fun a b => Disjoint (((m₀ a).ker).support : Set ↥Y₀) (((m₀ b).ker).support : Set ↥Y₀)))
    (w : (Σ i, Marks i) → ℕ) (bnd : ℤ)
    (hBound : (Module.finrank F₀ (LinearMap.ker (nativeGroundWeightedTupleEval F₀
      s (fun i => (m₀ i).ker) w ((Scheme.Modules.pullback g₀).obj D₀))) : ℤ) ≤ bnd) :
    let p := X ↘ Spec (CommRingCat.of k)
    let n := Fintype.card s
    let w' : s → ℕ := fun a => w a.val
    ∃ G : (orderedPower p n).Opens,
      Dense (G : Set (orderedPower p n)) ∧
      Dense ((orderedDistinctOpen p n).ι ⁻¹' (G : Set (orderedPower p n))) ∧
      (∃ t₀ : Spec (CommRingCat.of F₀) ⟶ orderedPower p n,
        t₀ ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F₀)) ∧
        (∀ a : s, t₀ ≫ orderedProjection p n (Fintype.equivFin s a) = m₀ a.val ≫ g₀) ∧
        ∀ x : Spec (CommRingCat.of F₀), t₀ x ∈ G ∧ t₀ x ∈ orderedDistinctOpen p n) ∧
      ∀ (F : Type u) [Field F] [Algebra k F] {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of F))]
        (g : Y ⟶ X) (H : IsPullback g (Y ↘ Spec (CommRingCat.of F)) p
          (Spec.map (CommRingCat.ofHom (algebraMap k F))))
        (t : Spec (CommRingCat.of F) ⟶ orderedPower p n)
        (ht : t ≫ orderedGround p n = Spec.map (CommRingCat.ofHom (algebraMap k F)))
        (x : Spec (CommRingCat.of F)) (_hG : t x ∈ G) (_hDist : t x ∈ orderedDistinctOpen p n),
        let m (a : s) := configurationMark g H t ht a
        let Q := (Scheme.Modules.pullback g).obj D₀
        let K : Y.IdealSheafData := ∏ a ∈ (Finset.univ : Finset s), ((m a).ker) ^ w' a
        let L := siteTensor Q K.sheaf
        Module.Finite F Γ(L,⊤) ∧
        (Module.finrank F Γ(L,⊤) : ℤ) ≤ bnd ∧
        max ((Module.finrank k Γ(D₀,⊤) : ℤ) - (jetLength w' : ℤ)) 0 ≤
          (Module.finrank F Γ(L,⊤) : ℤ) ∧
        (Subsingleton (Cohomology D₀ 2) →
          max ((Module.finrank k (Cohomology D₀ 0) : ℤ) -
            (Module.finrank k (Cohomology D₀ 1) : ℤ) +
            (Module.finrank k (Cohomology D₀ 2) : ℤ) - (jetLength w' : ℤ)) 0 ≤
            (Module.finrank F Γ(L,⊤) : ℤ)) := by
  classical
  let _ : Smooth (X ↘ Spec (CommRingCat.of k)) := SmoothOfRelativeDimension.smooth 2 _
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (CommRingCat.of k))
  let _ : ∀ a, IsClosedImmersion (m₀ a) := fun a => (hm₀ a).2
  obtain ⟨hpb, hi⟩ := actual_native_formal_witness_cartesian_marks
    (X ↘ Spec (CommRingCat.of k)) g₀ _ iso hg hr m₀ hd s
  choose q hq using mq
  have het (i : ι) : (φ i).toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (φ i).toRingHom)).mp (hφ i)
  exact actual_native_selected_formal_witness_configuration_bound g₀ hpb D₀ hD₀ s
    (fun a => CommAlgCat.of k (A a.1)) (fun a => v a.1) (fun a => hv a.1)
    (fun a => φ a.1) (fun a => het a.1) (fun a => e a.1)
    m₀ (fun a => (hm₀ a).1) hi q hq w bnd hBound

end
