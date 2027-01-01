import EPIActualArbitraryMarkedPlaneBaseHZero
import BiranIIOriginalSurfaceMarkedOrdinaryWeightedSections

/-! Actual ordinary marked blowup from the native strict Rees construction.
The same projected homogeneous plane, distinct closed marks, weights and
native line occur in both already proved parents. Only the two actual
linear equivalences are composed here, with the native surface hypotheses
explicit. -/
namespace EPI.ActualArbitraryMarkedPlaneOrdinaryHZero
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalTauFirstPlaneLabels EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport EPI.ActualSiteTensorSection
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualArbitraryMarkedPlaneBaseHZero
open BiranII.OriginalSurfaceMarkedOrdinaryWeightedSections
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

theorem actual_arbitrary_marked_plane_ordinary_hZero
    (k : Type u) [Field k] (D : ℕ) {E : Scheme.{u}}
    (π : E ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension 2 π] [IsSeparated π] (hE : IsProper π)
    (w : E ⟶ Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)) [IsIso w]
    (hGround : w ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) = π)
    {ι : Type v} [Fintype ι]
    (m : ι → (Spec (CommRingCat.of k) ⟶ E)) (p : ι → k × k) (n : ι → ℕ)
    (hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (hc : ∀ a, IsClosedImmersion (m a))
    (hm : ∀ a, m a ≫ (w ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫ xZeroParameterization k)
    (hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥E)
      (((m b).ker).support : Set ↥E))) :
    let Q := (Scheme.Modules.pullback w).obj (Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))
    ∃ (A : ι → CommRingCat.{u}) (alg : ∀ i, Algebra k (A i)),
      let _ : ∀ i, Algebra k (A i) := alg
      ∃ (v : ∀ i, Spec (A i) ⟶ E)
        (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
        (hOpen : ∀ i, IsOpenImmersion (v i)) (owns : ∀ i, Set.range (m i) ⊆ Set.range (v i)),
        let _ : ∀ i, IsOpenImmersion (v i) := hOpen
        ∃ (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
          (avoid : ∀ i l : ι, l ≠ i → Disjoint (Set.range (v i)) (Set.range (m l)))
          (_hEtale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (coord i).toRingHom)))
          (_hKer : ∀ i, RingHom.ker (originalSurfaceAffinePointCoeff
            (v := v i) (p := m i) (hp := owns i) (π := π) (hv := hv i) (hpk := hbase i)).toRingHom =
              Ideal.span (Set.range fun j : Fin 2 => coord i (MvPolynomial.X j))),
          let I : (CategoryTheory.Limits.pullback π (originalParameterProjection k)).IdealSheafData :=
            ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := m) (hbase := hbase) i).ker
          let hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := m) (hbase := hbase) i).ker := rfl
          let Zb := originalFirstGluedRees (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
            (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          let proj := originalFirstGluedToProduct (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
            (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          let Ipre : Zb.IdealSheafData := originalFirstPrebaseStrictSurfaceImageIdeal
            (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
            (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
          let _ : E.Over (Spec (CommRingCat.of k)) := ⟨π⟩
          let u : Ipre.subscheme ⟶ E :=
            Ipre.subschemeι ≫ (proj ≫ CategoryTheory.Limits.pullback.fst π (originalParameterProjection k))
          let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
          let K : E.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), ((m a).ker)^n a
          let H := K.comap u
          let L := siteTensor ((Scheme.Modules.pullback u).obj Q) H.sheaf
          Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p (D+1))) ∧
          Module.finrank k Γ(L,⊤) = BiranII.planeDim n p (D+1) := by
  classical
  intro Q
  let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (j : Option (Fin 2)) : xs j ∈ PP 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hcov : (⨆ j, Proj.basicOpen PP (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hT : HasNativeCofinalFrames (Proj.twistingSheaf PP (D : ℤ)) :=
    proj_hasNativeCofinalFrames xs hxs hcov (D : ℤ)
  have hQ : HasNativeCofinalFrames Q := pullback_hasNativeCofinalFrames w _ hT
  have hmem (a : ι) : m a (⊥ : PrimeSpectrum k) ∈ (((m a).ker).support : Set ↥E) := by
    let _ := hc a
    rw [Scheme.Hom.support_ker]
    exact subset_closure ⟨(⊥ : PrimeSpectrum k), rfl⟩
  have distinct : Function.Injective (fun a => m a (⊥ : PrimeSpectrum k)) := by
    intro a b hab
    by_contra hne
    have hb : m a (⊥ : PrimeSpectrum k) ∈ (((m b).ker).support : Set ↥E) := by
      exact Eq.mp (congrArg (fun x : ↥E => x ∈ (((m b).ker).support : Set ↥E))
        hab.symm) (hmem b)
    exact Set.disjoint_left.mp (hd hne) (hmem a) hb
  let _ : E.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  have hGround' : w ≫ Proj.toSpecCoeff (R := k) PP =
      CategoryTheory.over E (Spec (CommRingCat.of k)) := hGround
  obtain ⟨⟨eBase⟩, hBase⟩ :=
    actual_arbitrary_marked_plane_base_hZero k D w hGround' m p n hc hm hd
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,hOrd⟩ :=
    actual_original_surface_marked_ordinary_weighted_sections π m hbase hE distinct n Q hQ
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,?_⟩
  obtain ⟨⟨eOrd⟩, hOrdRank, _⟩ := hOrd
  exact ⟨⟨eOrd.trans eBase⟩, hOrdRank.trans hBase⟩


end
end EPI.ActualArbitraryMarkedPlaneOrdinaryHZero
