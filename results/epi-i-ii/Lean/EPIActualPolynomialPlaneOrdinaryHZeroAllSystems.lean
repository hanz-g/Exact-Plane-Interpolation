import EPIActualPolynomialPlaneOrdinaryHZero

/-! Paper I, Theorem A and (1.1): on the ordinary strict Rees blowup of a fixed finite labelled
affine roster, choose native charts once, independently of every degree and weight. All native
line H0 spaces on this same scheme map to the original atSites kernels. No exact universal rank
is asserted. -/
namespace EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalTauFirstPlaneLabels EPIOneMarkedRees
open EPIPaperI.CriticalProjectiveX0WeightFrame
open EPI.ActualSiteTensorSection AlgebraicGeometry.Scheme.Modules
open EPI.ActualPolynomialPlaneStructure EPI.ActualPolynomialPlaneRationalMarks
open EPI.ActualArbitraryMarkedPlaneOrdinaryHZero
open BiranII.OriginalSurfaceMarkedCoordinateRoster
open BiranII.OriginalFirstPrebaseStrictWeightedSections
open EPI.ActualArbitraryMarkedPlaneBaseHZero EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

def ActualOrdinaryPlaneAllSystemsClaim
    (k : Type u) [Field k] {E : Scheme.{u}}
    (π : E ⟶ Spec (CommRingCat.of k))
    {ι : Type v} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k)
    (hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (Q : ℕ → E.Modules) : Prop :=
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
          ∀ (D : ℕ) (n : ι → ℕ),
          let K : E.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ι), ((m a).ker)^n a
          let H := K.comap u
          let L := siteTensor ((Scheme.Modules.pullback u).obj (Q D)) H.sheaf
          Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p (D+1))) ∧
          Module.finrank k Γ(L,⊤) = BiranII.planeDim n p (D+1)
theorem actual_polynomial_plane_ordinary_hZero_all_systems_fixed_native_X
    (k : Type u) [Field k]
    {ι : Type v} [Fintype ι] (p : ι → k × k) (hp : Function.Injective p) :
    ActualOrdinaryPlaneAllSystemsClaim k
      (Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
      (fun a => actualPolynomialPlaneMark k (p a)) p
      (fun a => actual_polynomial_plane_mark_over_ground k (p a))
      (fun D => (Scheme.Modules.pullback
        (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)))).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))) := by
  classical
  let E : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
  let π : E ⟶ Spec (CommRingCat.of k) :=
    Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
  let m : ι → (Spec (CommRingCat.of k) ⟶ E) :=
    fun a => actualPolynomialPlaneMark k (p a)
  have hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    fun a => actual_polynomial_plane_mark_over_ground k (p a)
  let _ : SmoothOfRelativeDimension 2 π := actual_polynomial_plane_smooth k
  let _ : IsSeparated π := actual_polynomial_plane_separated k
  have hE : IsProper π := actual_polynomial_plane_proper k
  have hGround : (𝟙 E) ≫ Proj.toSpecCoeff (R := k)
      (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) = π :=
    Category.id_comp _
  have hc : ∀ a, IsClosedImmersion (m a) :=
    fun a => actual_polynomial_plane_mark_closed k (p a)
  have hm : ∀ a, m a ≫ ((𝟙 E) ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (p a)))) ≫
        xZeroParameterization k := by
    intro a
    exact (congrArg (m a ≫ ·) (Category.id_comp (tauFirstPlaneIso k).hom)).trans
      (actual_polynomial_plane_mark_chart k (p a))
  have hd : Pairwise (fun a b => Disjoint (((m a).ker).support : Set ↥E)
      (((m b).ker).support : Set ↥E)) :=
    actual_polynomial_plane_mark_roster_disjoint k p hp
  let PP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let Q (D : ℕ) : E.Modules := (Scheme.Modules.pullback (𝟙 E)).obj
    (Proj.twistingSheaf PP (D : ℤ))
  let xs : Option (Fin 2) → MvPolynomial (Option (Fin 2)) k := MvPolynomial.X
  have hxs (j : Option (Fin 2)) : xs j ∈ PP 1 := MvPolynomial.X_mem_homogeneousSubmodule j
  have hcov : (⨆ j, Proj.basicOpen PP (xs j)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top PP xs (MvPolynomial.irrelevant_eq_span_X (Option (Fin 2)) k).le
  have hQ (D : ℕ) : HasNativeCofinalFrames (Q D) := by
    have hT : HasNativeCofinalFrames (Proj.twistingSheaf PP (D : ℤ)) :=
      proj_hasNativeCofinalFrames xs hxs hcov (D : ℤ)
    exact pullback_hasNativeCofinalFrames (𝟙 E) _ hT
  have hmem (a : ι) : m a (⊥ : PrimeSpectrum k) ∈ (((m a).ker).support : Set ↥E) := by
    let _ := hc a
    rw [Scheme.Hom.support_ker]
    exact subset_closure ⟨(⊥ : PrimeSpectrum k), rfl⟩
  have distinct : Function.Injective (fun a => m a (⊥ : PrimeSpectrum k)) := by
    intro a b hab
    by_contra hne
    have hb : m a (⊥ : PrimeSpectrum k) ∈ (((m b).ker).support : Set ↥E) :=
      Eq.mp (congrArg (fun x : ↥E => x ∈ (((m b).ker).support : Set ↥E))
        hab.symm) (hmem b)
    exact Set.disjoint_left.mp (hd hne) (hmem a) hb
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer⟩ :=
    actual_original_surface_marked_pruned_coordinate_roster π m hbase distinct
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let I : (CategoryTheory.Limits.pullback π (originalParameterProjection k)).IdealSheafData :=
    ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := m) (hbase := hbase) i).ker
  let hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := m) (hbase := hbase) i).ker := rfl
  let _ : E.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  have hGround' : (𝟙 E) ≫ Proj.toSpecCoeff (R := k) PP =
      CategoryTheory.over E (Spec (CommRingCat.of k)) := hGround
  refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,fun (D : ℕ) (n : ι → ℕ) => ?_⟩
  obtain ⟨⟨eOrd⟩, hOrdRank, _⟩ :=
    actual_original_first_prebase_strict_weighted_sections
      (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
      (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
      hE coord hKer hEtale n (Q D) (hQ D)
  obtain ⟨⟨eBase⟩, hBase⟩ :=
    actual_arbitrary_marked_plane_base_hZero k D (𝟙 E) hGround' m p n hc hm hd
  exact ⟨⟨eOrd.trans eBase⟩, hOrdRank.trans hBase⟩

end
end EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
