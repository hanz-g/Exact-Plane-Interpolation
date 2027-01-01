import EPIActualPolynomialPlaneOrdinaryHZeroAllSystems
import EPICobleOneVeryGeneralMarkedConfigurationAllPlaneSystems

/-! Paper I : one actual very general finite labelled affine configuration and one actual
ordinary strict Rees surface over those labels. Every degree and multiplicity has native H0
isomorphic to that tuple's original atSites kernel, with geometric dimension equal to the
universal generic plane dimension. No expected-rank assertion or additional geometric
construction. -/
namespace EPI.ActualVeryGeneralPolynomialPlaneOrdinaryHZero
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
open EPIShared.ActualAtSitesMatrix
open EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
open EPI.CobleOneVeryGeneralMarkedConfiguration
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

def ActualOrdinaryPlaneGenericAllSystemsClaim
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
          Module.finrank k Γ(L,⊤) = BiranII.planeDim n (universalGenericMarks k (ι := ι)) (D+1)
theorem exists_one_actual_very_general_ordinary_plane_all_systems
    (k : Type u) [Field k] [Uncountable k]
    {ι : Type v} [Fintype ι] :
    ∃ p : ι → k × k, Function.Injective (fun i => (p i).1) ∧
      Function.Injective p ∧
      (∀ (n : ι → ℕ) (d : ℕ),
        BiranII.planeDim n p d = BiranII.planeDim n (universalGenericMarks k (ι := ι)) d) ∧
      ActualOrdinaryPlaneGenericAllSystemsClaim k
        (Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
        (fun a => actualPolynomialPlaneMark k (p a)) p
        (fun a => actual_polynomial_plane_mark_over_ground k (p a))
        (fun D => (Scheme.Modules.pullback
          (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)))).obj
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))) := by
  classical
  obtain ⟨p,hFirst,hp,hVG⟩ :=
    exists_one_distinct_marked_configuration_realizing_all_universal_planeDim k (ι := ι)
  refine ⟨p,hFirst,hp,hVG,?_⟩
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,hAll⟩ :=
    actual_polynomial_plane_ordinary_hZero_all_systems_fixed_native_X k p hp
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,fun (D : ℕ) (n : ι → ℕ) => ?_⟩
  obtain ⟨e,hRank⟩ := hAll D n
  exact ⟨e,hRank.trans (hVG n (D+1))⟩

end
end EPI.ActualVeryGeneralPolynomialPlaneOrdinaryHZero
