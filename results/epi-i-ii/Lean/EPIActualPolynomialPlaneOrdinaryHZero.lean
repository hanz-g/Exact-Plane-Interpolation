import EPIActualArbitraryMarkedPlaneOrdinaryHZero
import EPIActualPolynomialPlaneStructure
import EPIActualPolynomialPlaneRationalMarks

/-! The original ordinary strict Rees construction over the concrete
polynomial projective plane, for every finite distinct affine roster,
has actual weighted H0 equal to the original atSites kernel. All scheme
structure and rational marking premises come from the real plane.
The only geometric input is distinctness of the affine tuples. -/
namespace EPI.ActualPolynomialPlaneOrdinaryHZero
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
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u v
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Full literal ordinary-Rees H0 proposition, on the given actual base
scheme and roster. Naming it before concrete specialization keeps the
dependent chart witnesses and their instances in their original scope. -/
def ActualOrdinaryPlaneHZeroClaim
    (k : Type u) [Field k] (D : ℕ) {E : Scheme.{u}}
    (π : E ⟶ Spec (CommRingCat.of k))
    {ι : Type v} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k) (n : ι → ℕ)
    (hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (Q : E.Modules) : Prop :=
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
          Module.finrank k Γ(L,⊤) = BiranII.planeDim n p (D+1)

theorem actual_polynomial_plane_ordinary_hZero
    (k : Type u) [Field k] (D : ℕ)
    {ι : Type v} [Fintype ι] (p : ι → k × k) (hp : Function.Injective p) (n : ι → ℕ) :
    ActualOrdinaryPlaneHZeroClaim k D
      (Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
      (fun a => actualPolynomialPlaneMark k (p a)) p n
      (fun a => actual_polynomial_plane_mark_over_ground k (p a))
      ((Scheme.Modules.pullback
        (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)))).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))) := by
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
  exact actual_arbitrary_marked_plane_ordinary_hZero k D π hE (𝟙 E) hGround m p n hbase hc hm hd

end
end EPI.ActualPolynomialPlaneOrdinaryHZero
