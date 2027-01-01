import BiranIIOriginalOrdinaryPlaneAttachingDefects
import BiranIIOriginalSurfaceMarkedCoordinateRoster
import BiranIIOriginalFirstRelativeProperEtale
import EPIActualPolynomialPlaneStructure
import EPIActualPolynomialPlaneRationalMarks
import BiranIINativeStandardProjectivePlaneIntegral

/-! Every ordinary inner plane in the given finite marked roster is the actual
first strict native surface over the literal marked polynomial plane.
The chart and regularity data are selected by the actual smooth marked
coordinate theorem; neither points nor degrees nor attaching line are reselected. -/
namespace BiranII.OriginalOrdinaryInnerPlaneMarkedRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceMarkedCoordinateRoster BiranII.OriginalFirstRelativeProperEtale
open BiranII.OriginalOrdinaryPlaneAttachingDefects BiranII.OriginalOrdinaryPlaneAttachingMarkedRestriction
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart BiranII.OriginalSurfaceAffineLabel
open BiranII.OriginalFirstCenterRelativeGlued BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstPrebaseStrictSurfaceImage BiranII.OriginalSurfaceAffineZeroMark
open BiranII.OriginalTauFirstPlaneLabels BiranII.ProjectiveLabelledHyperplaneMap
open BiranII.NativeStandardProjectivePlaneIntegral
open EPI.ActualPolynomialPlaneStructure EPI.ActualPolynomialPlaneRationalMarks
open EPIPaperI.CriticalProjectiveX0WeightFrame EPIOneMarkedRees
open EPI.ActualSiteTensorSection AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u w w'
def OrdinaryInnerPlaneMarkedWitness (k : Type u) [Field k] [Infinite k]
    {ν : Type w} [Fintype ν] (coords : ν → k × k) (weight : ν → ℕ) (degree : ℕ) : Prop :=
  let G := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
  let Y : Scheme.{u} := Proj G
  let π : Y ⟶ Spec (CommRingCat.of k) := Proj.toSpecCoeff (R := k) G
  let p : ν → (Spec (CommRingCat.of k) ⟶ Y) := fun a => actualPolynomialPlaneMark k (coords a)
  let hbase : ∀ a, p a ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    fun a => actual_polynomial_plane_mark_over_ground k (coords a)
  ∃ (A : ν → CommRingCat.{u}) (alg : ∀ a, Algebra k (A a)),
    let _ : ∀ a, Algebra k (A a) := alg
    ∃ (v : ∀ a, Spec (A a) ⟶ Y)
      (hv : ∀ a, v a ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A a))))
      (hOpen : ∀ a, IsOpenImmersion (v a)) (owns : ∀ a, Set.range (p a) ⊆ Set.range (v a)),
      let _ : ∀ a, IsOpenImmersion (v a) := hOpen
      ∃ (coord : ∀ a, MvPolynomial (Fin 2) k →ₐ[k] A a)
        (avoid : ∀ a b : ν, b ≠ a → Disjoint (Set.range (v a)) (Set.range (p b)))
        (_hEtale : ∀ a, Etale (Spec.map (CommRingCat.ofHom (coord a).toRingHom)))
        (_hKer : ∀ a, RingHom.ker (originalSurfaceAffinePointCoeff
          (v := v a) (p := p a) (hp := owns a) (π := π) (hv := hv a) (hpk := hbase a)).toRingHom =
          Ideal.span (Set.range fun b : Fin 2 => coord a (MvPolynomial.X b))),
        let I : (pullback π (originalParameterProjection k)).IdealSheafData :=
          ⨅ a, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) a).ker
        let hI : I = ⨅ a, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) a).ker := rfl
        let Zb := originalFirstGluedRees (π := π) (A := fun a => A a) (v := v) (hv := hv)
          (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
        let proj := originalFirstGluedToProduct (π := π) (A := fun a => A a) (v := v) (hv := hv)
          (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
        let Pu := originalGluedFirstToParameter (π := π) (A := fun a => A a) (v := v) (hv := hv)
          (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
        let Ipre : Zb.IdealSheafData := originalFirstPrebaseStrictSurfaceImageIdeal
          (π := π) (A := fun a => A a) (v := v) (hv := hv)
          (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
        let j : Ipre.subscheme ⟶ Zb := Ipre.subschemeι
        let u : Ipre.subscheme ⟶ Y := j ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
        let JV : Zb.IdealSheafData := ∏ a ∈ (Finset.univ : Finset ν),
          (((originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) a).ker).comap proj) ^ weight a
        let wPlane : Y ⟶ Proj G := 𝟙 Y
        let D₀ := (Scheme.Modules.pullback wPlane).obj (Proj.twistingSheaf G (degree : ℤ))
        let Mpre := siteTensor ((Scheme.Modules.pullback u).obj D₀) ((Scheme.Modules.pullback j).obj JV.sheaf)
        let D := (((Scheme.Hom.ker (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))).comap
          wPlane).comap u)
        let Dminus := (Scheme.Modules.pullback wPlane).obj (Proj.twistingSheaf G ((degree : ℤ)-1))
        let Mminus := siteTensor ((Scheme.Modules.pullback u).obj Dminus) ((Scheme.Modules.pullback j).obj JV.sheaf)
        IsProper Pu ∧
          OrdinaryCanonicalAttachingDefects k (u ≫ π) u wPlane D Mpre Mminus
            (Finset.univ : Finset ν) coords weight degree

theorem actual_original_ordinary_inner_plane_marked_witness (k : Type u) [Field k] [Infinite k]
    {ν : Type w} [Fintype ν] (coords : ν → k × k) (weight : ν → ℕ) (degree : ℕ)
    (distinct : Function.Injective coords) :
    OrdinaryInnerPlaneMarkedWitness k coords weight degree := by
  classical
  unfold OrdinaryInnerPlaneMarkedWitness
  intro G Y π p hbase
  let _ : SmoothOfRelativeDimension 2 π := actual_polynomial_plane_smooth k
  let _ : IsSeparated π := actual_polynomial_plane_separated k
  let _ : IsIntegral Y := actual_native_standard_projective_plane_integral
  have hp : Function.Injective (fun a => p a (⊥ : PrimeSpectrum k)) :=
    (actual_polynomial_plane_mark_point_injective k).comp distinct
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer⟩ :=
    actual_original_surface_marked_pruned_coordinate_roster π p hbase hp
  let _ : ∀ a, Algebra k (A a) := alg
  let _ : ∀ a, IsOpenImmersion (v a) := hOpen
  let I : (pullback π (originalParameterProjection k)).IdealSheafData :=
    ⨅ a, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) a).ker
  have hI : I = ⨅ a, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) a).ker := rfl
  have hProper := actual_original_first_glued_to_parameter_isProper_of_etale
    (π := π) (A := fun a => A a) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) (actual_polynomial_plane_proper k) coord hEtale
  have hm : ∀ a, p a ≫ (𝟙 Y ≫ (tauFirstPlaneIso k).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (markCoordinate (coords a)))) ≫
        xZeroParameterization k := by
    intro a
    rw [Category.id_comp]
    exact actual_polynomial_plane_mark_chart k (coords a)
  refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,hProper,?_⟩
  exact actual_original_ordinary_plane_attaching_defects
    (π := π) (A := fun a => A a) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale
    (𝟙 Y) (Category.id_comp _) coords weight degree hm

theorem actual_original_ordinary_inner_plane_marked_roster (k : Type u) [Field k] [Infinite k]
    {ι : Type w'} {Marks : ι → Type w} [∀ i, Fintype (Marks i)]
    (coords : ∀ i, Marks i → k × k) (weight : ∀ i, Marks i → ℕ) (degree : ι → ℕ)
    (distinct : ∀ i, Function.Injective (coords i)) :
    ∀ i, OrdinaryInnerPlaneMarkedWitness k (coords i) (weight i) (degree i) :=
  fun i => actual_original_ordinary_inner_plane_marked_witness k (coords i) (weight i) (degree i) (distinct i)

end
end BiranII.OriginalOrdinaryInnerPlaneMarkedRoster
