import EPIActualJetBoundary
import EPIActualPolynomialPlaneOrdinaryHZeroAllSystems
import BiranIIOriginalFirstPrebaseStrictWeightedHOneComparison
import BiranIINativeStandardProjectivePlaneIntegral

/-! Joint H⁰ and H¹ on one strict Rees surface. The same comparison
works simultaneously for every degree and every multiplicity vector.
It also keeps the quotient map on individual boundary classes. -/
namespace EPI.ActualNormalConnecting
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

open BiranII.OriginalFirstRelativeProperEtale
open BiranII.OriginalFirstPrebaseStrictWeightedLineOverBase
open BiranII.OriginalFirstPrebaseStrictWeightedHOneComparison
open BiranII.NativeStandardProjectivePlaneIntegral
open TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems

/-- A property of the actual strict surface with its displayed map to the base.
All chart choices precede the quantifiers in the property. -/
def OnStrictRees {k : Type u} [Field k] {E : Scheme.{u}}
    (π : E ⟶ Spec (CommRingCat.of k))
    {ι : Type v} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (P : ∀ {X : Scheme.{u}}, (X ⟶ E) → Prop) : Prop :=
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
          let u : Ipre.subscheme ⟶ E :=
            Ipre.subschemeι ≫ (proj ≫ CategoryTheory.Limits.pullback.fst π (originalParameterProjection k))
          P u

theorem OnStrictRees.mono {k : Type u} [Field k] {E : Scheme.{u}}
    {π : E ⟶ Spec (CommRingCat.of k)}
    {ι : Type v} [Fintype ι] {m : ι → (Spec (CommRingCat.of k) ⟶ E)}
    {hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k))}
    {P R : ∀ {X : Scheme.{u}}, (X ⟶ E) → Prop}
    (h : OnStrictRees π m hbase P)
    (f : ∀ {X : Scheme.{u}} (u : X ⟶ E), P u → R u) :
    OnStrictRees π m hbase R := by
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,g⟩ := h
  exact ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,f _ g⟩

def both {k : Type u} [Field k] {E X : Scheme.{u}}
    (π : E ⟶ Spec (CommRingCat.of k))
    {ι : Type} [Fintype ι] (m : ι → (Spec (CommRingCat.of k) ⟶ E))
    (p : ι → k × k) (Q : ℕ → E.Modules) (u : X ⟶ E) : Prop :=
  let _ : E.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
  ∀ (D : ℕ) (n : ι → ℕ),
  let K : E.IdealSheafData := ∏ i, (m i).ker ^ n i
  let L := siteTensor ((Scheme.Modules.pullback u).obj (Q D)) (K.comap u).sheaf
  Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p (D+1))) ∧
    Module.finrank k Γ(L,⊤) = BiranII.planeDim n p (D+1) ∧
    Nonempty (Cohomology L 1 ≃ₗ[k] Cohomology (siteTensor (Q D) K.sheaf) 1) ∧
    ∃ e, represents p n D K (Q D) e

abbrev Plane (k : Type u) [Field k] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

abbrev ground (k : Type u) [Field k] : Plane k ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)

abbrev marks {k : Type u} [Field k] {ι : Type} (p : ι → k × k) (a : ι) :
    Spec (CommRingCat.of k) ⟶ Plane k :=
  actualPolynomialPlaneMark k (p a)

abbrev twist (k : Type u) [Field k] (D : ℕ) : (Plane k).Modules :=
  (Scheme.Modules.pullback (𝟙 (Plane k))).obj
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))

abbrev ordinary {k : Type u} [Field k] {ι : Type} [Fintype ι] (p : ι → k × k) :=
  OnStrictRees (ground k) (marks p) (fun a => actual_polynomial_plane_mark_over_ground k (p a))

theorem one_surface (k : Type u) [Field k]
    {ι : Type} [Fintype ι] (p : ι → k × k) (hp : Function.Injective p) :
    ordinary p (fun u => both (ground k) (marks p) p (twist k) u) := by
  classical
  let E := Plane k
  let π := ground k
  let m := marks p
  let _ : IsIntegral E := actual_native_standard_projective_plane_integral (k := k)
  have hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k)) :=
    fun a => actual_polynomial_plane_mark_over_ground k (p a)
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
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,all₀⟩ :=
    actual_polynomial_plane_ordinary_hZero_all_systems_fixed_native_X k p hp
  let _ : ∀ i, Algebra k (A i) := alg
  let _ : ∀ i, IsOpenImmersion (v i) := hOpen
  let I : (CategoryTheory.Limits.pullback π (originalParameterProjection k)).IdealSheafData :=
    ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := m) (hbase := hbase) i).ker
  let hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := m) (hbase := hbase) i).ker := rfl
  let _ : E.Over (Spec (CommRingCat.of k)) := ⟨π⟩
  have hGround' : (𝟙 E) ≫ Proj.toSpecCoeff (R := k) PP =
      CategoryTheory.over E (Spec (CommRingCat.of k)) := hGround
  let Zb := originalFirstGluedRees (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let proj := originalFirstGluedToProduct (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let Ipre : Zb.IdealSheafData := originalFirstPrebaseStrictSurfaceImageIdeal
    (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let u : Ipre.subscheme ⟶ E :=
    Ipre.subschemeι ≫ (proj ≫ CategoryTheory.Limits.pullback.fst π (originalParameterProjection k))
  let _ : Ipre.subscheme.Over (Spec (CommRingCat.of k)) := ⟨u ≫ π⟩
  have hProper := actual_original_first_glued_to_parameter_isProper_of_etale
    (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hE coord hEtale
  refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,fun D n => ?_⟩
  obtain ⟨⟨e⟩,_⟩ := actual_original_first_prebase_strict_weighted_HOne_comparison
    (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale n (Q D) (hQ D)
  obtain ⟨eLine⟩ := actual_original_first_prebase_strict_weighted_line_over_base
    (π := π) (A := fun i => (A i : Type u)) (v := v) (hv := hv)
    (I := I) (p := m) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) hProper coord hKer hEtale Finset.univ n (Q D)
  exact ⟨(all₀ D n).1,(all₀ D n).2,
    ⟨(cohomologyBaseLinearEquivOfIso k eLine.symm 1).trans e⟩,
    jet_boundary k D (𝟙 E) hGround' m p n hc hm hd (hQ D)⟩

end
end EPI.ActualNormalConnecting
