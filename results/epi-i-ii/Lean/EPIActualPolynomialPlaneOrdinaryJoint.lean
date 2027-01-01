import EPIActualPolynomialPlaneOrdinaryHZeroAllSystems
import EPICobleOriginalPlaneExactBinomialSquareEvaluation
import EPICobleVeryGeneralSystemsFamily
import EPISharedUniversalAtSitesGenericSpecialization
import EPIPellThrough8207

/-! Paper I, Theorem A in the verified ranges. Choose the ten points and one strict Rees surface
first. Neither is chosen anew for any degree, vector of weights or certificate. The stronger
arbitrary weight statement transfers each individual generic result to this X. -/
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

open BiranII EPIShared.ActualAtSitesMatrix EPI.CobleVeryGeneralSystems
open EPI.CobleOriginalPlaneExactSquareEvaluation

theorem planeDim_universal_eq_genericDim
    (k : Type u) [Field k] [CharZero k] {ι : Type v} [Fintype ι] (n : ι → ℕ) (D : ℕ) :
    planeDim n (universalGenericMarks k (ι := ι)) D = genericDim n D := by
  obtain ⟨p,_,hp⟩ := minimum_exists k n D
  exact Nat.le_antisymm
    ((planeDim_universal_generic_le_field_extension k (RingHom.id k) p n D).trans_eq hp)
    (genericDim_le n _ D)

theorem exact_on_universal_roster
    {k : Type u} [Field k] {ι : Type v} [Fintype ι] {n : ι → ℕ} {D : ℕ}
    (p : ι → k × k) (h : planeDim n p D = genericDim n D)
    (he : genericExact k n D) : planeExact n p D := by
  obtain ⟨q,_,hq⟩ := generic_witness he
  exact Nat.le_antisymm (h.le.trans ((genericDim_le n q D).trans_eq hq)) (space_lower _ _ _)

/-- Numerical information attached to the H⁰ of the indicated line on one X. -/
def OrdinaryTenProfile (k : Type u) [Field k] (p : Fin 10 → k × k)
    (D : ℕ) (n : Fin 10 → ℕ) (r : ℕ) : Prop :=
  r = genericDim n (D+1) ∧
  (genericExact k n (D+1) →
    r = (D+2).choose 2 - jetLength n ∧
    ((D+2).choose 2 = jetLength n →
      ∃ e : Lower k (D+1) ≃ₗ[k] Targets k n, e.toLinearMap = atSites n p (D+1))) ∧
  ((∑ i, n i) ≠ 0 → 721 * D ≤ 228 * ∑ i, n i → r = 0) ∧
  (∀ m, n ≤ (fun _ => m) → 721 * m + 38 ≤ 228 * D →
    Function.Surjective (atSites n p (D+1)) ∧ r = (D+2).choose 2 - jetLength n) ∧
  ∀ m, n = (fun _ => m) → (m ≤ 8207 ∨ 721 * D ≤ 2280 * m ∨ 721 * m + 38 ≤ 228 * D) →
    r = (D+2).choose 2 - 10*(m+1).choose 2 ∧
    ((D+2).choose 2 = 10*(m+1).choose 2 →
      ∃ e : Lower k (D+1) ≃ₗ[k] Targets k n, e.toLinearMap = atSites n p (D+1))

theorem ordinary_ten_profile_of_minimal {k : Type u} [Field k] [CharZero k]
    (p : Fin 10 → k × k) (D : ℕ) (n : Fin 10 → ℕ) (r : ℕ)
    (hp : planeDim n p (D+1) = genericDim n (D+1)) (hr : r = planeDim n p (D+1)) :
    OrdinaryTenProfile k p D n r := by
  refine ⟨hr.trans hp,fun he => ?_,fun nz le =>
    (hr.trans hp).trans (EPI.PlaneProduct.weighted_closed n nz le),?_,?_⟩
  · have e := exact_on_universal_roster p hp he
    rw [← original_plane_tri_eq_binomial (D+1)]
    exact ⟨hr.trans e, fun h => actual_atSites_linearEquiv_of_exact_square n p _ h e⟩
  · intro m hn hm
    obtain ⟨q,inj,he⟩ := minimum_exists k (EPI.TenSmall.orders m) (D+1)
    have hq := EPI.Roster.Direct.on_ten k inj (he.trans (EPI.Roster.Upper.cone hm))
    have hsur := EPI.Ten.VeryGeneral.onto hq (EPI.Roster.Upper.cone_positive hm) hn
    have e := exact_on_universal_roster p hp
      (generic_of_one n q _ (planeExact_of_surjective hsur))
    rw [← original_plane_tri_eq_binomial (D+1)]
    have h := LinearMap.finrank_le_finrank_of_surjective hsur
    rw [target_dimension,lower_dimension] at h
    exact ⟨space_onto _ _ _ h e,hr.trans e⟩
  intro m hn hm
  subst n
  have he : genericExact k (fun _ : Fin 10 => m) (D+1) :=
    hm.elim (fun l => EPI.Roster.Five.Window8207.certified.generic k l _)
      (fun l => EPI.Ten.generic_of_pell_range k (.inr l))
  have e := exact_on_universal_roster p hp he
  exact ⟨hr.trans (original_ten_equal_planeExact_binomial p D m e),
    original_ten_equal_evaluation_iso_of_exact_chi_zero p D m e⟩

def OrdinaryTenSystemsOnOneSurface
    (k : Type u) [Field k] {E : Scheme.{u}}
    (π : E ⟶ Spec (CommRingCat.of k))
    (m : (Fin 10) → (Spec (CommRingCat.of k) ⟶ E))
    (p : (Fin 10) → k × k)
    (hbase : ∀ a, m a ≫ π = 𝟙 (Spec (CommRingCat.of k)))
    (Q : ℕ → E.Modules) : Prop :=
    ∃ (A : (Fin 10) → CommRingCat.{u}) (alg : ∀ i, Algebra k (A i)),
      let _ : ∀ i, Algebra k (A i) := alg
      ∃ (v : ∀ i, Spec (A i) ⟶ E)
        (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
        (hOpen : ∀ i, IsOpenImmersion (v i)) (owns : ∀ i, Set.range (m i) ⊆ Set.range (v i)),
        let _ : ∀ i, IsOpenImmersion (v i) := hOpen
        ∃ (coord : ∀ i, MvPolynomial (Fin 2) k →ₐ[k] A i)
          (avoid : ∀ i l : (Fin 10), l ≠ i → Disjoint (Set.range (v i)) (Set.range (m l)))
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
          ∀ (D : ℕ) (n : (Fin 10) → ℕ),
          let K : E.IdealSheafData := ∏ a ∈ (Finset.univ : Finset (Fin 10)), ((m a).ker)^n a
          let H := K.comap u
          let L := siteTensor ((Scheme.Modules.pullback u).obj (Q D)) H.sheaf
          Nonempty (Γ(L,⊤) ≃ₗ[k] LinearMap.ker (BiranII.atSites n p (D+1))) ∧
          Module.finrank k Γ(L,⊤) = BiranII.planeDim n p (D+1) ∧
          OrdinaryTenProfile k p D n (Module.finrank k Γ(L,⊤))

/-- The same ordered ten points, the same ordinary surface and all degrees and orders. -/
def TenPointSystems (k : Type u) [Field k] (p : Fin 10 → k × k) : Prop :=
    Function.Injective (fun i => (p i).1) ∧
      Function.Injective p ∧
      (∀ (n : Fin 10 → ℕ) (d : ℕ),
        planeDim n p d = planeDim n (universalGenericMarks k (ι := Fin 10)) d) ∧
    OrdinaryTenSystemsOnOneSurface k
      (Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
      (fun a => actualPolynomialPlaneMark k (p a)) p
      (fun a => actual_polynomial_plane_mark_over_ground k (p a))
      (fun D => (Scheme.Modules.pullback
        (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)))).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ)))

theorem ten_point_systems_of_maximal_rank {k : Type u} [Field k] [CharZero k]
    (p : Fin 10 → k × k) (hx : Function.Injective (fun i => (p i).1))
    (hm : ∀ (n : Fin 10 → ℕ) (d : ℕ), planeDim n p d = genericDim n d) :
    TenPointSystems k p := by
  have hp : Function.Injective p := fun _ _ h => hx (congrArg Prod.fst h)
  have hu : ∀ (n : Fin 10 → ℕ) (d : ℕ),
      planeDim n p d = planeDim n (universalGenericMarks k (ι := Fin 10)) d :=
    fun n d => (hm n d).trans (planeDim_universal_eq_genericDim k n d).symm
  refine ⟨hx,hp,hu,?_⟩
  obtain ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,h⟩ :=
    actual_polynomial_plane_ordinary_hZero_all_systems_fixed_native_X k p hp
  refine ⟨A,alg,v,hv,hOpen,owns,coord,avoid,hEtale,hKer,?_⟩
  intro I hI Zb proj Ipre overE g overX D n
  obtain ⟨e,hr⟩ := h D n
  exact ⟨e,hr,ordinary_ten_profile_of_minimal p D n _
    (hm n (D+1)) hr⟩

/-- A countable family of proper hypersurfaces in the affine chart. Outside
their union the assertion holds for every tuple, including over extension
fields. No uncountability is needed for this universal implication. -/
theorem original_very_general_ten_point_surfaces (k : Type u) [Field k] [CharZero k] :
    ∃ f : SystemIndex (Fin 10) → GenericMarkRing k (ι := Fin 10),
      (∀ j, f j ≠ 0) ∧
      Dense {x : PrimeSpectrum (GenericMarkRing k (ι := Fin 10)) |
        ∀ j, x ∈ PrimeSpectrum.basicOpen (f j)} ∧
      ∀ (L : Type u) [Field L] [CharZero L] (e : k →+* L) (p : Fin 10 → L × L),
        (∀ j, MvPolynomial.eval₂Hom e (components p) (f j) ≠ 0) →
        TenPointSystems L p := by
  obtain ⟨f,hf,h⟩ := marked_systems_exceptional_family k (Fin 10)
  refine ⟨f,hf,dense_simultaneous_locus f hf,?_⟩
  intro L _ _ e p hp
  obtain ⟨hx,_,hm⟩ := h L e p hp
  exact ten_point_systems_of_maximal_rank p hx (fun n d =>
    (hm n d).trans (planeDim_universal_eq_genericDim k n d))

theorem original_ten_point_surface_with_extra_conditions
    {k : Type u} [Field k] [CharZero k] [Uncountable k] {J : Type v} [Countable J]
    (g : J → GenericMarkRing k (ι := Fin 10)) (hg : ∀ j, g j ≠ 0) :
    ∃ p : Fin 10 → k × k, TenPointSystems k p ∧
      ∀ j, MvPolynomial.eval (components p) (g j) ≠ 0 := by
  obtain ⟨f,hf,_,h⟩ := original_very_general_ten_point_surfaces k
  obtain ⟨p,hp,hg'⟩ := avoid_additional_tests f hf g hg
  exact ⟨p,h k (RingHom.id k) p hp,hg'⟩

theorem original_one_ordinary_ten_point_surface
    (k : Type u) [Field k] [CharZero k] [Uncountable k] :
    ∃ p : Fin 10 → k × k, Function.Injective (fun i => (p i).1) ∧
      Function.Injective p ∧
      (∀ (n : Fin 10 → ℕ) (d : ℕ),
        planeDim n p d = planeDim n (universalGenericMarks k (ι := Fin 10)) d) ∧
    OrdinaryTenSystemsOnOneSurface k
      (Proj.toSpecCoeff (R := k) (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k))
      (fun a => actualPolynomialPlaneMark k (p a)) p
      (fun a => actual_polynomial_plane_mark_over_ground k (p a))
      (fun D => (Scheme.Modules.pullback
        (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)))).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k) (D : ℤ))) := by
  obtain ⟨p,hp,_⟩ := original_ten_point_surface_with_extra_conditions
    (k := k) (fun _ : Unit => 1) (fun _ => one_ne_zero)
  exact ⟨p,hp⟩

end
end EPI.ActualPolynomialPlaneOrdinaryHZeroAllSystems
