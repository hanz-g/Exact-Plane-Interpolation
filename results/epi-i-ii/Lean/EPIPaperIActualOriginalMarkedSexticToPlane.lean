import EPIPaperIActualOriginalMarkedSexticFormsCover
import EPI.SeamProjComparison
import EPI.SeamLineSchemeGround

/-! Glue the degree-six homogeneous forms of the SAME original marked
sextic to a native morphism from binary Proj to its original labelled
plane. All overlaps are actual degree-zero localization overlaps.
Compatibility is a unit comparison of the three original projective
coordinate ratios, not equality just at closed points. -/
namespace EPI.Incidence.Coble.FirstNormalNativeLine
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization TopologicalSpace
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble
open EPI.Incidence.Coble.ProjCoordinates
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K] (e : FieldOfDefinition →+* K)
abbrev markedBinaryGrade := homogeneousSubmodule (Fin 2) K
abbrev markedSexticForm (i : Fin 3) := EPI.Incidence.Image.V (point e) i
theorem markedSexticForm_grade (i : Fin 3) : markedSexticForm K e i ∈ markedBinaryGrade K 6 :=
  EPI.Incidence.Image.V_degree (point e) i
abbrev MarkedSexticFormChart (i : Fin 3) := Away (markedBinaryGrade K) (markedSexticForm K e i)
def markedSexticFormRatio (i j : Fin 3) : MarkedSexticFormChart K e i :=
  Away.mk (markedBinaryGrade K) (markedSexticForm_grade K e i) 1 (markedSexticForm K e j)
    (by simpa only [one_smul] using markedSexticForm_grade K e j)
theorem markedSexticFormRatio_self (i : Fin 3) : markedSexticFormRatio K e i i = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [markedSexticFormRatio, Away.val_mk, HomogeneousLocalization.val_one]
  simp only [pow_one, Localization.mk_self_mk]

abbrev markedSexticSourceChart (i : Fin 3) :
    Spec (CommRingCat.of (MarkedSexticFormChart K e i)) ⟶ Proj (markedBinaryGrade K) :=
  Proj.awayι (markedBinaryGrade K) (markedSexticForm K e i) (markedSexticForm_grade K e i) (by decide)
instance (i : Fin 3) : IsOpenImmersion (markedSexticSourceChart K e i) := inferInstanceAs
  (IsOpenImmersion (Proj.awayι (markedBinaryGrade K) (markedSexticForm K e i)
    (markedSexticForm_grade K e i) (by decide : 0 < 6)))

def markedSexticAffineCoordinates (i : Fin 3) :
    MvPolynomial (Fin 2) K →ₐ[K] MarkedSexticFormChart K e i :=
  aeval (fun j => markedSexticFormRatio K e i (i.succAbove j))
theorem marked_sextic_affine_coordinate_entry (i j : Fin 3) :
    markedSexticAffineCoordinates K e i (ProjCoordinates.coords K i j) = markedSexticFormRatio K e i j := by
  induction j using Fin.succAboveCases i with
  | x => rw [ProjCoordinates.pivot, map_one, markedSexticFormRatio_self]
  | p k => rw [ProjCoordinates.free, markedSexticAffineCoordinates, aeval_X]
abbrev markedSexticPlaneChart (i : Fin 3) :
    Spec (CommRingCat.of (MarkedSexticFormChart K e i)) ⟶ ProjCoordinates.space K 2 :=
  projective i (markedSexticAffineCoordinates K e i)

private abbrev pairDen (i j : Fin 3) :=
  markedSexticForm K e i * markedSexticForm K e j
private abbrev PairChart (i j : Fin 3) := Away (markedBinaryGrade K) (pairDen K e i j)
private def leftAlg (i j : Fin 3) : MarkedSexticFormChart K e i →ₐ[K] PairChart K e i j :=
  { awayMap (markedBinaryGrade K) (markedSexticForm_grade K e j) rfl with
    commutes' := fun r => awayMap_algebraMap (𝒜 := markedBinaryGrade K) (markedSexticForm_grade K e j) rfl r }
private def rightAlg (i j : Fin 3) : MarkedSexticFormChart K e j →ₐ[K] PairChart K e i j :=
  { awayMap (markedBinaryGrade K) (markedSexticForm_grade K e i)
    (show pairDen K e i j = markedSexticForm K e j * markedSexticForm K e i from mul_comm _ _) with
    commutes' := fun r => awayMap_algebraMap (𝒜 := markedBinaryGrade K) (markedSexticForm_grade K e i)
      (show pairDen K e i j = markedSexticForm K e j * markedSexticForm K e i from mul_comm _ _) r }
private theorem left_val (i j k : Fin 3) :
    (leftAlg K e i j (markedSexticFormRatio K e i k)).val =
      Localization.mk (markedSexticForm K e k * markedSexticForm K e j)
        (⟨pairDen K e i j,⟨1,pow_one _⟩⟩ : Submonoid.powers (pairDen K e i j)) := by
  change (awayMap (markedBinaryGrade K) (markedSexticForm_grade K e j) rfl
    (markedSexticFormRatio K e i k)).val = _
  simp only [markedSexticFormRatio,HomogeneousLocalization.awayMap_mk,Away.val_mk,pow_one]
private theorem right_val (i j k : Fin 3) :
    (rightAlg K e i j (markedSexticFormRatio K e j k)).val =
      Localization.mk (markedSexticForm K e k * markedSexticForm K e i)
        (⟨pairDen K e i j,⟨1,pow_one _⟩⟩ : Submonoid.powers (pairDen K e i j)) := by
  change (awayMap (markedBinaryGrade K) (markedSexticForm_grade K e i)
    (show pairDen K e i j = markedSexticForm K e j * markedSexticForm K e i from mul_comm _ _)
    (markedSexticFormRatio K e j k)).val = _
  simp only [markedSexticFormRatio,HomogeneousLocalization.awayMap_mk,Away.val_mk,pow_one]
private theorem overlap_ratio (i j k : Fin 3) :
    leftAlg K e i j (markedSexticFormRatio K e i k) *
      rightAlg K e i j (markedSexticFormRatio K e j i) =
      rightAlg K e i j (markedSexticFormRatio K e j k) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul,left_val,right_val,right_val,Localization.mk_mul,
    Localization.mk_eq_mk_iff,Localization.r_iff_exists]
  refine ⟨1,?_⟩
  simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul]
  change pairDen K e i j * ((markedSexticForm K e k * markedSexticForm K e j) *
    (markedSexticForm K e i * markedSexticForm K e i)) =
      (pairDen K e i j * pairDen K e i j) * (markedSexticForm K e k * markedSexticForm K e i)
  change (markedSexticForm K e i * markedSexticForm K e j) *
    ((markedSexticForm K e k * markedSexticForm K e j) *
      (markedSexticForm K e i * markedSexticForm K e i)) =
    ((markedSexticForm K e i * markedSexticForm K e j) *
      (markedSexticForm K e i * markedSexticForm K e j)) *
      (markedSexticForm K e k * markedSexticForm K e i)
  ring

theorem marked_sextic_plane_charts_compatible (i j : Fin 3) :
    pullback.fst (markedSexticSourceChart K e i) (markedSexticSourceChart K e j) ≫
      markedSexticPlaneChart K e i =
    pullback.snd (markedSexticSourceChart K e i) (markedSexticSourceChart K e j) ≫
      markedSexticPlaneChart K e j := by
  apply Proj.pullback_fst_awayι_comp_eq_snd_comp (𝒜 := markedBinaryGrade K)
    (markedSexticForm_grade K e i) (by decide : 0 < 6)
    (markedSexticForm_grade K e j) (by decide : 0 < 6)
  let L := leftAlg K e i j
  let R := rightAlg K e i j
  let φ := markedSexticAffineCoordinates K e i
  let ψ := markedSexticAffineCoordinates K e j
  change LineScheme.pull L ≫ (LineScheme.pull φ ≫ inclusion K i) =
    LineScheme.pull R ≫ (LineScheme.pull ψ ≫ inclusion K j)
  simp only [← Category.assoc,← LineScheme.pull_comp]
  change projective i (L.comp φ) = projective j (R.comp ψ)
  have h :
      L (markedSexticFormRatio K e i j) * R (markedSexticFormRatio K e j i) = 1 := by
    exact (overlap_ratio K e i j j).trans
      (by rw [markedSexticFormRatio_self,map_one])
  let c : (PairChart K e i j)ˣ :=
    ⟨R (markedSexticFormRatio K e j i), L (markedSexticFormRatio K e i j),
      (mul_comm _ _).trans h, h⟩
  apply (ProjCoordinates.proportional i (L.comp φ) j (R.comp ψ)).mpr
  refine ⟨c,fun k => ?_⟩
  change R (markedSexticAffineCoordinates K e j (ProjCoordinates.coords K j k)) =
    R (markedSexticFormRatio K e j i) * L
      (markedSexticAffineCoordinates K e i (ProjCoordinates.coords K i k))
  rw [marked_sextic_affine_coordinate_entry,marked_sextic_affine_coordinate_entry,mul_comm]
  exact (overlap_ratio K e i j k).symm

variable [CharZero K]
def markedSexticActualCover : (Proj (markedBinaryGrade K)).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 3)
    (fun i => Spec (CommRingCat.of (MarkedSexticFormChart K e i)))
    (markedSexticSourceChart K e)
    (fun x => by
      have h : x ∈ ⨆ i : Fin 3, Proj.basicOpen (markedBinaryGrade K) (markedSexticForm K e i) :=
        (actual_original_marked_sextic_forms_cover K e).2.ge (Opens.mem_top x)
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
      have hi' : x ∈ (markedSexticSourceChart K e i).opensRange := by
        rw [Proj.opensRange_awayι]
        exact hi
      exact ⟨i,hi'⟩)
    (fun _ => inferInstance)

def actualOriginalMarkedSexticToPlane :
    Proj (markedBinaryGrade K) ⟶ ProjCoordinates.space K 2 :=
  (markedSexticActualCover K e).glueMorphisms (markedSexticPlaneChart K e)
    (marked_sextic_plane_charts_compatible K e)

theorem actual_original_marked_sextic_to_plane_chart (i : Fin 3) :
    markedSexticSourceChart K e i ≫ actualOriginalMarkedSexticToPlane K e =
      markedSexticPlaneChart K e i :=
  (markedSexticActualCover K e).ι_glueMorphisms (markedSexticPlaneChart K e)
    (marked_sextic_plane_charts_compatible K e) i

theorem actual_original_marked_sextic_to_plane_ground :
    actualOriginalMarkedSexticToPlane K e ≫ ProjCoordinates.ground K 2 =
      ProjCoordinates.ground K 1 := by
  apply Scheme.Cover.hom_ext (markedSexticActualCover K e)
  intro i
  change Fin 3 at i
  change markedSexticSourceChart K e i ≫ (actualOriginalMarkedSexticToPlane K e ≫ ProjCoordinates.ground K 2) =
    markedSexticSourceChart K e i ≫ ProjCoordinates.ground K 1
  have hChart : markedSexticSourceChart K e i ≫ actualOriginalMarkedSexticToPlane K e =
      markedSexticPlaneChart K e i := actual_original_marked_sextic_to_plane_chart K e i
  calc
    _ = (markedSexticSourceChart K e i ≫ actualOriginalMarkedSexticToPlane K e) ≫
        ProjCoordinates.ground K 2 := (Category.assoc _ _ _).symm
    _ = markedSexticPlaneChart K e i ≫ ProjCoordinates.ground K 2 :=
      congrArg (fun f => f ≫ ProjCoordinates.ground K 2) hChart
    _ = _ := by
      change (LineScheme.pull (markedSexticAffineCoordinates K e i) ≫ inclusion K i) ≫
          ProjCoordinates.ground K 2 = _
      rw [Category.assoc,ProjCoordinates.inclusion_base,ProjCoordinates.ground,Proj.awayι_toSpecCoeff]
      exact LineScheme.over_field (markedSexticAffineCoordinates K e i)

end
end EPI.Incidence.Coble.FirstNormalNativeLine
