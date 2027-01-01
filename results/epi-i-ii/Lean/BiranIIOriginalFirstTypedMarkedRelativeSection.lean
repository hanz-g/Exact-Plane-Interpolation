import BiranIIOriginalFirstGluedMarkedChartParameter
import BiranIIOriginalFirstGluedRelativeSectionClosed

/-! Contact the actual marked Rees chart by an already typed arrow,
then form its section over the one true structural arrow. The two
input equalities are precisely the physical lift projection and the
whole original parameter comparison, rather than a reindexed base ring. -/
namespace BiranII.OriginalFirstTypedMarkedRelativeSection
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstReesGraphTauLift reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))

open BiranII.OriginalFirstGluedRelativeGraphSection
open BiranII.OriginalFirstGluedMarkedChartParameter BiranII.OriginalFirstGluedRelativeSectionClosed
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))


local notation "Param" => Spec (CommRingCat.of (Polynomial k))
local notation "Pchart" i:arg => (Proj (grade (Jb i)))
local notation "Pcoeff" i:arg => (Spec (CommRingCat.of (Polynomial (A i))))
local notation "qchart" i:arg => (Proj.toSpecCoeff (R := Polynomial (A i)) (grade (Jb i)))
local notation "apar" i:arg => (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k (A i)))))

theorem actual_original_first_typed_marked_over_parameter (i : ι) {S : Scheme.{u}}
    (l : S ⟶ Pchart i) (g : S ⟶ Pcoeff i) (μ : S ⟶ Param)
    (hl : l ≫ qchart i = g) (hg : g ≫ apar i = μ) :
    (l ≫ leg i) ≫ Pu = μ :=
  (Category.assoc l (leg i) Pu).trans
    ((congrArg (l ≫ ·) (actual_original_first_glued_marked_chart_parameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i)).trans
      ((Category.assoc l (qchart i) (apar i)).symm.trans ((congrArg (· ≫ apar i) hl).trans hg)))

def originalFirstTypedMarkedRelativeSection (i : ι) {S : Scheme.{u}}
    (l : S ⟶ Pchart i) (g : S ⟶ Pcoeff i) (μ : S ⟶ Param)
    (hl : l ≫ qchart i = g) (hg : g ≫ apar i = μ) :
    S ⟶ pullback Pu μ :=
  pullback.lift (l ≫ leg i) (𝟙 S)
    ((actual_original_first_typed_marked_over_parameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i l g μ hl hg).trans (Category.id_comp μ).symm)

theorem actual_original_first_typed_marked_relative_projections (i : ι) {S : Scheme.{u}}
    (l : S ⟶ Pchart i) (g : S ⟶ Pcoeff i) (μ : S ⟶ Param)
    (hl : l ≫ qchart i = g) (hg : g ≫ apar i = μ) :
    (originalFirstTypedMarkedRelativeSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i l g μ hl hg) ≫ pullback.fst Pu μ = l ≫ leg i ∧
    (originalFirstTypedMarkedRelativeSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i l g μ hl hg) ≫ pullback.snd Pu μ = 𝟙 S :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

theorem actual_original_first_typed_marked_relative_closed [IsSeparated π] (i : ι) {S : Scheme.{u}}
    (l : S ⟶ Pchart i) (g : S ⟶ Pcoeff i) (μ : S ⟶ Param)
    (hl : l ≫ qchart i = g) (hg : g ≫ apar i = μ) :
    IsClosedImmersion (originalFirstTypedMarkedRelativeSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i l g μ hl hg) := by
  let B : Scheme.{u} := pullback Pu μ
  let m : S ⟶ B := originalFirstTypedMarkedRelativeSection (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i l g μ hl hg
  let b : B ⟶ S := pullback.snd Pu μ
  let _ : IsSeparated Pu := actual_original_glued_first_to_parameter_separated (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns)
  let _ : IsSeparated b := IsSeparated.instSndScheme Pu μ
  have h : m ≫ b = 𝟙 S := (actual_original_first_typed_marked_relative_projections (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) i l g μ hl hg).2
  let _ : IsClosedImmersion (m ≫ b) := by
    rw [h]
    infer_instance
  exact IsClosedImmersion.of_comp m b

end
end BiranII.OriginalFirstTypedMarkedRelativeSection
