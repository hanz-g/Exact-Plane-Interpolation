import BiranIIOriginalFirstGlobalWeightedExceptionalIdeal
import BiranIIOriginalFirstNativeExceptionalTwistPowerIso
import BiranIIIdealModuleOpenRestriction

/-! The actual finite weighted original exceptional ideal, pulled back as a module along its true marked Rees open chart, is its actual native positive twisting power. This is not the extension of the ideal to a closed divisor. -/
namespace BiranII.OriginalFirstGlobalWeightedModuleOnChart
open BiranII.OriginalFirstGlobalWeightedExceptionalIdeal BiranII.OriginalFirstNativeExceptionalTwistPowerIso
open BiranII.IdealModuleOpenRestriction
open BiranII.OriginalFirstGlobalExceptionalIdeal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open reesAlgebra
open BiranII.OriginalFirstNativeExceptionalIdealSheaf BiranII.OriginalSurfaceAffineLabel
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

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Ki" i:arg =>
  (Scheme.Hom.ker (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i))

theorem actual_first_original_weighted_module_on_marked_rees
    (s : Finset ι) (weight : ι → ℕ) (i : ι) (hi : i ∈ s)
    (x : Option (Fin 2) → Polynomial (A i)) (hx : ∀ a, x a ∈ Jb i)
    (hJ : Ideal.span (Set.range x) = Jb i) :
    let L : (Zb).IdealSheafData := ∏ b ∈ s, ((Ki b).comap proj) ^ weight b
    let l : Proj (grade (Jb i)) ⟶ Zb := leg i
    Nonempty ((Scheme.Modules.pullback l).obj L.sheaf ≅
      Proj.twistingSheaf (grade (Jb i)) (weight i : ℤ)) := by
  intro L l
  have Hleg := actual_original_first_glued_chart_cartesian (π := π) (A := A)
    (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have hOpen : IsOpenImmersion l :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hleg
      (inferInstance : IsOpenImmersion ((tag i).baseOpen.ι))
  let _ : IsOpenImmersion l := hOpen
  have hw : L.comap l = firstNativeExceptionalIdealSheaf (Jb i) ^ weight i :=
    actual_first_weighted_exceptional_ideal_on_original_marked_rees
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) s weight i hi
  have hm : (L.comap l).sheaf = (firstNativeExceptionalIdealSheaf (Jb i) ^ weight i).sheaf :=
    congrArg (fun K : (Proj (grade (Jb i))).IdealSheafData => K.sheaf) hw
  exact ⟨actualIdealOpenPullbackIso L l ≪≫ eqToIso hm ≪≫
    (originalFirstNativeExceptionalTwistPowerIso (Jb i) x hx hJ (weight i)).symm⟩

end
end BiranII.OriginalFirstGlobalWeightedModuleOnChart
