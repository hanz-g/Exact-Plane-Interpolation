import BiranIIOriginalFirstMarkedRangeCartesian
import BiranIINativeFlatPulledReesCharts

/-! Entire actual original first marked/off-center chart cover
after the same specified flat affine coefficient pullback.
Keeps the original center I, literal affine ranges and actual
canonical native Rees projections without a new choice of marks. -/
namespace BiranII.OriginalFirstFlatPulledChartRoster
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open BiranII.OriginalFirstMarkedRangeCartesian BiranII.NativeFlatPulledReesCharts BiranII.NativeFlatPulledAffineChart
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstCenterRangeReesProj reesAlgebra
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

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))


theorem actual_original_first_flat_pulled_chart_roster
    {S : Scheme.{u}} (ρ : S ⟶ Xb) [Flat ρ] [IsAffineHom ρ] :
    let U (i : ι) := originalFirstCenterAffineRange (v := v i) (π := π) (hv := hv i)
    let Q (i : ι) := nativeFlatPulledAffineChart ρ (U i)
    let J (i : ι) := (I.ideal (U i)).map (Q i).coeff.hom
    let j (i : ι) := (Q i).V.property.fromSpec
    let W' := ρ ⁻¹ᵁ Wb
    let T := pullback proj ρ
    let u := pullback.snd proj ρ
    ∃ (off' : W'.toScheme ⟶ T)
      (m : ∀ i, Proj (grade (J i)) ⟶ T),
      IsPullback (𝟙 W'.toScheme) off' W'.ι u ∧
      (∀ i, IsPullback (Proj.toSpecCoeff (grade (J i))) (m i) (j i) u) ∧
      W' ⊔ (⨆ i, @Scheme.Hom.opensRange _ _ (j i)
        (IsAffineOpen.isOpenImmersion_fromSpec (show IsAffineOpen (Q i).V.val from (Q i).V.property))) = ⊤ := by
  classical
  intro U Q J j W' T u
  let _ : ∀ i, IsOpenImmersion (j i) := fun i =>
    IsAffineOpen.isOpenImmersion_fromSpec (show IsAffineOpen (Q i).V.val from (Q i).V.property)
  let offTag := FirstCenterTag.off (U := Ub) (W := Wb) Wb le_rfl
  let off : (Wb).toScheme ⟶ Zb :=
    originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) offTag
  have Hoff : IsPullback (𝟙 (Wb).toScheme) off (Wb).ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) offTag
  obtain ⟨off',_h₁,_h₂,Hoff'⟩ := actual_native_pulled_rees_off_chart ρ proj Wb off Hoff
  let l₀ (i : ι) : Proj (grade (I.ideal (U i))) ⟶ Zb :=
    (originalFirstRangeReesProjIso (v := v i) (π := π) (hv := hv i) (I := I)).inv ≫ leg i
  have H (i : ι) : IsPullback (Proj.toSpecCoeff (grade (I.ideal (U i)))) (l₀ i)
      (U i).property.fromSpec proj :=
    actual_original_first_marked_range_cartesian
      (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv) (I := I)
      (hI := hI) (avoid := avoid) (owns := owns) i
  have HM (i : ι) : ∃ m : Proj (grade (J i)) ⟶ T,
      IsPullback (Proj.toSpecCoeff (grade (J i))) m (j i) u := by
    obtain ⟨m,_h₁,_h₂,Hm⟩ :=
      actual_native_flat_pulled_rees_marked_chart ρ proj I (U i) (Q i) (l₀ i) (H i)
    exact ⟨m,Hm⟩
  choose m Hm using HM
  have hRange (i : ι) : (j i).opensRange = ρ ⁻¹ᵁ (U i).val :=
    (TopologicalSpace.Opens.ext ((Scheme.Hom.coe_opensRange (j i)).trans
      (Q i).V.property.range_fromSpec)).trans (Q i).preimage_eq
  have hCover : Wb ⊔ (⨆ i, (U i).val) = ⊤ := by
    rcases isEmpty_or_nonempty ι with h₀ | hn
    · let _ : IsEmpty ι := h₀
      have hi : I = ⊤ := hI.trans (top_le_iff.mp (le_iInf fun i => isEmptyElim i))
      have hw : Wb = ⊤ := by
        apply top_le_iff.mp
        intro x _
        change x ∉ (I.support : Set ↥(Xb))
        rw [hi,Scheme.IdealSheafData.support_top]
        change x ∉ (∅ : Set ↥(Xb))
        simp
      rw [hw]
      exact top_le_iff.mp le_sup_left
    · let _ : Nonempty ι := hn
      exact actual_absolute_first_center_cover (π := π) (A := A) (v := v) (hv := hv) (I := I)
        (p := p) (hbase := hbase) (hI := hI) (owns := owns)
  have hCov : W' ⊔ (⨆ i, (j i).opensRange) = ⊤ := by
    change ρ ⁻¹ᵁ Wb ⊔ (⨆ i, (j i).opensRange) = ⊤
    rw [show (fun i => (j i).opensRange) = (fun i => ρ ⁻¹ᵁ (U i).val) from funext hRange,
      ← Scheme.Hom.preimage_iSup,← Scheme.Hom.preimage_sup,hCover,Scheme.Hom.preimage_top]
  exact ⟨off',m,Hoff',Hm,hCov⟩

end
end BiranII.OriginalFirstFlatPulledChartRoster
