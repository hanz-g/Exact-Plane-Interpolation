import BiranIIOriginalFirstReesAwayParameterBaseChange
import BiranIIOriginalFormalFractionParameter
/-! Genuine original first Rees generic fibre: the actual parameter is X in
the fraction field and off the true original center. Both projections preserved
(including empty roster using the same off chart). -/
namespace BiranII.OriginalFirstFormalGenericFibre
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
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

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "τX" => (pullback.snd π (originalParameterProjection k))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open BiranII.OriginalFirstCenterRelativeSourceDiagram

local notation "offTag" => (FirstCenterTag.off (U := Ub) (W := Wb) Wb le_rfl)
local notation "offβ" => (originalFirstGluedChart (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) offTag)



open BiranII.OriginalFirstReesAwayParameterBaseChange BiranII.OriginalFormalFractionParameter
local notation "L" => (FractionRing (PowerSeries k))
local notation "gk" => (Spec.map (CommRingCat.ofHom (algebraMap k L)))
local notation "gτ" => (formalFractionParameter k)
local notation "YL" => (pullback π gk)

theorem actual_original_first_formal_generic_fibre_iso :
    ∃ e : pullback Pu gτ ≅ YL,
      e.hom ≫ pullback.snd π gk = pullback.snd Pu gτ ∧
      e.hom ≫ pullback.fst π gk =
        pullback.fst Pu gτ ≫ proj ≫ pullback.fst π (originalParameterProjection k) := by
  classical
  let ρ : YL ⟶ Xb :=
    pullback.lift (pullback.fst π gk) (pullback.snd π gk ≫ gτ) (by
      rw [Category.assoc,actual_formal_fraction_parameter_over_ground k,pullback.condition])
  have hfst : ρ ≫ pullback.fst π (originalParameterProjection k) = pullback.fst π gk :=
    pullback.lift_fst _ _ _
  have hsnd : ρ ≫ τX = pullback.snd π gk ≫ gτ := pullback.lift_snd _ _ _
  have Houter : IsPullback (ρ ≫ pullback.fst π (originalParameterProjection k))
      (pullback.snd π gk) π (gτ ≫ originalParameterProjection k) := by
    rw [hfst,actual_formal_fraction_parameter_over_ground k]
    exact IsPullback.of_hasPullback π gk
  have Hρ : IsPullback ρ (pullback.snd π gk) τX gτ :=
    Houter.of_right hsnd (IsPullback.of_hasPullback π (originalParameterProjection k))
  have hiso : IsIso (pullback.snd proj ρ) := by
    by_cases hne : Nonempty ι
    · let _ : Nonempty ι := hne
      apply actual_original_first_rees_basechange_away_parameter_isIso
        (π := π) (p := p) (hbase := hbase) (A := A) (v := v) (hv := hv)
        (I := I) (hI := hI) (avoid := avoid) (owns := owns) ρ
      rw [hsnd,Set.disjoint_left]
      rintro _ ⟨x,rfl⟩ hy
      apply Set.disjoint_left.mp (actual_formal_fraction_parameter_away k) _ hy
      exact ⟨pullback.snd π gk x, rfl⟩
    · let _ : IsEmpty ι := not_nonempty_iff.mp hne
      have htop : I = ⊤ := by
        rw [hI]
        exact top_unique (le_iInf fun i => isEmptyElim i)
      let W : (Xb).Opens := Wb
      let β : W.toScheme ⟶ Zb := offβ
      have Hβ : IsPullback (𝟙 W.toScheme) β W.ι proj :=
        actual_original_first_glued_chart_cartesian
          (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
          (hI := hI) (avoid := avoid) (owns := owns) offTag
      have hRange : Set.range ρ ⊆ Set.range W.ι := by
        rintro _ ⟨a,rfl⟩
        apply Scheme.Hom.mem_opensRange.mp
        rw [W.opensRange_ι]
        change ρ a ∉ I.support
        rw [htop,Scheme.IdealSheafData.support_top]
        exact fun h => h
      let l := IsOpenImmersion.lift W.ι ρ hRange
      have hl : l ≫ W.ι = ρ := IsOpenImmersion.lift_fac W.ι ρ hRange
      have H : IsPullback (l ≫ β) (𝟙 YL) proj ρ := by
        rw [← hl]
        exact (IsPullback.of_id_snd (f := l)).paste_horiz Hβ.flip
      let e : YL ≅ pullback proj ρ := H.isoPullback
      have he : e.hom ≫ pullback.snd proj ρ = 𝟙 YL := H.isoPullback_hom_snd
      have he' : pullback.snd proj ρ = e.inv :=
        (cancel_epi e.hom).mp (he.trans e.hom_inv_id.symm)
      exact he'.symm ▸ (inferInstance : IsIso e.inv)
  let _ : IsIso (pullback.snd proj ρ) := hiso
  have H : IsPullback (pullback.fst proj ρ)
      (pullback.snd proj ρ ≫ pullback.snd π gk) Pu gτ :=
    (IsPullback.of_hasPullback proj ρ).paste_vert Hρ
  let e := H.isoPullback.symm ≪≫ asIso (pullback.snd proj ρ)
  refine ⟨e,?_,?_⟩
  · change (H.isoPullback.inv ≫ pullback.snd proj ρ) ≫ pullback.snd π gk = _
    exact (Category.assoc _ _ _).trans H.isoPullback_inv_snd
  · change (H.isoPullback.inv ≫ pullback.snd proj ρ) ≫ pullback.fst π gk = _
    have hComp : pullback.snd proj ρ ≫ pullback.fst π gk =
        pullback.fst proj ρ ≫ proj ≫ pullback.fst π (originalParameterProjection k) := by
      calc
        _ = pullback.snd proj ρ ≫ ρ ≫ pullback.fst π (originalParameterProjection k) :=
          congrArg (fun u => pullback.snd proj ρ ≫ u) hfst.symm
        _ = (pullback.snd proj ρ ≫ ρ) ≫ pullback.fst π (originalParameterProjection k) :=
          (Category.assoc _ _ _).symm
        _ = (pullback.fst proj ρ ≫ proj) ≫ pullback.fst π (originalParameterProjection k) :=
          congrArg (fun u => u ≫ pullback.fst π (originalParameterProjection k)) pullback.condition.symm
        _ = _ := Category.assoc _ _ _
    rw [Category.assoc,hComp,← Category.assoc,H.isoPullback_inv_fst]
end
end BiranII.OriginalFirstFormalGenericFibre
