import BiranIIOriginalSecondCenterPhysicalParameterZeroMarks
import BiranIIOriginalFirstPhysicalVerticalLabel
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

/-! The actual selected original marked point on the physical parameter cut factors through its same labelled vertical component as a closed mark with exactly the pulled-back kernel and the same coefficient section. -/
namespace BiranII.OriginalSecondPhysicalVerticalOwnMark
open BiranII.OriginalFirstPhysicalVerticalLabel BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFirstPhysicalRosterEntry BiranII.OriginalFirstPhysicalSigmaRoster
open BiranII.OriginalFirstPhysicalSigmaGoodOpenMarks
open BiranII.OriginalFirstPhysicalSigmaRosterGoodOpen
open BiranII.OriginalGluedSelectedZeroFiberMark
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k R : Type u} [Field k] [CommRing R] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

variable (hI : I = ⨅ i, (BiranII.OriginalFiniteSurfaceCenterOnOwnChart.originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

variable [Algebra k R]

open BiranII.OriginalFirstGluedRelativeGraphSection
local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "mu" t:arg => (originalGluedCommonParameter (k := k) t)
local notation "Entry" => (OriginalFirstPhysicalRosterEntry (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (owns := owns))


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)

local notation "q" => (originalFirstPhysicalSigmaOpenMark (π := π) (A := A) (v := v)
  (hv := hv) (I := I) (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))




open BiranII.OriginalCommonPrincipalParameterZero BiranII.OriginalPrincipalRatioGraph
open BiranII.OriginalPointedCoordinateGraph

theorem actual_original_second_parameter_zero_mark_factors_own_vertical_label
    [IsSeparated π]
    (t : R) (r : R →+* k) (M : ∀ i, Marks i → Entry i t r)
    (_h0 : Spec.map (CommRingCat.ofHom r) ≫ mu t = parameterZero (k := k))
    (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let J : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ J)
    let j : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk J)
    let g : CommRingCat.of k ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := CommRingCat.of k) (Y := K)
        ((Ideal.Quotient.mk J).comp (uE.comp (algebraMap k R)))
    let sZero : Spec K ⟶ E.toScheme := Spec.map j ≫ E.toScheme.isoSpec.inv
    let _sK : Spec K ⟶ Spec (CommRingCat.of k) := Spec.map g
    let F : Scheme.{u} := pullback pE sZero
    let fCut : F ⟶ X' := pullback.fst pE sZero
    let fE : F ⟶ Spec K := pullback.snd pE sZero
    let z₀ := parameterZero (k := k)
    let y := originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
      (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns)
    let c := pullback.fst pX E.ι ≫ pullback.fst Pu (mu t)
    let Jv (i : ι) : X'.IdealSheafData :=
      ((pullback.fst y (p i) ≫ pullback.fst Pu z₀).ker).comap c
    ∀ (a : Σ i, Marks i) (V : X'.Opens),
      let qE : E.toScheme ⟶ X' := q t r M E a
      ∀ (mZero : Spec K ⟶ F) (vE : (Jv a.1).subscheme ⟶ F)
        (_hV : (⊤ : E.toScheme.Opens) ≤ qE ⁻¹ᵁ V)
        (_hMark : IsPullback mZero sZero fCut qE)
        (_hSection : mZero ≫ fE = 𝟙 (Spec K))
        (_hClosed : IsClosedImmersion mZero)
        (_hLift : vE ≫ fCut = (Jv a.1).subschemeι)
        (_hCut : fCut.ker.comap V.ι = (Jv a.1).comap V.ι),
        ∃ mV : Spec K ⟶ (Jv a.1).subscheme,
          mV ≫ vE = mZero ∧ mV ≫ (vE ≫ fE) = 𝟙 (Spec K) ∧
          IsPullback mV (𝟙 (Spec K)) vE mZero ∧
          IsClosedImmersion mV ∧ mV.ker = mZero.ker.comap vE := by
  intro S X₀ pX X' pE C uE J K j g sZero sK F fCut fE z₀ y c Jv a V qE
    mZero vE hV hMark hSection hClosed hLift hCut
  let Jₐ := Jv a.1
  have hf : IsClosedImmersion fCut :=
    (actual_original_first_physical_label_lies_over_zero
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) t E a.1).1
  let _ : IsClosedImmersion fCut := hf
  have hRange : Set.range (mZero ≫ fCut) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    have hx : qE (sZero x) ∈ V := hV (TopologicalSpace.Opens.mem_top _)
    have h : (mZero ≫ fCut) x = qE (sZero x) :=
      (congrArg (fun k : Spec K ⟶ X' => k x) hMark.w).trans (Scheme.Hom.comp_apply sZero qE x)
    exact (congrArg (fun z : ↥X' => z ∈ V) h).mpr hx
  let aV := IsOpenImmersion.lift V.ι (mZero ≫ fCut) hRange
  have ha : aV ≫ V.ι = mZero ≫ fCut := IsOpenImmersion.lift_fac _ _ _
  have hComap : Jₐ.comap (mZero ≫ fCut) = ⊥ := by
    rw [← ha, Scheme.IdealSheafData.comap_comp, ← hCut,
      ← Scheme.IdealSheafData.comap_comp, ha,
      Scheme.IdealSheafData.comap_comp fCut.ker mZero fCut,
      Scheme.Hom.comap_ker_self, Scheme.IdealSheafData.comap_bot]
  have hJ : Jₐ.subschemeι.ker ≤ (mZero ≫ fCut).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (Scheme.IdealSheafData.le_ker_iff_comap_eq_bot Jₐ _).mpr hComap
  let mV : Spec K ⟶ Jₐ.subscheme := IsClosedImmersion.lift Jₐ.subschemeι (mZero ≫ fCut) hJ
  have hmV : mV ≫ vE = mZero := by
    apply (cancel_mono fCut).mp
    rw [Category.assoc,hLift]
    exact IsClosedImmersion.lift_fac _ _ _
  have hmV' : mV ≫ (vE ≫ fE) = 𝟙 (Spec K) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fE) hmV).trans hSection)
  let _ : Mono vE := mono_of_mono_fac hLift
  have H : IsPullback mV (𝟙 (Spec K)) vE mZero :=
    IsPullback.of_vert_isIso_mono ⟨hmV.trans (Category.id_comp _).symm⟩
  let _ : IsClosedImmersion mZero := hClosed
  have hcl : IsClosedImmersion mV :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) H.flip hClosed
  let e := H.isoPullback
  let q₀ := pullback.fst vE mZero
  have hq₀ : e.hom ≫ q₀ = mV := H.isoPullback_hom_fst
  have hk : mV.ker = mZero.ker.comap vE :=
    (congrArg Scheme.Hom.ker hq₀.symm).trans
      ((Scheme.Hom.ker_comp_of_isIso e.hom q₀).trans
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion mZero vE))
  exact ⟨mV,hmV,hmV',H,hcl,hk⟩

end
end BiranII.OriginalSecondPhysicalVerticalOwnMark
