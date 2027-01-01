import BiranIIOriginalFirstPhysicalSecondOwnMarkSplit
import BiranIIOriginalPrincipalRatioGraph
import BiranIISurjectiveKernelSquare

/-! Exact own-mark affine chart of the original geometrical zero fiber.
The quotient on its Γ ring uses the literal actual cV(uE(t)) from Gρ. -/
namespace BiranII.OriginalSecondOwnAffineParameterZeroChart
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


universe w'
variable {Marks : ι → Type w'}

private abbrev physicalSecondReesBase (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R)





open BiranII.OriginalPrincipalRatioGraph BiranII.SurjectiveKernelSquare
open BiranII.OriginalFirstPhysicalSecondOwnMarkSplit

theorem actual_original_second_own_affine_parameter_zero_cartesian
    (t : R) (E : (physicalSecondReesBase R).Opens) [IsAffine E.toScheme] :
    let S : Scheme.{u} := physicalSecondReesBase R
    let X₀ : Scheme.{u} := pullback Pu (mu t)
    let pX : X₀ ⟶ S := pullback.snd Pu (mu t)
    let X' : Scheme.{u} := pullback pX E.ι
    let pE : X' ⟶ E.toScheme := pullback.snd pX E.ι
    let C : CommRingCat.{u} := Γ(E.toScheme, ⊤)
    let uE : R →+* C := (originalPrincipalRatioCoeff E).hom
    let JC : Ideal C := Ideal.span ({uE t} : Set C)
    let K : CommRingCat.{u} := CommRingCat.of (C ⧸ JC)
    let jC : C ⟶ K :=
      ConcreteCategory.ofHom (C := CommRingCat) (X := C) (Y := K) (Ideal.Quotient.mk JC)
    let fBase : Spec K ⟶ E.toScheme := Spec.map jC ≫ E.toScheme.isoSpec.inv
    let F : Scheme.{u} := pullback pE fBase
    let cut : F ⟶ X' := pullback.fst pE fBase
    let pr : F ⟶ Spec K := pullback.snd pE fBase
    ∀ V : X'.affineOpens,
      let B : CommRingCat.{u} := Γ(X', V.val)
      let incV : Spec B ⟶ X' := (show IsAffineOpen V.val from V.property).fromSpec
      let cV : C ⟶ B := originalSecondOwnAffineBaseCoeff (π := π)
        (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
        (hI := hI) (avoid := avoid) (owns := owns) t E V
      let JB : Ideal B := Ideal.span ({cV.hom (uE t)} : Set B)
      let B₀ : CommRingCat.{u} := CommRingCat.of (B ⧸ JB)
      let jB : B ⟶ B₀ :=
        ConcreteCategory.ofHom (C := CommRingCat) (X := B) (Y := B₀) (Ideal.Quotient.mk JB)
      let hJ : JC.map cV.hom = JB := by
        change (Ideal.span ({uE t} : Set C)).map cV.hom = _
        rw [Ideal.map_span, Set.image_singleton]
      let g : K ⟶ B₀ := ConcreteCategory.ofHom (C := CommRingCat) (X := K) (Y := B₀)
        (Ideal.quotientMap JB cV.hom (Ideal.map_le_iff_le_comap.mp hJ.le))
      ∃ jCut : Spec B₀ ⟶ F,
        IsPullback jCut (Spec.map jB) cut incV ∧
        jCut ≫ pr = Spec.map g ∧ IsOpenImmersion jCut := by
  intro S X₀ pX X' pE C uE JC K jC fBase F cut pr V B incV cV JB B₀ jB hJ g
  let i : C →+* K := Ideal.Quotient.mk JC
  let jB₀ : B →+* B₀ := Ideal.Quotient.mk JB
  let qf : K →+* B₀ := Ideal.quotientMap JB cV.hom (Ideal.map_le_iff_le_comap.mp hJ.le)
  have hComp : jB₀.comp cV.hom = qf.comp i :=
    (Ideal.quotientMap_comp_mk (Ideal.map_le_iff_le_comap.mp hJ.le)).symm
  have hK : (RingHom.ker i).map cV.hom = RingHom.ker jB₀ := by
    change (RingHom.ker (Ideal.Quotient.mk JC)).map cV.hom = RingHom.ker (Ideal.Quotient.mk JB)
    rw [Ideal.mk_ker, Ideal.mk_ker, hJ]
  have hP : IsPushout cV jC jB g :=
    isPushout_of_surjective_ker_map cV.hom i jB₀ qf
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective hComp hK
  have hRaw : IsPullback (Spec.map jB) (Spec.map g) (Spec.map cV) (Spec.map jC) :=
    isPullback_SpecMap_of_isPushout cV jC jB g hP
  have hc : Spec.map cV = incV ≫ pE ≫ E.toScheme.isoSpec.hom := Spec.map_preimage _
  have hRect : IsPullback (Spec.map g) (Spec.map jB) fBase (incV ≫ pE) := by
    refine hRaw.flip.of_iso' (Iso.refl _) (Iso.refl _) (Iso.refl _) E.toScheme.isoSpec ?_ ?_ ?_ ?_
    · simp
    · simp
    · change (𝟙 _) ≫ Spec.map jC = (Spec.map jC ≫ E.toScheme.isoSpec.inv) ≫ E.toScheme.isoSpec.hom
      simp [Category.assoc]
    · simpa only [Iso.refl_hom, Category.id_comp, Category.assoc] using hc
  have hRight : IsPullback pr cut fBase pE := (IsPullback.of_hasPullback pE fBase).flip
  let jCut : Spec B₀ ⟶ F :=
    hRight.lift (Spec.map g) (Spec.map jB ≫ incV) (hRect.w.trans (Category.assoc (Spec.map jB) incV pE).symm)
  have hjCut : IsPullback jCut (Spec.map jB) cut incV := hRect.of_right' hRight
  have hOver : jCut ≫ pr = Spec.map g := hRight.lift_fst _ _ _
  let hAff : IsAffineOpen V.val := V.property
  let _ : IsOpenImmersion incV := inferInstanceAs (IsOpenImmersion hAff.fromSpec)
  exact ⟨jCut, hjCut, hOver,
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hjCut.flip inferInstance⟩

end
end BiranII.OriginalSecondOwnAffineParameterZeroChart
