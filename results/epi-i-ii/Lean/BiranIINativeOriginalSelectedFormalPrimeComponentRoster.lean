import BiranIINativeFormalSelectedPhysicalCutUpper
import BiranIINativeFormalTraitResidueBetti
import BiranIIFiniteIdealSheafOpenCover
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-! Original II Prop2.1 native prime residue transfer, on the SAME
selected physical cut. A supplies the actual constantCoeff residue
point and isomorphism. The native specialization theorem instead uses
the canonical prime residue field. This proof identifies those exact
fibres with both original total and structural arrows, transports the
actual schematic component union (not just its support), and every
actual component's closed immersion and all original relative Picard
classes. It does not construct a different family or select different
marks and is independent of the order of the chosen branch. -/
namespace BiranII.NativeOriginalSelectedFormalPrimeComponentRoster
open IsLocalRing AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open BiranII.OriginalSecondRelativeReesPhysicalCut BiranII.NativeFormalSelectedPhysicalCutUpper
open BiranII.NativeFormalTraitResidueBetti BiranII.FiniteIdealSheafOpenCover
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_original_selected_formal_prime_component_roster
    (k : Type u) [Field k] [IsAlgClosed k]
    {G E X : Scheme.{u}} (b : G ⟶ X) (pE : X ⟶ E) (K : CommRingCat.{u})
    (sZero : Spec K ⟶ E) (cut : SecondPhysicalCut b (pullback.fst pE sZero))
    (α : K ⟶ CommRingCat.of k)
    (l : Spec (CommRingCat.of (PowerSeries k)) ⟶ E)
    (hl : Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k)) ≫ l =
      Spec.map α ≫ sZero) {ι : Type w} [Finite ι] :
    let fZ := cut.toFirstZero ≫ pullback.snd pE sZero
    let Z := pullback fZ (Spec.map α)
    let a := pullback.fst fZ (Spec.map α)
    let z := a ≫ cut.toTotal
    let rZ := pullback.snd fZ (Spec.map α)
    let pG := b ≫ pE
    let jA := pullback.fst pG l
    let pA := pullback.snd pG l
    let kP := (maximalIdeal (PowerSeries k)).ResidueField
    let aP := Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries k) kP))
    let ZP := pullback pA aP
    let jP := pullback.fst pA aP
    let rP := pullback.snd pA aP
    ∀ (I₀ : Z.IdealSheafData) (I : ι → Z.IdealSheafData),
      I₀ ⊓ (⨅ i, I i) = ⊥ →
      ∃ (e : k ≃+* kP) (w : ZP ≅ Z),
        e.toRingHom.comp (PowerSeries.constantCoeff : PowerSeries k →+* k) =
          algebraMap (PowerSeries k) kP ∧
        IsAlgClosed kP ∧
        w.hom ≫ z = jP ≫ jA ∧
        w.hom ≫ rZ = rP ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ∧
        I₀.comap w.hom ⊓ (⨅ i, (I i).comap w.hom) = ⊥ ∧
        ∀ C : Z.IdealSheafData,
          ∃ v : (C.comap w.hom).subscheme ≅ C.subscheme,
            v.hom ≫ C.subschemeι = (C.comap w.hom).subschemeι ≫ w.hom ∧
            v.hom ≫ C.subschemeι ≫ rZ =
              (C.comap w.hom).subschemeι ≫ rP ≫ Spec.map (CommRingCat.ofHom e.toRingHom) ∧
            ∀ A : LineBundleClass G,
              LineBundleClass.pullback v.hom (LineBundleClass.pullback (C.subschemeι ≫ z) A) =
                LineBundleClass.pullback ((C.comap w.hom).subschemeι ≫ jP ≫ jA) A := by
  intro fZ Z a z rZ pG jA pA kP aP ZP jP rP I₀ I hUnion
  obtain ⟨e,he⟩ : ∃ e : k ≃+* kP,
      e.toRingHom.comp (PowerSeries.constantCoeff : PowerSeries k →+* k) =
        algebraMap (PowerSeries k) kP :=
    actual_powerSeries_constantCoeff_residue_ringEquiv k
  let c := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k))
  let u := Spec.map (CommRingCat.ofHom e.toRingHom)
  let s := Spec.map α ≫ sZero
  have hRing : CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k) ≫
      CommRingCat.ofHom e.toRingHom =
        CommRingCat.ofHom (algebraMap (PowerSeries k) kP) :=
    ConcreteCategory.hom_ext _ _ (RingHom.congr_fun he)
  have hu : u ≫ c = aP := by
    exact (Spec.map_comp (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries k →+* k))
      (CommRingCat.ofHom e.toRingHom)).symm.trans
        (congrArg (fun f : CommRingCat.of (PowerSeries k) ⟶ CommRingCat.of kP => Spec.map f) hRing)
  have hClosedBase : u ≫ s = aP ≫ l := by
    calc
      _ = u ≫ (c ≫ l) := congrArg (fun f : Spec (CommRingCat.of k) ⟶ E => u ≫ f) hl.symm
      _ = (u ≫ c) ≫ l := (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun f => f ≫ l) hu
  have hZ : IsPullback z rZ pG s :=
    actual_native_selected_physical_cut_cartesian k b pE K sZero cut α
  let j : ZP ⟶ G := jP ≫ jA
  have H₀ : IsPullback j rP pG (aP ≫ l) :=
    (IsPullback.of_hasPullback pA aP).paste_horiz (IsPullback.of_hasPullback pG l)
  have H : IsPullback j rP pG (u ≫ s) := hClosedBase.symm ▸ H₀
  have hCond : j ≫ pG = (rP ≫ u) ≫ s :=
    H.w.trans (Category.assoc _ _ _).symm
  let w : ZP ⟶ Z := hZ.lift j (rP ≫ u) hCond
  have hw : w ≫ z = j := hZ.lift_fst _ _ _
  have hr : w ≫ rZ = rP ≫ u := hZ.lift_snd _ _ _
  have H' : IsPullback (w ≫ z) rP pG (u ≫ s) := hw.symm ▸ H
  have Hw : IsPullback w rP rZ u := H'.of_right hr hZ
  let _ : IsIso u := inferInstanceAs (IsIso (Spec.map (RingEquiv.toCommRingCatIso e).hom))
  let _ : IsIso w := Hw.isIso_fst_of_isIso
  let _ : IsOpenImmersion w := inferInstance
  have hUnion' : I₀.comap w ⊓ (⨅ i, (I i).comap w) = ⊥ := by
    rw [← finite_idealSheaf_open_comap_inf w I₀ I,hUnion,comap_bot]
  refine ⟨e,asIso w,he,IsAlgClosed.of_ringEquiv k kP e,hw,hr,hUnion',?_⟩
  intro C
  let P := C.comap w
  let _ : IsIso (pullback.snd w C.subschemeι) := inferInstance
  let v : P.subscheme ≅ C.subscheme :=
    C.comapIso w ≪≫ asIso (pullback.snd w C.subschemeι)
  have hv : v.hom ≫ C.subschemeι = P.subschemeι ≫ w := by
    calc
      _ = ((C.comapIso w).hom ≫ pullback.snd w C.subschemeι) ≫ C.subschemeι := rfl
      _ = (C.comapIso w).hom ≫ (pullback.snd w C.subschemeι ≫ C.subschemeι) :=
        Category.assoc _ _ _
      _ = (C.comapIso w).hom ≫ (pullback.fst w C.subschemeι ≫ w) :=
        congrArg (fun f => (C.comapIso w).hom ≫ f) pullback.condition.symm
      _ = ((C.comapIso w).hom ≫ pullback.fst w C.subschemeι) ≫ w :=
        (Category.assoc _ _ _).symm
      _ = _ := congrArg (fun f => f ≫ w) (comapIso_hom_fst C w)
  have hvGround : v.hom ≫ C.subschemeι ≫ rZ = P.subschemeι ≫ rP ≫ u := by
    calc
      _ = (v.hom ≫ C.subschemeι) ≫ rZ := (Category.assoc _ _ _).symm
      _ = (P.subschemeι ≫ w) ≫ rZ := congrArg (fun f => f ≫ rZ) hv
      _ = P.subschemeι ≫ (w ≫ rZ) := Category.assoc _ _ _
      _ = _ := congrArg (fun f => P.subschemeι ≫ f) hr
  refine ⟨v,hv,hvGround,?_⟩
  intro A
  have hvTotal : v.hom ≫ (C.subschemeι ≫ z) = P.subschemeι ≫ jP ≫ jA := by
    calc
      _ = (v.hom ≫ C.subschemeι) ≫ z := (Category.assoc _ _ _).symm
      _ = (P.subschemeι ≫ w) ≫ z := congrArg (fun f => f ≫ z) hv
      _ = P.subschemeι ≫ (w ≫ z) := Category.assoc _ _ _
      _ = _ := congrArg (fun f => P.subschemeι ≫ f) hw
  exact (LineBundleClass.pullback_comp v.hom (C.subschemeι ≫ z) A).trans
    (congrArg (fun f : P.subscheme ⟶ G => LineBundleClass.pullback f A) hvTotal)

end
end BiranII.NativeOriginalSelectedFormalPrimeComponentRoster
