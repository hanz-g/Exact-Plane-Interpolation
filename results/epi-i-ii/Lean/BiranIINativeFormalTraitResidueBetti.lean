import BiranIINativeCofinalLineOfficialInvertible
import EPIActualNativeFrameTransport
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! The literal coefficient and fraction fibres of a formal trait are the
closed and generic prime residue fibres. Retain the actual pullback line,
using the genuine scalar Cartesian square and official flat base change.
This does not prove a new semicontinuity theorem or select another trait. -/
namespace BiranII.NativeFormalTraitResidueBetti
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeFrameTransport
open BiranII.NativeCofinalLineOfficialInvertible
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

def nativeScalarFibreBetti
    (R F : Type u) [CommRing R] [Field F] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of R)) (M : X.Modules)
    (f : R →+* F) (n : ℕ) : ℕ :=
  let a := Spec.map (CommRingCat.ofHom f)
  let Z := Limits.pullback p a
  let _ : Z.Over (Spec (CommRingCat.of F)) := ⟨Limits.pullback.snd p a⟩
  Module.finrank F (Cohomology ((Scheme.Modules.pullback (Limits.pullback.fst p a)).obj M) n)

theorem actual_native_scalar_fibre_betti_eq
    (R F K : Type u) [CommRing R] [Field F] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (M : X.Modules) (hM : HasNativeCofinalFrames M)
    (f : R →+* F) (e : F ≃+* K) (fK : R →+* K)
    (he : e.toRingHom.comp f = fK) (n : ℕ) :
    nativeScalarFibreBetti R K p M fK n = nativeScalarFibreBetti R F p M f n := by
  let aF := Spec.map (CommRingCat.ofHom f)
  let aK := Spec.map (CommRingCat.ofHom fK)
  let c := Spec.map (CommRingCat.ofHom e.toRingHom)
  let XF := Limits.pullback p aF
  let XK := Limits.pullback p aK
  let jF : XF ⟶ X := Limits.pullback.fst p aF
  let jK : XK ⟶ X := Limits.pullback.fst p aK
  let rF : XF ⟶ Spec (CommRingCat.of F) := Limits.pullback.snd p aF
  let rK : XK ⟶ Spec (CommRingCat.of K) := Limits.pullback.snd p aK
  have ha : aK = c ≫ aF := by
    change Spec.map (CommRingCat.ofHom fK) =
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom f)
    rw [← he,CommRingCat.ofHom_comp,Spec.map_comp]
  have hEq : jK ≫ p = (rK ≫ c) ≫ aF := by
    rw [Category.assoc,← ha]
    exact Limits.pullback.condition
  let g : XK ⟶ XF := Limits.pullback.lift jK (rK ≫ c) hEq
  have hj : g ≫ jF = jK := Limits.pullback.lift_fst _ _ _
  have hr : g ≫ rF = rK ≫ c := Limits.pullback.lift_snd _ _ _
  have Houter : IsPullback (g ≫ jF) rK p (c ≫ aF) := by
    rw [hj,← ha]
    exact IsPullback.of_hasPullback p aK
  have H : IsPullback g rK rF c :=
    Houter.of_right hr (IsPullback.of_hasPullback p aF)
  let MF := (Scheme.Modules.pullback jF).obj M
  let MK := (Scheme.Modules.pullback jK).obj M
  let eM : (Scheme.Modules.pullback g).obj MF ≅ MK :=
    (pullbackComp g jF).app M ≪≫ (pullbackCongr hj).app M
  let _ : Algebra F K := e.toRingHom.toAlgebra
  let _ : XF.Over (Spec (CommRingCat.of F)) := ⟨rF⟩
  let _ : XK.Over (Spec (CommRingCat.of K)) := ⟨rK⟩
  let _ : IsProper rF := inferInstanceAs (IsProper (Limits.pullback.snd p aF))
  let _ : CompactSpace XF := QuasiCompact.compactSpace_of_compactSpace rF
  let _ : QuasiSeparatedSpace XF := quasiSeparatedSpace_of_quasiSeparated rF
  let _ : MF.IsQuasicoherent :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent MF
      (pullback_hasNativeCofinalFrames jF M hM)).2
  have H' : IsPullback g (XK ↘ Spec (CommRingCat.of K)) (XF ↘ Spec (CommRingCat.of F))
      (Spec.map (CommRingCat.ofHom (algebraMap F K))) := H
  change Module.finrank K (Cohomology MK n) = Module.finrank F (Cohomology MF n)
  exact ((cohomologyBaseLinearEquivOfIso K eM n).finrank_eq).symm.trans
    (TauCeti.AlgebraicGeometry.finrank_cohomology_pullback_eq_of_isPullback H' MF n)

variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)

theorem actual_powerSeries_constantCoeff_residue_ringEquiv :
    let q := IsLocalRing.closedPoint PS
    ∃ e : k ≃+* q.asIdeal.ResidueField,
      e.toRingHom.comp (PowerSeries.constantCoeff : PS →+* k) =
        algebraMap PS q.asIdeal.ResidueField := by
  intro q
  let f : PS →+* q.asIdeal.ResidueField := algebraMap PS q.asIdeal.ResidueField
  let e₀ : k →+* q.asIdeal.ResidueField := f.comp PowerSeries.C
  have hq : q.asIdeal = IsLocalRing.maximalIdeal PS := rfl
  have hComp : e₀.comp (PowerSeries.constantCoeff : PS →+* k) = f := by
    ext x
    change f (PowerSeries.C (PowerSeries.constantCoeff x)) = f x
    have hmem : PowerSeries.C (PowerSeries.constantCoeff x) - x ∈ q.asIdeal := by
      rw [hq,← PowerSeries.ker_coeff_eq_max_ideal]
      exact RingHom.mem_ker.mpr (by rw [map_sub,PowerSeries.constantCoeff_C,sub_self])
    exact sub_eq_zero.mp (by
      rw [← map_sub]
      exact Ideal.algebraMap_residueField_eq_zero.mpr hmem)
  let _ : q.asIdeal.IsMaximal := by rw [hq]; infer_instance
  have hf : Function.Surjective f := Ideal.algebraMap_residueField_surjective q.asIdeal
  have he : Function.Surjective e₀ := by
    intro y
    obtain ⟨x,hx⟩ := hf y
    refine ⟨PowerSeries.constantCoeff x,?_⟩
    exact (congrArg (fun h : PS →+* q.asIdeal.ResidueField => h x) hComp).trans hx
  exact ⟨RingEquiv.ofBijective e₀ ⟨e₀.injective,he⟩,hComp⟩

theorem actual_powerSeries_fraction_residue_ringEquiv :
    let q : PrimeSpectrum PS := ⊥
    ∃ e : FractionRing PS ≃+* q.asIdeal.ResidueField,
      e.toRingHom.comp (algebraMap PS (FractionRing PS)) =
        algebraMap PS q.asIdeal.ResidueField := by
  intro q
  let _ : IsFractionRing PS q.asIdeal.ResidueField :=
    inferInstanceAs (IsFractionRing PS (⊥ : Ideal PS).ResidueField)
  let e := FractionRing.algEquiv PS q.asIdeal.ResidueField
  refine ⟨e.toRingEquiv,?_⟩
  ext x
  exact e.commutes x

theorem actual_native_formal_trait_residue_betti
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of PS)) [IsProper p]
    (M : X.Modules) (hM : HasNativeCofinalFrames M) (n : ℕ) :
    let q₀ := IsLocalRing.closedPoint PS
    let qη : PrimeSpectrum PS := ⊥
    (nativeScalarFibreBetti PS k p M PowerSeries.constantCoeff n =
      nativeScalarFibreBetti PS q₀.asIdeal.ResidueField p M (algebraMap PS q₀.asIdeal.ResidueField) n) ∧
    (nativeScalarFibreBetti PS (FractionRing PS) p M (algebraMap PS (FractionRing PS)) n =
      nativeScalarFibreBetti PS qη.asIdeal.ResidueField p M (algebraMap PS qη.asIdeal.ResidueField) n) := by
  intro q₀ qη
  obtain ⟨e₀,he₀⟩ := actual_powerSeries_constantCoeff_residue_ringEquiv k
  obtain ⟨eη,heη⟩ := actual_powerSeries_fraction_residue_ringEquiv k
  exact ⟨(actual_native_scalar_fibre_betti_eq PS k q₀.asIdeal.ResidueField p M hM
      PowerSeries.constantCoeff e₀ (algebraMap PS q₀.asIdeal.ResidueField) he₀ n).symm,
    (actual_native_scalar_fibre_betti_eq PS (FractionRing PS) qη.asIdeal.ResidueField p M hM
      (algebraMap PS (FractionRing PS)) eη (algebraMap PS qη.asIdeal.ResidueField) heη n).symm⟩

end
end BiranII.NativeFormalTraitResidueBetti
