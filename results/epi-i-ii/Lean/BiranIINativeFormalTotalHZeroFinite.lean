import BiranIINativeFormalLineSectionsFinite
import BiranIINativeFormalClosedFibreAffine
import BiranIINativeFormalClosedPointAwayGeneric
import BiranIINativeSchemeIsoPullbackCohomology
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Actual whole H⁰ finiteness over the complete DVR, for the same
proper flat integral scheme with a cofinal framed line. The hypothesis
is the genuine native closed fibre H⁰, on its literal Cartesian
pullback. Properness supplies the closed point; the native closed
kernel and regular parameter, not an abstract comparison space,
give the required separated Nakayama input. -/
namespace BiranII.NativeFormalTotalHZeroFinite
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeFormalLineSectionsFinite BiranII.NativeFormalClosedFibreAffine
open BiranII.NativeFormalClosedPointAwayGeneric BiranII.NativeSchemeIsoPullbackCohomology
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "DVR" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : DVR →+* k)))
local notation "bK" => (Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* DVR)))

theorem actual_native_proper_formal_closed_fibre_nonempty
    {X : Scheme.{u}} [Nonempty X] (p : X ⟶ Spec (CommRingCat.of DVR))
    [IsProper p] : Nonempty ↥(CategoryTheory.Limits.pullback p c) := by
  let z : ↥(Spec (CommRingCat.of k)) := (⊥ : PrimeSpectrum k)
  have hz : c z = (IsLocalRing.closedPoint DVR : ↥(Spec (CommRingCat.of DVR))) := by
    apply PrimeSpectrum.ext
    change RingHom.ker (PowerSeries.constantCoeff : DVR →+* k) = IsLocalRing.maximalIdeal DVR
    exact PowerSeries.ker_coeff_eq_max_ideal
  let x : X := Classical.choice (inferInstance : Nonempty X)
  have hsp : (p x : PrimeSpectrum DVR) ⤳ IsLocalRing.closedPoint DVR :=
    IsLocalRing.specializes_closedPoint (p x)
  have hr : (IsLocalRing.closedPoint DVR : ↥(Spec (CommRingCat.of DVR))) ∈ Set.range p :=
    hsp.mem_closed p.isClosedMap.isClosed_range ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := hr
  obtain ⟨w,_,_⟩ := Scheme.Pullback.exists_preimage_pullback y z (hy.trans hz.symm)
  exact ⟨w⟩

theorem actual_native_proper_formal_line_HZero_finite
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of DVR))
    [Flat p] [IsProper p] [IsIntegral X]
    (M : X.Modules) (hM : HasNativeCofinalFrames M) :
    let X₀ := pullback p c
    let i := pullback.fst p c
    let r₀ := pullback.snd p c
    let M₀ := (Scheme.Modules.pullback i).obj M
    let _ : X.Over (Spec (CommRingCat.of DVR)) := ⟨p⟩
    let _ : X₀.Over (Spec (CommRingCat.of k)) := ⟨r₀⟩
    Module.Finite k (Cohomology M₀ 0) →
      Module.Finite DVR Γ(M,⊤) ∧ Module.Finite DVR (Cohomology M 0) := by
  intro X₀ i r₀ M₀ overX over₀ h₀
  let _ : X.Over (Spec (CommRingCat.of DVR)) := overX
  let _ : X.Over (Spec (CommRingCat.of k)) := ⟨p ≫ bK⟩
  let _ : X₀.Over (Spec (CommRingCat.of k)) := over₀
  let _ : Flat (X ↘ Spec (CommRingCat.of DVR)) := inferInstanceAs (Flat p)
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hc : Function.Surjective (PowerSeries.constantCoeff : DVR →+* k) :=
    fun a => ⟨PowerSeries.C a,PowerSeries.constantCoeff_C a⟩
  let _ : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ hc
  let _ : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst p c))
  let I : X.IdealSheafData := i.ker
  have hk : i.ker = I.subschemeι.ker := (Scheme.IdealSheafData.ker_subschemeι I).symm
  let t := IsClosedImmersion.lift I.subschemeι i hk.ge
  have ht : t ≫ I.subschemeι = i := IsClosedImmersion.lift_fac I.subschemeι i hk.ge
  let _ : IsIso t := IsClosedImmersion.isIso_of_ker_eq i I.subschemeι t ht hk
  let e : X₀ ≅ I.subscheme := asIso t
  let _ : I.subscheme.Over (Spec (CommRingCat.of k)) := ⟨I.subschemeι ≫ p ≫ bK⟩
  let _ : I.subschemeι.IsOver (Spec (CommRingCat.of k)) := ⟨rfl⟩
  have hcb : c ≫ bK = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (PowerSeries.C : k →+* DVR) ≫
        CommRingCat.ofHom (PowerSeries.constantCoeff : DVR →+* k) = 𝟙 (CommRingCat.of k) :=
      CommRingCat.hom_ext (RingHom.ext fun a => PowerSeries.constantCoeff_C a)
    rw [h,Spec.map_id]
  have hGround : e.hom ≫ (I.subschemeι ≫ p ≫ bK) = r₀ := by
    calc
      e.hom ≫ (I.subschemeι ≫ p ≫ bK) =
          (t ≫ I.subschemeι) ≫ p ≫ bK := (Category.assoc _ _ _).symm
      _ = i ≫ p ≫ bK := congrArg (fun f : X₀ ⟶ X => f ≫ p ≫ bK) ht
      _ = (i ≫ p) ≫ bK := (Category.assoc _ _ _).symm
      _ = (r₀ ≫ c) ≫ bK := congrArg (fun f : X₀ ⟶ Spec (CommRingCat.of DVR) => f ≫ bK)
        (pullback.condition : i ≫ p = r₀ ≫ c)
      _ = r₀ := by rw [Category.assoc,hcb,Category.comp_id]
  let _ : e.hom.IsOver (Spec (CommRingCat.of k)) := ⟨hGround⟩
  let MI := (Scheme.Modules.pullback I.subschemeι).obj M
  let eL : M₀ ≅ (Scheme.Modules.pullback e.hom).obj MI :=
    (Scheme.Modules.pullbackCongr ht.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp e.hom I.subschemeι).app M).symm
  let eH : Cohomology M₀ 0 ≃ₗ[k] Cohomology MI 0 :=
    nativeSchemeIsoPullbackCohomologyEquiv k e MI M₀ eL 0
  let _ : Module.Finite k (Cohomology M₀ 0) := h₀
  let _ : Module.Finite k (Cohomology MI 0) := Module.Finite.equiv eH
  have hIFin : Module.Finite k Γ(MI,⊤) :=
    Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k I.subscheme MI)
  have hI (U : X.affineOpens) : I.ideal U = Ideal.span
      {(X.presheaf.map U.val.leTop.op (baseRingToGlobalSections DVR X (PowerSeries.X : DVR)))} :=
    actual_native_DVR_closed_fibre_ideal k U
  have hReg (U : X.affineOpens) : Function.Injective (fun a : Γ(X,U.val) =>
      (X.presheaf.map U.val.leTop.op (baseRingToGlobalSections DVR X (PowerSeries.X : DVR))) * a) :=
    actual_native_DVR_flat_parameter_regular k U
  let y : X₀ := Classical.choice (actual_native_proper_formal_closed_fibre_nonempty k p)
  have hx : i y ∉ X.basicOpen (baseRingToGlobalSections DVR X (PowerSeries.X : DVR)) :=
    actual_native_formal_closed_point_away_generic (X := X) k y
  have hG : Module.Finite DVR Γ(M,⊤) :=
    actual_native_formal_line_sections_finite k rfl I M hM hI hReg (i y) hx hIFin
  let _ : Module.Finite DVR Γ(M,⊤) := hG
  exact ⟨hG,Module.Finite.equiv (cohomologyZeroBaseLinearEquiv DVR X M).symm⟩

end
end BiranII.NativeFormalTotalHZeroFinite
