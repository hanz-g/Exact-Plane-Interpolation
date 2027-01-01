import BiranIIJointOrdinaryReducedMarks
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! A codimension-one point away from the actual blowup center has its
actual strict transform point on the same blowup. All orders of
rational functions are preserved there. Distinct rational marked
points of a smooth surface are codimension two, hence none obstructs
this codimension-one lift. -/
namespace EPI.NativeBlowupOffCentrePrimeValuation
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open BiranII.JointOrdinary
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v

theorem actual_native_blowup_off_centre_prime_valuation
    {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) (y : CodimensionOnePoint Y) (hy : (y : Y) ∉ I.support) :
    let B := I.blowup
    let β := I.blowupToBase
    let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
    let _ : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian β
    ∃ hInt : IsIntegral B,
      let _ : IsIntegral B := hInt
      ∃ hDom : IsDominant β,
        let _ : IsDominant β := hDom
        ∃ z : CodimensionOnePoint B, β (z : B) = (y : Y) ∧
          ∀ f : Y.functionField, B.ord (β.functionFieldMap f) z = Y.ord f y := by
  let B := I.blowup
  let β := I.blowupToBase
  have hSupp : I.support ≠ ⊤ := by
    intro h
    apply hy
    exact (congrArg (fun Z : TopologicalSpace.Closeds Y => (y : Y) ∈ Z) h).mpr
      (show (y : Y) ∈ (⊤ : TopologicalSpace.Closeds Y) from Set.mem_univ _)
  let hInt : IsIntegral B := Scheme.IdealSheafData.isIntegral_blowup (I := I) hSupp
  let _ : IsIntegral B := hInt
  let _ : IsProper β := I.isProper_blowupToBase_of_isLocallyNoetherian
  let _ : IsLocallyNoetherian B := LocallyOfFiniteType.isLocallyNoetherian β
  let _ : IsModification β := I.isModification_blowupToBase_of_irreducibleSpace hSupp
  let hDom : IsDominant β := inferInstance
  let _ : IsDominant β := hDom
  let U : Y.Opens := I.support.compl
  let V : B.Opens := β ⁻¹ᵁ U
  let ιV : V.toScheme ⟶ B := V.ι
  let j : V.toScheme ⟶ Y := ιV ≫ β
  let r : V.toScheme ⟶ U.toScheme := β ∣_ U
  let _ : IsIso r := I.isIso_blowupToBase_restrict_compl_support
  have hj : r ≫ U.ι = j := morphismRestrict_ι β U
  let _ : IsOpenImmersion j := by
    rw [← hj]
    infer_instance
  let yU : U.toScheme := ⟨(y : Y),hy⟩
  let w : V.toScheme := inv r yU
  have hRw : r w = yU := by
    have h := congrArg (fun f : U.toScheme ⟶ U.toScheme => f yU) (IsIso.inv_hom_id r)
    exact h
  have hProj : β (ιV w) = (y : Y) := by
    have h := congrArg (fun f : V.toScheme ⟶ Y => f w) hj
    change U.ι (r w) = β (ιV w) at h
    exact h.symm.trans (congrArg U.ι hRw)
  have hCodim : coheight (ιV w) = 1 := by
    calc
      _ = coheight w := coheight_eq_of_isOpenImmersion ιV
      _ = coheight (j w) := (coheight_eq_of_isOpenImmersion j).symm
      _ = 1 := by rw [show j w = (y : Y) from hProj]; exact y.property
  let z : CodimensionOnePoint B := ⟨ιV w,hCodim⟩
  let _ : Nonempty V.toScheme := ⟨w⟩
  let _ : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion ιV
  let _ : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion ιV
  let _ : IsDominant ιV := inferInstance
  let _ : IsDominant j := inferInstance
  refine ⟨hInt,hDom,z,hProj,?_⟩
  intro f
  calc
    _ = V.toScheme.ord (ιV.functionFieldMap (β.functionFieldMap f)) w :=
      (TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap ιV (β.functionFieldMap f) w).symm
    _ = V.toScheme.ord (j.functionFieldMap f) w := by
      rw [show j.functionFieldMap = β.functionFieldMap ≫ ιV.functionFieldMap from
        Scheme.Hom.functionFieldMap_comp ιV β,ConcreteCategory.comp_apply]
    _ = Y.ord f (j w) := TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap j f w
    _ = Y.ord f y := congrArg (Y.ord f) hProj

/-- Every actual codimension-one point of a smooth surface is outside
the literal finite distinct rational marked center, because the
rational marks have coheight two on that same surface. -/
theorem actual_native_marked_codim_one_off_support
    {k : Type u} [Field k] {Y : Scheme.{u}} {ι : Type v} [Fintype ι]
    (π : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated π] [SmoothOfRelativeDimension 2 π]
    (q : ι → (Spec (CommRingCat.of k) ⟶ Y))
    (hq : ∀ i, q i ≫ π = 𝟙 _)
    (hDistinct : Function.Injective (fun i => q i (⊥ : PrimeSpectrum k)))
    (y : CodimensionOnePoint Y) :
    (y : Y) ∉ (⨅ i, (q i).ker : Y.IdealSheafData).support := by
  intro h
  change (y : Y) ∈ ((⨅ i, (q i).ker : Y.IdealSheafData).support : Set Y) at h
  rw [marked_support π q hq hDistinct] at h
  obtain ⟨i,a,ha⟩ := Set.mem_iUnion.mp h
  have hClosed : IsClosed ({q i (⊥ : PrimeSpectrum k)} : Set Y) :=
    (rational_point π (q i) (hq i) (⊥ : PrimeSpectrum k)).1
  have hTwo : coheight (q i (⊥ : PrimeSpectrum k)) = 2 :=
    coheight_eq_of_isClosed_of_smoothOfRelativeDimension π hClosed
  have he : (y : Y) = q i (⊥ : PrimeSpectrum k) :=
    ha.symm.trans (congrArg (q i) (Subsingleton.elim a (⊥ : PrimeSpectrum k)))
  have hf := (congrArg coheight he).trans hTwo
  rw [y.property] at hf
  norm_num at hf

end
end EPI.NativeBlowupOffCentrePrimeValuation
