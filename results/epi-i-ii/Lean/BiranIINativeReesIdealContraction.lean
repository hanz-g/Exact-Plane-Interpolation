import BiranIINativeReesGlobalIdealMembership

/-! The actual native exceptional power, pushed forward along its own
coefficient projection as a schematic ideal, is exactly the original
marked coefficient ideal power. This is equality of the actual ideal
sheaves (not only dimensions of sections or radicals). -/
namespace BiranII.NativeReesIdealContraction
open AlgebraicGeometry CategoryTheory reesAlgebra
open Scheme.IdealSheafData
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.SecondGraphNativeWeightedLinear BiranII.NativeReesGlobalIdealMembership
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_rees_ideal_contraction
    {R : Type u} [CommRing R] (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰) (hb0 : b ∈ R⁰)
    (hbar : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰)
    {ι : Type w} (x : ι → R) (hx : ∀ i, x i ∈ J)
    (hxJ : Ideal.span (Set.range x) = J) (n : ℕ) :
    (firstNativeExceptionalIdealSheaf J ^ n).map (Proj.toSpecCoeff (grade J)) =
      ofIdealTop ((J ^ n).map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) := by
  let X := Proj (grade J)
  let Y := Spec (CommRingCat.of R)
  let p : X ⟶ Y := Proj.toSpecCoeff (grade J)
  let I : X.IdealSheafData := firstNativeExceptionalIdealSheaf J ^ n
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  change I.map p = ofIdealTop ((J ^ n).map e.inv.hom)
  rw [Scheme.IdealSheafData.map, Scheme.ker_of_isAffine]
  apply congrArg (fun K : Ideal Γ(Y,⊤) => ofIdealTop K)
  ext c
  obtain ⟨d,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.inv).2 c
  have hEq : (I.subschemeι ≫ p).appTop (e.inv d) = 0 ↔ d ∈ J ^ n := by
    rw [Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply]
    change nativeGraphSectionCoeff J d ∈ I.sections ⊤ ↔ d ∈ J ^ n
    exact actual_native_rees_global_ideal_power_membership J ha hb hJ ha0 hb0 hbar x hx hxJ n d
  rw [RingHom.mem_ker]
  refine hEq.trans ?_
  rw [Ideal.mem_map_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso e.inv).2]
  exact ⟨fun hd => ⟨d,hd,rfl⟩,fun ⟨c,hc,he⟩ =>
    (ConcreteCategory.bijective_of_isIso e.inv).1 he ▸ hc⟩

end
end BiranII.NativeReesIdealContraction
