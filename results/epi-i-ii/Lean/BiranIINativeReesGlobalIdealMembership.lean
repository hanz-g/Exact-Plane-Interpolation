import BiranIINativeReesGlobalWeightedInclusion
import BiranIISecondGraphNativeStructureSections

/-! Actual coefficient evaluation of the global native exceptional power:
a regular coefficient lies in the ideal sheaf sections exactly when
it lies in the original ring ideal power. This identifies the true
pushforward inclusion at the marked affine, not only the module dimension. -/
namespace BiranII.NativeReesGlobalIdealMembership
open AlgebraicGeometry CategoryTheory reesAlgebra
open BiranII.NativeReesGlobalWeightedInclusion
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open BiranII.OriginalFirstNativeExceptionalTwistPowerIso
open BiranII.SecondGraphNativeGlobalWeightedSection BiranII.SecondGraphNativeWeightedLinear
open BiranII.SecondGraphNativeGlobalWeightedSections BiranII.SecondGraphNativeStructureSections
open scoped AlgebraicGeometry nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u w

theorem actual_native_rees_global_ideal_power_membership
    {R : Type u} [CommRing R] (J : Ideal R) {a b : R} (ha : a ∈ J) (hb : b ∈ J)
    (hJ : Ideal.span ({a,b} : Set R) = J) (ha0 : a ∈ R⁰) (hb0 : b ∈ R⁰)
    (hbar : Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b ∈
      (R ⧸ Ideal.span ({a} : Set R))⁰)
    {ι : Type w} (x : ι → R) (hx : ∀ i, x i ∈ J)
    (hxJ : Ideal.span (Set.range x) = J) (n : ℕ) (c : R) :
    nativeGraphSectionCoeff J c ∈ (firstNativeExceptionalIdealSheaf J ^ n).sections ⊤
      ↔ c ∈ J ^ n := by
  let I := firstNativeExceptionalIdealSheaf J ^ n
  let e := originalFirstNativeExceptionalTwistPowerIso J x hx hxJ n
  have hc : Function.Injective (nativeGraphSectionCoeff J) :=
    (actual_native_graph_structure_global_sections J ha hb hJ ha0 hb0 hbar).1.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).1
  have he : Function.Surjective (e.hom.app ⊤) :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).2
  have hs := (native_graph_global_positive_weighted_sections_bijective J ha hb hJ ha0 hb0 hbar n).2
  constructor
  · intro h
    have h' : nativeGraphSectionCoeff J c ∈ Set.range (I.sheafι.app ⊤) := by
      rw [I.range_sheafι_app]
      exact h
    obtain ⟨t,ht⟩ := h'
    obtain ⟨v,rfl⟩ := he t
    obtain ⟨s,rfl⟩ := hs v
    have hEq : nativeGraphSectionCoeff J s.val = nativeGraphSectionCoeff J c :=
      (actual_native_rees_global_exceptional_power_inclusion J x hx hxJ n s).symm.trans ht
    exact hc hEq ▸ s.property
  · intro h
    let s : ↥(J ^ n) := ⟨c,h⟩
    have hm := I.sheafι_app_mem ⊤ (e.hom.app ⊤ (nativeGraphGlobalWeightedSection J n s))
    rw [actual_native_rees_global_exceptional_power_inclusion J x hx hxJ n s] at hm
    exact hm

end
end BiranII.NativeReesGlobalIdealMembership
