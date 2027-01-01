import EPIPaperICommonCoordinateMarkedOpen

/-! I, §7.1. Switching origins on the projective line and translating while fixing infinity. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. The two polynomial coordinates on one projective line. -/
open TauCeti.SymmetricAlgebra

def reverseCoords (K : Type u) [Field K] : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) :=
  LinearEquiv.funCongrLeft K K Fin.revPerm

def reverseLine (K : Type u) [Field K] : projectiveLine K ≅ projectiveLine K :=
  Proj.symmetricAlgebraMapIso K (reverseCoords K)

@[reassoc]
theorem reverse_over : (reverseLine K).hom ≫ projectiveLine K ↘ Spec (.of K) =
    projectiveLine K ↘ Spec (.of K) := by
  simpa only [reverseLine,TauCeti.SymmetricAlgebra.over_eq_projToSpec] using
    Proj.symmetricAlgebraMapIso_hom_projToSpec K (reverseCoords K)

theorem reverse_zero :
    polynomialPoint K (RingHom.id K) 1 0 ≫ (reverseLine K).hom =
      polynomialPoint K (RingHom.id K) 0 0 := by
  have e : (pointCoordinates K (RingHom.id K) 1 0).comp
      (_root_.SymmetricAlgebra.gradedMap K (reverseCoords K).toLinearMap).toRingHom =
        pointCoordinates K (RingHom.id K) 0 0 := by
    ext r
    · simp
    simp only [RingHom.comp_apply,_root_.SymmetricAlgebra.gradedMap_toRingHom,
      AlgHom.toRingHom_eq_coe,RingHom.coe_coe,_root_.SymmetricAlgebra.map_apply_ι,
      pointCoordinates_ι,mul_zero,add_zero]
    rfl
  rw [reverseLine,Proj.symmetricAlgebraMapIso_hom,polynomialPoint_eq_fromGlobalSections,
    Proj.fromOfGlobalSections_map]
  simp only [RingHom.comp_assoc,e]
  exact (polynomialPoint_eq_fromGlobalSections K _ 0 _).symm
end

section
/-! I, §7.1. Translation fixes the complementary point. -/
open TauCeti.SymmetricAlgebra

theorem translation_fixed (a : K) :
    polynomialPoint K (RingHom.id K) 0 0 ≫ (translationBy K a).hom =
      polynomialPoint K (RingHom.id K) 0 0 := by
  have e : (pointCoordinates K (RingHom.id K) 0 0).comp
      (_root_.SymmetricAlgebra.gradedMap K (transvection K a).toLinearMap).toRingHom =
        pointCoordinates K (RingHom.id K) 0 0 := by
    ext r
    · simp
    simp only [RingHom.comp_apply,_root_.SymmetricAlgebra.gradedMap_toRingHom,
      AlgHom.toRingHom_eq_coe,RingHom.coe_coe,_root_.SymmetricAlgebra.map_apply_ι,
      pointCoordinates_ι,mul_zero,add_zero,LinearEquiv.coe_toLinearMap,transvection_apply_zero]
  rw [translationBy,Proj.symmetricAlgebraMapIso_hom,polynomialPoint_eq_fromGlobalSections,
    Proj.fromOfGlobalSections_map]
  simp only [RingHom.comp_assoc,e]

theorem pt_chart (i : Fin 2) (a : K) : pt a ≫ polynomialChartι K i =
    polynomialPoint K (RingHom.id K) i a := by
  rw [polynomialPoint_def,pt]
  have e : eval₂RingHom (RingHom.id K) a = evalRingHom a := by ext <;> simp
  rw [e]
end

section
/-! I, §7.1. Send the fourth branch to the complementary chart origin. -/
variable {t : Spec (.of K) ⟶ projectiveLine K}

theorem missing (w : t ≫ projectiveLine K ↘ Spec (.of K) = 𝟙 _)
    (h : t (closedPoint K) ∉ Set.range (polynomialChartι K 1)) :
    t = polynomialPoint K (RingHom.id K) 0 0 := by
  obtain ⟨a,k⟩ := read_point _ (polynomialChartι_over K 0) w
    (show t (closedPoint K) ∈ Set.range (polynomialChartι K 0) from ⟨_,(opposite_zero h).symm⟩)
  rw [pt_chart] at k
  erw [← k,polynomialPoint_mem_range_polynomialChartι_iff_of_ne K (RingHom.id K) (show (0 : Fin 2) ≠ 1 by decide) a (closedPoint K)] at h
  have u : ¬ ¬ ¬ IsUnit a := h
  have e : a = 0 := by simpa [isUnit_iff_ne_zero] using u
  rw [← k,e]

theorem move_last (w : t ≫ projectiveLine K ↘ Spec (.of K) = 𝟙 _) :
    ∃ h : projectiveLine K ≅ projectiveLine K,
      h.hom ≫ projectiveLine K ↘ Spec (.of K) = projectiveLine K ↘ Spec (.of K) ∧
      t ≫ h.hom = polynomialPoint K (RingHom.id K) 0 0 := by
  by_cases k : t (closedPoint K) ∈ Set.range (polynomialChartι K 1)
  · obtain ⟨a,v⟩ := translate_infinity w k
    refine ⟨translationBy K a ≪≫ reverseLine K,?_,?_⟩
    · rw [Iso.trans_hom,Category.assoc,reverse_over,translationBy_hom_over]
    rw [Iso.trans_hom,← Category.assoc,v,← polynomialPoint_zero,reverse_zero]
  exact ⟨Iso.refl _,Category.id_comp _,(Category.comp_id _).trans (missing w k)⟩
end

end
end EPI.FastChain.Coordinate
