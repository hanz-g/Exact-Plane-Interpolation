import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Sheaf

/-! Fixed component removal on the same actual integral Noetherian
scheme. Minimize each coefficient of the effective principal translates
of D, supported in D. Passing to the resulting moving divisor preserves
the actual global sections of its divisor sheaf. -/
namespace EPI.NativeMovingDivisor
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open SchemeWeilDivisor
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- The actual greatest common fixed divisor and coefficientwise absence
of fixed primes after removing it. No generic-member or Bertini input. -/
theorem actual_native_fixed_part (D : SchemeWeilDivisor X) (hD : 0 ≤ D) :
    ∃ F : SchemeWeilDivisor X, 0 ≤ F ∧ F ≤ D ∧
      (∀ g : Additive X.functionFieldˣ,
        0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g →
        F ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) ∧
      (∀ G : SchemeWeilDivisor X,
        (∀ g : Additive X.functionFieldˣ,
          0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g →
          G ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) → G ≤ F) ∧
      (∀ p : CodimensionOnePoint X, ∃ g : Additive X.functionFieldˣ,
        0 ≤ (D-F) + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g ∧
        ((D-F) + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) p = 0) := by
  classical
  let P := (WeilDivisor.OrderSystem.ofScheme X).principalDivisor
  have hN (p : CodimensionOnePoint X) :
      ∃ n : ℕ, ∃ g : Additive X.functionFieldˣ, 0 ≤ D+P g ∧ (D+P g) p = (n : ℤ) := by
    have hp : 0 ≤ D p := (Finsupp.le_def.mp hD) p
    refine ⟨(D p).toNat,0,?_,?_⟩
    · simpa only [map_zero,add_zero] using hD
    · rw [map_zero,add_zero]
      omega
  let μ (p : CodimensionOnePoint X) := Nat.find (hN p)
  have hMin (p : CodimensionOnePoint X) (g : Additive X.functionFieldˣ)
      (hg : 0 ≤ D+P g) : (μ p : ℤ) ≤ (D+P g) p := by
    have ha : 0 ≤ (D+P g) p := (Finsupp.le_def.mp hg) p
    have hp : ∃ w : Additive X.functionFieldˣ, 0 ≤ D+P w ∧
        (D+P w) p = (((D+P g) p).toNat : ℤ) := ⟨g,hg,by omega⟩
    have hn : μ p ≤ ((D+P g) p).toNat := Nat.find_min' (hN p) hp
    omega
  have hμD (p : CodimensionOnePoint X) : (μ p : ℤ) ≤ D p := by
    simpa only [map_zero,add_zero] using
      hMin p 0 (by simpa only [map_zero,add_zero] using hD)
  have hsupp (p : CodimensionOnePoint X) (hp : (μ p : ℤ) ≠ 0) : p ∈ D.support := by
    by_contra hh
    have hD0 := Finsupp.notMem_support_iff.mp hh
    have hle := hμD p
    omega
  let F : SchemeWeilDivisor X := Finsupp.onFinset D.support (fun p => (μ p : ℤ)) hsupp
  have hFval (p : CodimensionOnePoint X) : F p = (μ p : ℤ) := Finsupp.onFinset_apply
  have hF : 0 ≤ F := Finsupp.le_def.mpr fun p => by rw [hFval]; exact Int.natCast_nonneg _
  have hFD : F ≤ D := Finsupp.le_def.mpr fun p => by rw [hFval]; exact hμD p
  have hBound (g : Additive X.functionFieldˣ) (hg : 0 ≤ D+P g) : F ≤ D+P g :=
    Finsupp.le_def.mpr fun p => by rw [hFval]; exact hMin p g hg
  refine ⟨F,hF,hFD,hBound,?_,?_⟩
  · intro G hG
    apply Finsupp.le_def.mpr
    intro p
    obtain ⟨g,hg,he⟩ := Nat.find_spec (hN p)
    have hh := Finsupp.le_def.mp (hG g hg) p
    have hem : (D+P g) p = (μ p : ℤ) := he
    rw [hFval,← hem]
    exact hh
  · intro p
    obtain ⟨g,hg,he⟩ := Nat.find_spec (hN p)
    have hs : (D-F)+P g = (D+P g)-F := by
      simp only [sub_eq_add_neg]
      ac_rfl
    refine ⟨g,?_,?_⟩
    · change 0 ≤ (D-F)+P g
      rw [hs]
      exact sub_nonneg.mpr (hBound g hg)
    · change ((D-F)+P g) p = 0
      rw [hs, Finsupp.sub_apply, hFval]
      have hem : (D+P g) p = (μ p : ℤ) := he
      rw [hem,sub_self]

section Sections
variable [∀ p : CodimensionOnePoint X,
  IsDiscreteValuationRing (X.presheaf.stalk (p : X))]

/-- A common fixed effective divisor can be removed without changing
the rational section submodule, and hence without changing the actual
global sections under the canonical divisor-sheaf inclusion. -/
theorem actual_native_remove_fixed_part_sections (D F : SchemeWeilDivisor X)
    (hF : 0 ≤ F)
    (hBound : ∀ g : Additive X.functionFieldˣ,
      0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g →
      F ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g) :
    sections (D-F) ⊤ = sections D ⊤ ∧
      Function.Bijective (Scheme.Modules.Hom.app
        (sheafHomOfLE (sub_le_self D hF)) ⊤) := by
  classical
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let : Nonempty (⊤ : X.Opens) := ⟨⟨x,trivial⟩⟩
  have hLe : sections D ⊤ ≤ sections (D-F) ⊤ := by
    intro s hs
    apply mem_sections_iff.mpr
    let r := Scheme.rationalFunctionsEquiv (⊤ : X.Opens) s
    by_cases hr : r = 0
    · exact Or.inl hr
    · have hOrd := (mem_sections_iff.mp hs).resolve_left hr
      let g : Additive X.functionFieldˣ := Additive.ofMul (Units.mk0 r hr)
      have hEff : 0 ≤ D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g :=
        (SchemeWeilDivisor.add_principalDivisor_nonneg_iff D g).mpr fun p => by
          simpa only [g,toMul_ofMul,Units.val_mk0,r] using hOrd p trivial
      refine Or.inr fun p _ => ?_
      have hh := Finsupp.le_def.mp (hBound g hEff) p
      change F.coeff p ≤
        (D + (WeilDivisor.OrderSystem.ofScheme X).principalDivisor g).coeff p at hh
      rw [WeilDivisor.coeff_add, SchemeWeilDivisor.coeff_principalDivisor] at hh
      simp only [g,toMul_ofMul,Units.val_mk0,r] at hh
      rw [WeilDivisor.coeff_sub]
      omega
  exact ⟨le_antisymm (sections_mono (sub_le_self D hF) _) hLe,
    sheafHomOfLE_app_bijective (sub_le_self D hF) _ hLe⟩

end Sections
end
end EPI.NativeMovingDivisor
