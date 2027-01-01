import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! Actual native cohomology of a signed binary biproduct map.
Keep the actual scheme, base field, coefficient modules, and derived
cohomology maps general; the binary Proj signed Euler row specializes
this exact lemma without repeatedly unfolding the Proj twisting sheaves. -/
namespace EPIPaperI.NativeSignedBiprodCohomologyAxis
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_native_signed_biprod_axis_zero
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    {A B : X.Modules} (a b : A ⟶ B) (z : Cohomology A 1) :
    cohomologyMapBaseLinear K X (biprod.lift (-b) a) 1 z = 0 ↔
      cohomologyMapBaseLinear K X a 1 z = 0 ∧ cohomologyMapBaseLinear K X b 1 z = 0 := by
  let i : A ⟶ B ⊞ B := biprod.lift (-b) a
  let F := cohomologyMapBaseLinear K X i 1
  let m₀ := cohomologyMapBaseLinear K X a 1
  let m₁ := cohomologyMapBaseLinear K X b 1
  let n₁ := cohomologyMapBaseLinear K X (-b) 1
  let p₀ : B ⊞ B ⟶ B := biprod.fst
  let p₁ : B ⊞ B ⟶ B := biprod.snd
  let j₀ : B ⟶ B ⊞ B := biprod.inl
  let j₁ : B ⟶ B ⊞ B := biprod.inr
  let P₀ := cohomologyMapBaseLinear K X p₀ 1
  let P₁ := cohomologyMapBaseLinear K X p₁ 1
  let I₀ := cohomologyMapBaseLinear K X j₀ 1
  let I₁ := cohomologyMapBaseLinear K X j₁ 1
  have hLeft : i ≫ p₀ = -b := biprod.lift_fst (-b) a
  have hRight : i ≫ p₁ = a := biprod.lift_snd (-b) a
  have hProj₀ (z : Cohomology (A) 1) : P₀ (F z) = n₁ z := by
    calc
      _ = cohomologyMapBaseLinear K X (i ≫ p₀) 1 z :=
        (congrArg (fun g : Cohomology (A) 1 →ₗ[K] Cohomology (B) 1 => g z)
          (cohomologyMapBaseLinear_comp K X i p₀ 1)).symm
      _ = _ := congrArg (fun g : A ⟶ B =>
        cohomologyMapBaseLinear K X g 1 z) hLeft
  have hProj₁ (z : Cohomology (A) 1) : P₁ (F z) = m₀ z := by
    calc
      _ = cohomologyMapBaseLinear K X (i ≫ p₁) 1 z :=
        (congrArg (fun g : Cohomology (A) 1 →ₗ[K] Cohomology (B) 1 => g z)
          (cohomologyMapBaseLinear_comp K X i p₁ 1)).symm
      _ = _ := congrArg (fun g : A ⟶ B =>
        cohomologyMapBaseLinear K X g 1 z) hRight
  have hNegZero (z : Cohomology (A) 1) : n₁ z = 0 ↔ m₁ z = 0 := by
    have hsum := cohomologyMapBaseLinear_add K X b (-b) 1
    rw [add_neg_cancel,cohomologyMapBaseLinear_zero] at hsum
    have hz := congrArg (fun g : Cohomology (A) 1 →ₗ[K] Cohomology (B) 1 => g z) hsum
    change 0 = m₁ z + n₁ z at hz
    constructor
    · intro h
      simpa only [h,add_zero] using hz.symm
    · intro h
      simpa only [h,zero_add] using hz.symm
  have hTotal (w : Cohomology (B ⊞ B) 1) : I₀ (P₀ w) + I₁ (P₁ w) = w := by
    have hcat : p₀ ≫ j₀ + p₁ ≫ j₁ = 𝟙 (B ⊞ B) := biprod.total
    have hn := congrArg (fun g : (B ⊞ B) ⟶ (B ⊞ B) => cohomologyMapBaseLinear K X g 1 w) hcat
    change cohomologyMapBaseLinear K X j₀ 1 (cohomologyMapBaseLinear K X p₀ 1 w) +
      cohomologyMapBaseLinear K X j₁ 1 (cohomologyMapBaseLinear K X p₁ 1 w) = w
    simpa only [cohomologyMapBaseLinear_add, LinearMap.add_apply, cohomologyMapBaseLinear_comp,
      LinearMap.comp_apply,cohomologyMapBaseLinear_id,LinearMap.id_apply] using hn
  have hTest (z : Cohomology (A) 1) : F z = 0 ↔ m₀ z = 0 ∧ m₁ z = 0 := by
    constructor
    · intro hz
      have hp₀ : P₀ (F z) = 0 := (congrArg P₀ hz).trans P₀.map_zero
      have hp₁ : P₁ (F z) = 0 := (congrArg P₁ hz).trans P₁.map_zero
      exact ⟨(hProj₁ z).symm.trans hp₁, (hNegZero z).mp ((hProj₀ z).symm.trans hp₀)⟩
    · intro hz
      have hp₀ : P₀ (F z) = 0 := (hProj₀ z).trans ((hNegZero z).mpr hz.2)
      have hp₁ : P₁ (F z) = 0 := (hProj₁ z).trans hz.1
      simpa only [hp₀,hp₁,map_zero,zero_add] using (hTotal (F z)).symm
  exact hTest z

theorem actual_native_signed_biprod_les_kernel
    (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    {A B C : X.Modules} (a b : A ⟶ B) (p : (B ⊞ B) ⟶ C)
    (hi : biprod.lift (-b) a ≫ p = 0)
    (hN : (ShortComplex.mk (biprod.lift (-b) a) p hi).ShortExact)
    (z : Cohomology A 1) :
      (cohomologyMapBaseLinear K X a 1 z = 0 ∧
       cohomologyMapBaseLinear K X b 1 z = 0) ↔
        ∃ y : Cohomology C 0, cohomologyδBaseLinear K X hN 0 1 rfl y = z := by
  let S := ShortComplex.mk (biprod.lift (-b) a) p hi
  have hS : S.ShortExact := hN
  have hEx : Function.Exact (cohomologyδBaseLinear K X hS 0 1 rfl)
      (cohomologyMapBaseLinear K X S.f 1) := by
    rw [coe_cohomologyδBaseLinear K X hS 0 1 rfl, coe_cohomologyMapBaseLinear K X S.f 1]
    exact exact_cohomologyδ_cohomologyMap hS 0 1 rfl
  exact (actual_native_signed_biprod_axis_zero K a b z).symm.trans (hEx z)

end
end EPIPaperI.NativeSignedBiprodCohomologyAxis
