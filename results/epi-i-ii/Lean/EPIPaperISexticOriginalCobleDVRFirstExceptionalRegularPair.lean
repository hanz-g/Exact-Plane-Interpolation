import EPISchemeAffineIdealImageReadback
import EPIPaperISexticOriginalCobleDVRFirstExceptionalIdealSpecialization
import EPIPaperISexticOriginalCobleDVRFirstEveryOpenTauRegular
import EPIPaperISexticOriginalCobleDVRSecondCenterAffinePair

/-! The exact first exceptional ideal on the native first family after
the actual τ quotient. A chosen generator of the first exceptional
ideal is regular modulo τ if its old ideal has a genuine regular frame.
This is not the second-Rees V near Γ. -/
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open EPISchemeAffineIdealImageReadback
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

local notation "Y" => originalCobleDVRFirstGlued K v
local notation "O" => OriginalCobleGluedOldArm K
local notation "V" U:arg => originalCobleDVRSecondAffineOldOpen K v U
local notation "ρ" U:arg => originalCobleDVRSecondAffineReduction K v U
local notation "τ" U:arg => originalCobleDVRSecondAffineTau K v U

theorem original_Coble_first_exceptional_actual_affine_image_in_old
    (U : (Y).affineOpens) :
    ((originalCobleDVRFirstMarkedExceptionalIdeal K v).ideal U).map (ρ U) =
      (originalCobleOldExceptionalIdeal K).ideal (V U) := by
  let g := originalCobleDVROldToFirst K v
  let J := originalCobleDVRFirstMarkedExceptionalIdeal K v
  have hg : (g.appLE U.val (V U).val le_rfl).hom = ρ U :=
    congrArg CommRingCat.Hom.hom (g.app_eq_appLE (U := U.val)).symm
  have h := actual_affine_ideal_comap_map_on_section_restriction J g U (V U) le_rfl
  rw [hg] at h
  exact h.symm.trans (congrArg (fun I : (O).IdealSheafData => I.ideal (V U))
    (originalCobleDVRFirstMarkedExceptionalIdeal_specializes K v))

def originalCobleDVRFirstTauQuotientReadback (U : (Y).affineOpens) :
    (Γ(Y,U.val) ⧸ Ideal.span (Set.singleton (τ U))) ≃+* Γ(O,(V U).val) :=
  (Ideal.quotEquivOfEq (originalCobleDVRSecondAffineReduction_kernel K v U).symm).trans
    ((ρ U).quotientKerEquivOfSurjective (originalCobleDVRSecondAffineReduction_surjective K v U))

theorem original_Coble_first_tau_quotient_reads_exact_reduction
    (U : (Y).affineOpens) (a : Γ(Y,U.val)) :
    originalCobleDVRFirstTauQuotientReadback K v U (Ideal.Quotient.mk
      (Ideal.span (Set.singleton (τ U))) a) = (ρ U) a := by
  let A := Γ(Y,U.val)
  let B := Γ(O,(V U).val)
  let f : A →+* B := ρ U
  let I : Ideal A := Ideal.span (Set.singleton (τ U))
  let h : I = f.ker := (originalCobleDVRSecondAffineReduction_kernel K v U).symm
  let e₁ : A ⧸ I ≃+* A ⧸ f.ker := Ideal.quotEquivOfEq h
  let hs : Function.Surjective f := originalCobleDVRSecondAffineReduction_surjective K v U
  let e₂ : A ⧸ f.ker ≃+* B := f.quotientKerEquivOfSurjective hs
  change e₂ (e₁ (Ideal.Quotient.mk I a)) = f a
  have h₁ : e₁ (Ideal.Quotient.mk I a) = Ideal.Quotient.mk f.ker a :=
    Ideal.quotEquivOfEq_mk h a
  have h₂ : e₂ (Ideal.Quotient.mk f.ker a) = f a :=
    RingHom.quotientKerEquivOfSurjective_apply_mk hs a
  exact (congrArg e₂ h₁).trans h₂

theorem original_Coble_first_exceptional_pair_regular_on_actual_affine
    (U : (Y).affineOpens) (u : Γ(Y,U.val)) (u₀ : Γ(O,(V U).val))
    (hu : (originalCobleDVRFirstMarkedExceptionalIdeal K v).ideal U = Ideal.span (Set.singleton u))
    (hu₀ : (originalCobleOldExceptionalIdeal K).ideal (V U) = Ideal.span (Set.singleton u₀))
    (hr : IsRegular u₀) :
    IsLeftRegular (τ U) ∧ IsLeftRegular (Ideal.Quotient.mk (Ideal.span (Set.singleton (τ U))) u) := by
  let f := ρ U
  let B := Γ(O,(V U).val)
  have hs : Ideal.span (Set.singleton (f u)) = Ideal.span (Set.singleton u₀) := by
    calc
      _ = (Ideal.span (Set.singleton u)).map f :=
        ((Ideal.map_span f (Set.singleton u)).trans (congrArg Ideal.span Set.image_singleton)).symm
      _ = ((originalCobleDVRFirstMarkedExceptionalIdeal K v).ideal U).map f :=
        congrArg (Ideal.map f) hu.symm
      _ = _ := (original_Coble_first_exceptional_actual_affine_image_in_old K v U).trans hu₀
  have hb : u₀ ∈ Ideal.span (Set.singleton (f u)) := by
    rw [hs]
    exact Ideal.subset_span (Set.mem_singleton u₀)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hb
  have hf : IsLeftRegular (f u) := by
    intro x y he
    apply hr.left
    rw [hb]
    calc
      f u * b * x = b * (f u * x) := by ac_rfl
      _ = b * (f u * y) := congrArg (fun d : B => b*d) he
      _ = f u * b * y := by ac_rfl
  refine ⟨(originalCobleDVRFirst_everyOpen_tau_regular K v U.val).left,?_⟩
  let E := originalCobleDVRFirstTauQuotientReadback K v U
  intro x y hxy
  apply E.injective
  apply hf
  have hE : E (Ideal.Quotient.mk (Ideal.span (Set.singleton (τ U))) u) = f u :=
    original_Coble_first_tau_quotient_reads_exact_reduction K v U u
  have h := congrArg E hxy
  rw [map_mul, map_mul, hE] at h
  exact h

end
end EPIPaperISexticProj.E0AlgebraicSpecialization
