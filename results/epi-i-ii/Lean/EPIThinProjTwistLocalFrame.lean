/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import EPIActualOpenModuleFrame

/-! Only the local coordinates and ring inverse of the pinned TauCeti
TwistingSheaf.LocalTriviality chart proof, retargeted to the existing open module section
constructor without importing the line-bundle and symmetric-algebra subtree. No alternative
twisting sheaf. -/
noncomputable section

open CategoryTheory HomogeneousLocalization Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Proj

universe u

variable {A : Type u} {σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]

namespace twistingSheaf

variable (n : ℤ) (f : A) (hf : f ∈ 𝒜 1) (U : (Proj 𝒜).Opens)
  (hU : U ≤ basicOpen 𝒜 f)

/-- The standard basis section `fⁿ` of `𝒪(n)` on an open contained in `D₊(f)`, for
a homogeneous element `f` of degree one. -/
def epiThinChartGenerator : Γ(twistingSheaf 𝒜 n, U) :=
  const (i := (-n).toNat) (j := n.toNat) (by omega)
    (f ^ n.toNat) (f ^ (-n).toNat)
    (by simpa using SetLike.pow_mem_graded n.toNat hf)
    (by simpa using SetLike.pow_mem_graded (-n).toNat hf) U
    (fun x hx ↦ fun h ↦ hU hx (x.isPrime.mem_of_pow_mem _ h))

/-- The standard basis section is the fraction `f ^ n.toNat / f ^ (-n).toNat`. -/
@[simp]
theorem epiThinChartGenerator_apply (x : U) :
    (epiThinChartGenerator n f hf U hU).val x =
      Localization.mk (f ^ n.toNat)
        ⟨f ^ (-n).toNat, fun h ↦ hU x.property (x.val.isPrime.mem_of_pow_mem _ h)⟩ :=
  (rfl)

/-- The standard basis sections commute with restriction. -/
@[simp]
theorem res_epiThinChartGenerator {V : (Proj 𝒜).Opens} (i : V ⟶ U) :
    (twistingSheaf 𝒜 n).presheaf.map i.op (epiThinChartGenerator n f hf U hU) =
      epiThinChartGenerator n f hf V (i.le.trans hU) :=
  (rfl)

/-- The standard basis sections in opposite degrees multiply to one in each localization. -/
theorem epiThinChartGenerator_apply_mul_epiThinChartGenerator_neg_apply (x : U) :
    (epiThinChartGenerator n f hf U hU).val x * (epiThinChartGenerator (-n) f hf U hU).val x = 1 := by
  let := x.val.isPrime
  simp only [epiThinChartGenerator_apply, neg_neg]
  rw [Localization.mk_mul, mul_comm (f ^ n.toNat)]
  exact Localization.mk_self
    (⟨f ^ (-n).toNat, fun h ↦ hU x.property (x.val.isPrime.mem_of_pow_mem _ h)⟩ *
      ⟨f ^ n.toNat, fun h ↦ hU x.property (x.val.isPrime.mem_of_pow_mem _ h)⟩ :
        x.val.asHomogeneousIdeal.toIdeal.primeCompl)

open ProjectiveSpectrum.TwistingSheaf

private def epiThinChartInverse (s : Γ(twistingSheaf 𝒜 n, U)) : Γ(twistingSheaf 𝒜 0, U) :=
  ⟨s.val * (epiThinChartGenerator (-n) f hf U hU).val, by
    apply (mem_sectionsAddSubgroup_iff _).mpr
    simpa only [add_neg_cancel] using
      isLocallyFraction_mul s.property (epiThinChartGenerator (-n) f hf U hU).property⟩

private theorem epiThinChartInverse_apply (s : Γ(twistingSheaf 𝒜 n, U)) (x : U) :
    (epiThinChartInverse n f hf U hU s).val x =
      s.val x * (epiThinChartGenerator (-n) f hf U hU).val x :=
  (rfl)

/-- Multiplication by `fⁿ` trivializes the sections of `𝒪(n)` on every open contained in
the degree-one chart `D₊(f)`. -/
def epiThinChartSectionsLinearEquiv :
    Γ(Proj 𝒜, U) ≃ₗ[Γ(Proj 𝒜, U)] Γ(twistingSheaf 𝒜 n, U) where
  toFun a := a • epiThinChartGenerator n f hf U hU
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _
  invFun s := (sectionsLinearEquivTwistingSheafZero 𝒜 U).symm (epiThinChartInverse n f hf U hU s)
  left_inv a := Subtype.ext <| funext fun x ↦ HomogeneousLocalization.val_injective _ <| by
    simp only [sectionsLinearEquivTwistingSheafZero_symm_apply_val U _ x,
      epiThinChartInverse_apply n f hf U hU _ x, smul_apply a _ x,
      mul_assoc, epiThinChartGenerator_apply_mul_epiThinChartGenerator_neg_apply n f hf U hU x, mul_one]
  right_inv s := ext fun x ↦ by
    simp only [smul_apply _ _ x, sectionsLinearEquivTwistingSheafZero_symm_apply_val U _ x,
      epiThinChartInverse_apply n f hf U hU s x, mul_assoc,
      mul_comm ((epiThinChartGenerator (-n) f hf U hU).val x),
      epiThinChartGenerator_apply_mul_epiThinChartGenerator_neg_apply n f hf U hU x, mul_one]

/-- An actual degree-one projective chart carries the structure-sheaf
frame of the actual twisting module of every integer twist. -/
def epiThinChartIso (n : ℤ) (f : A) (hf : f ∈ 𝒜 1) :
    (show (basicOpen 𝒜 f).toScheme.Modules from
      SheafOfModules.unit (basicOpen 𝒜 f).toScheme.ringCatSheaf) ≅
      (twistingSheaf 𝒜 n).restrict (basicOpen 𝒜 f).ι := by
  refine EPI.ActualOpenModuleFrame.frameIso (twistingSheaf 𝒜 n) (basicOpen 𝒜 f)
    (epiThinChartGenerator n f hf (basicOpen 𝒜 f) le_rfl) ?_
  intro V hV
  exact (epiThinChartSectionsLinearEquiv n f hf V hV).bijective

end twistingSheaf
end AlgebraicGeometry.Proj
