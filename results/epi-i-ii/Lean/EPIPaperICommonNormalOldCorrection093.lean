import EPIPaperICommonNormalOldTransform093

/-! Paper I, Section 2. Pull back the exceptional ideal and a signed twist to the old component. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open Hartogs ProjectiveMarks TwoWeights ActualSecondGeometry
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open TauCeti.AlgebraicGeometry.LineBundleClass
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! Pull back the marked class with any signed exceptional twist on the native blow-up. -/
variable {B U : Scheme.{u}} (A : B.IdealSheafData)

/-- The invertible ideal of the exceptional divisor, with its negative sign. -/
abbrev excMinus : InvertibleSheaf A.blowup :=
  A.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf

def corrected (M : InvertibleSheaf B) (n : ℤ) : InvertibleSheaf A.blowup :=
  ((InvertibleSheaf.pullback A.blowupToBase).obj M).tensorProduct
    ((excMinus A).tensorZPow n)

theorem corrected_pull (u : U ⟶ A.blowup) (M : InvertibleSheaf B) (n : ℤ) :
    LineBundleClass.pullback u (mk (corrected A M n)) =
      LineBundleClass.pullback (u ≫ A.blowupToBase) (mk M) *
        (LineBundleClass.pullback u (mk (excMinus A))) ^ n := by
  rw [corrected,mk_tensorProduct,mk_tensorZPow,LineBundleClass.pullback_mul,
    LineBundleClass.pullback_zpow,← LineBundleClass.pullback_mk,LineBundleClass.pullback_comp]
end

section
/-! The exceptional ideal pulls back to the actual Cartier ideal on the old component. -/
variable {E B : Scheme.{u}} (I : E.IdealSheafData) (j : E ⟶ B) [IsClosedImmersion j]
  (c : I.IsEffectiveCartier)

theorem old_exceptional :
    ((totalCentre I j).comap (totalCentre I j).blowupToBase).comap (oldEmbedding I j c) = I := by
  rw [← comap_comp,old_projection,old_intersection]

theorem old_exceptional_class :
    LineBundleClass.pullback (oldEmbedding I j c) (mk (excMinus (totalCentre I j))) =
      mk c.toInvertibleSheaf := by
  have h := old_exceptional I j c
  have a : (((totalCentre I j).comap (totalCentre I j).blowupToBase).comap
      (oldEmbedding I j c)).IsEffectiveCartier := h.symm ▸ c
  exact ((totalCentre I j).isEffectiveCartier_comap_blowupToBase.pullback_mk_toInvertibleSheaf
    (g:=oldEmbedding I j c) a).trans (mk_toInvertibleSheaf_congr a c h)

theorem corrected_old (M : InvertibleSheaf B) (n : ℤ) :
    LineBundleClass.pullback (oldEmbedding I j c) (mk (corrected (totalCentre I j) M n)) =
      LineBundleClass.pullback j (mk M) * (mk c.toInvertibleSheaf) ^ n := by
  rw [corrected_pull,old_projection,old_exceptional_class]
end

end
end EPI.Incidence.Coble.NormalPencil
