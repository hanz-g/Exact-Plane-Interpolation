import EPIPaperIActualRelativeMarkedWholeLine
import EPIPaperICommonLatticeIsometry
import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Basic

/-! Paper I, Section 2. The chosen central marked surface embeds as the schematic strict
transform after blowing up the curve. -/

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
/-! Retain the ten actual marked exceptional lines on the chosen central map. -/
variable {R S : Type u} [CommRing R] [CommRing S]
  {W : Ten → Fin 2 → R} {U : Ten → Fin 2 → S}

/-- Recover all marked base change data for the very same central map. -/
theorem marked_fibre (d : Separated W) (σ : R →+* S)
    (h : PlaneBase.change σ W = U) (j : Surface U ⟶ Surface W)
    (p : down U ≫ planeMap σ = j ≫ down W)
    (a : IsPullback j (BlowCenter.family U) (BlowCenter.family W) (ofRing σ)) :
    FiberEquation.Over W σ U j := by
  refine ⟨h,h ▸ apart σ d,a,a.of_bot p.symm (plane_square σ) |>.flip,?_⟩
  change ((centre W).comap (down W)).comap j = (centre U).comap (down U)
  rw [← comap_comp,← p,comap_comp,← center σ d,h]
end

section
/-! The old component is the actual schematic strict transform of the closed fibre. -/
variable {E B : Scheme.{u}} (I : E.IdealSheafData) (j : E ⟶ B) [IsClosedImmersion j]
  (c : I.IsEffectiveCartier)

abbrev totalCentre := (I.subschemeι ≫ j).ker

theorem old_intersection : (totalCentre I j).comap j = I :=
  (Scheme.Hom.comap_ker_comp_of_isClosedImmersion I.subschemeι j).trans (ker_subschemeι _)

include c in
theorem old_cut : ((totalCentre I j).comap j).IsEffectiveCartier := by
  rw [old_intersection]; exact c

abbrev oldEmbedding : E ⟶ (totalCentre I j).blowup :=
  (totalCentre I j).blowupLift j (old_cut I j c)

theorem old_closed : IsClosedImmersion (oldEmbedding I j c) :=
  (totalCentre I j).isClosedImmersion_blowupLift j _

theorem old_projection : oldEmbedding I j c ≫ (totalCentre I j).blowupToBase = j :=
  (totalCentre I j).blowupLift_blowupToBase j _

theorem old_strict :
    ∃ g : ((totalCentre I j).blowupMap j).ker.subscheme ≅ E,
      g.inv ≫ ((totalCentre I j).blowupMap j).ker.subschemeι = oldEmbedding I j c ∧
      g.hom ≫ j = ((totalCentre I j).blowupMap j).ker.subschemeι ≫
        (totalCentre I j).blowupToBase :=
  ⟨(totalCentre I j).blowupStrictTransformIso j (old_cut I j c),
    (totalCentre I j).blowupStrictTransformIso_inv_subschemeι j _,
    (totalCentre I j).blowupStrictTransformIso_hom_comp j _⟩
end

end
end EPI.Incidence.Coble.NormalPencil
