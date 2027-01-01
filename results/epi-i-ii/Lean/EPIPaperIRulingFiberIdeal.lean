import EPIPaperIRulingLocalTest

/-! The exceptional part is precisely the scheme-theoretic union of the distinct sections. -/
namespace EPI.Incidence.Coble.RulingPoint
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Coble.Copies
open EPI.Incidence.Marked (FieldOfDefinition)
open Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {n : ℕ}
variable {X Y Z U : Scheme.{u}} {J : U.IdealSheafData}
variable {I O L : J.blowup.IdealSheafData} {t : Tags K J n}
variable {b : X ⟶ U} {φ : X ⟶ SpecOf K} {f : Fin n → (X ⟶ J.blowup)}

open EPI.Incidence.Coble.ModifiedChart (exceptional residual)
variable [IsClosedImmersion b]

theorem Sections.kernel (v : Sections J I b f) (e : b.ker = J) :
    I ⊔ ModifiedChart.exceptional J = ⨅ j, (f j).ker := by
  apply le_antisymm
  · apply le_iInf
    intro j
    refine sup_le (v.inside j) ?_
    rw [ModifiedChart.exceptional,← le_map_iff_comap_le,map_ker,v.above,e]
  apply order_of_local
  intro R _ _ z h
  obtain ⟨s,k⟩ := sup_le_iff.mp h
  rw [ModifiedChart.exceptional,← le_map_iff_comap_le,map_ker] at k
  replace k := e.le.trans k
  let y := IsClosedImmersion.lift b (z ≫ J.blowupToBase) k
  obtain ⟨j,u,_⟩ := v.fibers y z (IsClosedImmersion.lift_fac _ _ _).symm s
  rw [u]
  exact (iInf_le _ j).trans (Scheme.Hom.le_ker_comp _ _)

theorem Sections.closed [IsSeparated J.blowupToBase] (v : Sections J I b f)
    (j : Fin n) : IsClosedImmersion (f j) := by
  have : IsClosedImmersion (f j ≫ J.blowupToBase) := by rw [v.above];infer_instance
  exact IsClosedImmersion.of_comp _ J.blowupToBase

theorem Sections.separate [IsSeparated J.blowupToBase] (v : Sections J I b f)
    {i j : Fin n} (u : i ≠ j) : (f i).ker ⊔ (f j).ker = ⊤ := by
  have := v.closed
  apply top_unique
  apply order_of_local
  intro R _ _ z h
  obtain ⟨l,r⟩ := sup_le_iff.mp h
  let x := IsClosedImmersion.lift (f i) z l
  let y := IsClosedImmersion.lift (f j) z r
  have a : x ≫ f i = z := IsClosedImmersion.lift_fac _ _ _
  have d : y ≫ f j = z := IsClosedImmersion.lift_fac _ _ _
  have p : z ≫ J.blowupToBase = x ≫ b := by rw [← a,Category.assoc,v.above]
  have q : x = y := by
    rw [← cancel_mono b,← p,← d,Category.assoc,v.above]
  have w := v.fibers x z p ((v.inside i).trans l)
  exact (u (w.unique a.symm (q.symm ▸ d.symm))).elim

end
end EPI.Incidence.Coble.RulingPoint
