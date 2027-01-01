import EPIPaperICommonNestedFamily094
import EPIPaperICommonNormalParameterTrim093

/-! I 2.6. The parameter in the composed ideal agrees with the first arrow from the actual family. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.NormalDirections.Tangent
open EPI.ExtRow.Thickening
open EPI.Incidence.Coble.NormalPencil
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}}

section
/-! Paper I, Proposition 2.6. Restricted multiplication as an ideal section on the iterated pullback. -/
variable (j : X ⟶ Y)

theorem pulled_any (M : Y.Modules) (a : unitLine Y ⟶ M) :
    ((pullback j).obj M).unitHomEquivTop (pulledUnit j a) =
      j.pullbackSections M ⊤ (M.unitHomEquivTop a) := by
  have h := pulled_value j M (M.unitHomEquivTop a)
  exact (congrArg (fun z => ((pullback j).obj M).unitHomEquivTop (pulledUnit j z))
    (M.unitHomEquivTop.symm_apply_apply a).symm).trans h

theorem pulled_twice (i : Z ⟶ X) (M : Y.Modules) (a : unitLine Y ⟶ M) :
    pulledUnit (i ≫ j) a ≫ (pullbackComp i j).inv.app M =
      pulledUnit i (pulledUnit j a) := by
  apply ((pullback i).obj ((pullback j).obj M)).unitHomEquivTop.injective
  refine (unitHomEquivTop_comp _ _ ((pullbackComp i j).inv.app M)).trans ?_
  rw [pulled_any,pulled_any,pulled_any]
  exact j.pullbackSections_comp M ⊤ i _

variable (H : Y.IdealSheafData) (x : Γ(Y,⊤)) (hx : x ∈ H.sections ⊤)

include hx in
theorem ambient_multiplier (u : line Y ⟶ H.sheaf)
    (eq : u ≫ H.sheafι = globalSectionsSmul (line Y) x) :
    u = H.sheaf.unitHomEquivTop.symm (H.sectionMk x hx) := by
  apply H.sheaf.unitHomEquivTop.injective
  rw [H.sheaf.unitHomEquivTop.apply_symm_apply]
  apply H.sheafι_app_injective
  refine (unitHomEquivTop_comp H.sheaf u H.sheafι).symm.trans ?_
  refine (congrArg (line Y).unitHomEquivTop eq).trans ?_
  refine Eq.trans ?_ (H.sheafι_app_sectionMk x hx).symm
  change (globalSectionsSmul (line Y) x).app ⊤ (1 : Γ(Y,⊤)) = x
  exact (globalSectionsSmul_app_top_apply (line Y) x (1 : Γ(Y,⊤))).trans (mul_one x)
end

section
/-! Paper I, Proposition 2.6. The left arrow into the composite conormal is the actual linear term of the parameter. -/
variable (K : Type u) [Field K] [Y.Over (Spec (.of K))] [X.Over (Spec (.of K))]
  (j : X ⟶ Y) [j.IsOver (Spec (.of K))] [IsClosedImmersion j]
  [Smooth (X ↘ Spec (.of K))]
  (t : Parameter j) (I : X.IdealSheafData) {x : Γ(Y,⊤)} (u : Induced j x t)

/-- Track the left arrow into the literal composite conormal, not only
its image submodule. -/
theorem curve_i :
    (curve K j t I).i =
      ((pullbackObjUnitIso I.subschemeι).inv ≫ (pullback I.subschemeι).map t.hom) ≫
        inc j I :=
  framed_i (curveRaw K j I) (onCurveParameter j t I)

include u in
theorem curve_linear (hx : (I.subschemeι ≫ j).appTop x = 0) :
    linearTerm (I.subschemeι ≫ j) x hx ≫
      (pullbackComp I.subschemeι j).inv.app (ambientIdeal j I).sheaf =
      (curve K j t I).i := by
  obtain ⟨a,ha,f⟩ := u
  let l := j.ker.sheafHomOfLE (in_ambient j I)
  have g : (a ≫ l) ≫ (ambientIdeal j I).sheafι = globalSectionsSmul (line Y) x :=
    (Category.assoc a l _).trans
      ((congrArg (a ≫ ·) (j.ker.sheafHomOfLE_sheafι (in_ambient j I))).trans ha)
  have e := ambient_multiplier (ambientIdeal j I) x
    ((I.subschemeι ≫ j).mem_ker_sections_iff.mpr hx) (a ≫ l) g
  have h : linearTerm (I.subschemeι ≫ j) x hx = pulledUnit (I.subschemeι ≫ j) (a ≫ l) :=
    congrArg (pulledUnit (I.subschemeι ≫ j)) e.symm
  rw [h,pulled_twice,curve_i]
  unfold pulledUnit inc l
  rw [f]
  simp only [pullback_ε,Functor.map_comp,Category.assoc]
end

end
end EPI.Incidence.NormalDirections.Nested
