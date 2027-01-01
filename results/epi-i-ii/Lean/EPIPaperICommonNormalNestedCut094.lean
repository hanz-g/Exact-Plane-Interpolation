import EPICohomologyRestrictionIso
import TauCeti.AlgebraicGeometry.Modules.Differentials.Conormal
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import EPIPaperIBridgeComparisonOldQuotientAfterPullback

/-! I, 2.6. Restrict the composite ideal through both immersions and retain its universal quotient. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.Coble.TwoWeights.BridgeComparison
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}} (J : Y.IdealSheafData) (I : J.subscheme.IdealSheafData)

section
/-! Paper I, Proposition 2.6. Restriction of the composite ideal to the intermediate scheme. -/
/-- The ideal in the total space, before either restriction. -/
abbrev combined : Y.IdealSheafData := (I.subschemeι ≫ J.subschemeι).ker

theorem bottom_le : J ≤ combined J I := by
  have h := I.subschemeι.le_ker_comp J.subschemeι
  rw [J.ker_subschemeι] at h
  exact h

def ambientIn : J.sheaf ⟶ (combined J I).sheaf :=
  J.sheafHomOfLE (bottom_le J I)

theorem ambientIn_ι : ambientIn J I ≫ (combined J I).sheafι = J.sheafι :=
  J.sheafHomOfLE_sheafι _

theorem comap_combined : (combined J I).comap J.subschemeι = I :=
  (Scheme.Hom.comap_ker_comp_of_isClosedImmersion I.subschemeι J.subschemeι).trans
    I.ker_subschemeι

variable (g : X ⟶ Y) (H : Y.IdealSheafData)
  (L : X.IdealSheafData) (h : H.comap g = L)

def cutHom : (pullback g).obj H.sheaf ⟶ L.sheaf :=
  H.pullbackSheafHom g ≫ eqToHom (congrArg Scheme.IdealSheafData.sheaf h)

theorem cutHom_epi : Epi (cutHom g H L h) := by
  unfold cutHom
  infer_instance

theorem cut_section (U : Y.Opens) (s : Γ(H.sheaf,U)) :
    L.sheafι.app (g ⁻¹ᵁ U) ((cutHom g H L h).app (g ⁻¹ᵁ U) (g.pullbackSections H.sheaf U s)) =
      g.app U (H.sheafι.app U s) := by
  subst L
  rw [cutHom, eqToHom_refl, Category.comp_id]
  exact (congrArg ((H.comap g).sheafι.app (g ⁻¹ᵁ U)).hom
    (H.pullbackSheafHom_app_unit_app g U s)).trans ((H.comap g).sheafι_app_sectionMk _ _)
end

section
/-! Paper I, Proposition 2.6. The original quotient of ideals persists under an arbitrary further pullback. -/
variable (g : X ⟶ Y) [IsClosedImmersion g] (H : Y.IdealSheafData)
  (L : X.IdealSheafData) (h : H.comap g = L) (hj : g.ker = J) (d : J ≤ H)

include hj

theorem cut_factor (i : Z ⟶ X) {N : Z.Modules}
    (w : (pullback i).obj ((pullback g).obj H.sheaf) ⟶ N)
    (z : (pullback i).map ((pullback g).map (J.sheafHomOfLE d)) ≫ w = 0) :
    ∃ p : (pullback i).obj L.sheaf ⟶ N, (pullback i).map (cutHom g H L h) ≫ p = w := by
  subst J L
  rw [cutHom,eqToHom_refl,Category.comp_id]
  exact factor_after i ((pullback g).map (g.ker.sheafHomOfLE d)) (H.pullbackSheafHom g) (fun _ f a => old_factor g H d f a) w z

theorem cut_zero :
    (pullback g).map (J.sheafHomOfLE d) ≫ cutHom g H L h = 0 := by
  subst J L
  rw [cutHom,eqToHom_refl,Category.comp_id]
  let a := pullbackPushforwardAdjunction g
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_left,transpose_zero g,a.homEquiv_unit]
  exact restrict_zero g H d
end

end
end EPI.Incidence.NormalDirections.Nested
