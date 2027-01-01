import EPIPaperICommonNormalNestedCut094

/-! I 2.6. Right exactness for two closed immersions on a fixed central scheme. -/

namespace EPI.Incidence.NormalDirections.Nested
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualNormalConnecting EPI.ExtRow
open EPI.Incidence.Coble.TwoWeights.BridgeComparison
open scoped AlgebraicGeometry
universe u
variable {X Y Z : Scheme.{u}} (j : X ⟶ Y) (I : X.IdealSheafData)

section
/-! Paper I, Proposition 2.6. Right exactness of the conormal sequence of two successive closed immersions. -/
/-- All directions use exactly the same central scheme X. The
ambient scheme may vary, and j need not be a canonical inclusion. -/
abbrev ambientIdeal : Y.IdealSheafData := (I.subschemeι ≫ j).ker

theorem in_ambient : j.ker ≤ ambientIdeal j I :=
  I.subschemeι.le_ker_comp j

variable [IsClosedImmersion j]

theorem image_cut : (ambientIdeal j I).comap j = I :=
  (Scheme.Hom.comap_ker_comp_of_isClosedImmersion I.subschemeι j).trans I.ker_subschemeι

abbrev twice (M : Y.Modules) :=
  (pullback I.subschemeι).obj ((pullback j).obj M)

def inc : (pullback I.subschemeι).obj ((pullback j).obj j.ker.sheaf) ⟶ twice j I (ambientIdeal j I).sheaf :=
  (pullback I.subschemeι).map ((pullback j).map (j.ker.sheafHomOfLE (in_ambient j I)))

def out : twice j I (ambientIdeal j I).sheaf ⟶ conormal I :=
  (pullback I.subschemeι).map (cutHom j (ambientIdeal j I) I (image_cut j I))

theorem inc_out : inc j I ≫ out j I = 0 := by
  unfold inc out
  rw [← Functor.map_comp,cut_zero j.ker j (ambientIdeal j I) I (image_cut j I)
    rfl (in_ambient j I), Functor.map_zero]

theorem out_epi : Epi (out j I) := by
  have := cutHom_epi j (ambientIdeal j I) I (image_cut j I)
  unfold out
  infer_instance

theorem conormal_exact :
    (ShortComplex.mk (inc j I) (out j I) (inc_out j I)).Exact := by
  have := out_epi j I
  apply ShortComplex.exact_of_g_is_cokernel
  apply Limits.CokernelCofork.IsColimit.ofπ' (out j I) (inc_out j I)
  intro M w z
  exact Classical.indefiniteDescription _ (cut_factor j.ker j (ambientIdeal j I) I
    (image_cut j I) rfl (in_ambient j I) I.subschemeι w z)
end

end
end EPI.Incidence.NormalDirections.Nested
