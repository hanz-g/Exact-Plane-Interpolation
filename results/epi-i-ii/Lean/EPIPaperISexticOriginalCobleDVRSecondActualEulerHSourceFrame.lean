import EPIPaperISexticOriginalCobleDVRSecondActualEulerFramedCellSourceDirectRestriction

/-! The same actual W Euler-cell frame restrictions, specialized from the
strict canonical direct edges without constructing another large record. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj OriginalWNativeHomGeometry
open AlgebraicGeometry CategoryTheory Scheme.Modules
open EPI.ActualOpenDualFrame EPI.ActualNativeLaurentChartReadback
open scoped AlgebraicGeometry Polynomial
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev p_z := originalCobleDVRSecondActualEulerProjection K
private abbrev H := originalActualEulerHOpen K
private abbrev V := originalActualEulerVOpen K
private abbrev p₀ := originalActualEulerP00.{u}
private abbrev pYInf := originalActualEulerPYInfinity.{u}
private abbrev pZInf := originalActualEulerPZInfinity.{u}
private abbrev P (d t : ℕ) (b : TargetFrames K (v K) (p_z K) d) (s : Cell.{u}) :=
  originalCobleDVRSecondActualEulerFramedPolynomialCell K d t b s

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem original_Coble_actual_Euler_horizontal_source_direct_frame (d t : ℕ)
    (b : TargetFrames K (v K) (p_z K) d) :
    let P₀ := P K d t b p₀
    let P₁ := P K d t b pYInf
    let T := H K
    let h₀ : T ≤ P₀.U := inf_le_left
    let h₁ : T ≤ P₁.U := inf_le_right
    let M := A K (v K) t
    let y := originalActualEulerYUnit K
    (nativeDirectSubopenFrame h₁ M P₁.sourceFrame).hom =
      (O T.toScheme).globalSectionsSmul (↑(y^(-(20*(t : ℤ)))) : Γ(T.toScheme,⊤)) ≫
      (nativeDirectSubopenFrame h₀ M P₀.sourceFrame).hom := by
  let P₀ := P K d t b p₀
  let P₁ := P K d t b pYInf
  let T := H K
  let h₀ : T≤P₀.U := inf_le_left
  let h₁ : T≤P₁.U := inf_le_right
  let M := A K (v K) t
  let y := originalActualEulerYUnit K
  let r : Γ(T.toScheme,⊤) := ↑(y^(-(20*(t : ℤ))))
  have hL := original_Coble_actual_Euler_framed_cell_source_direct_restriction K d t b p₀ T h₀
  have hR := original_Coble_actual_Euler_framed_cell_source_direct_restriction K d t b pYInf T h₁
  have hE := original_Coble_W_canonical_direct_source_horizontal_edge K (v K) (p_z K) t ⟨1⟩ ⟨0⟩ ⟨0⟩
  exact hR.trans (hE.trans (congrArg
    (fun f => (O T.toScheme).globalSectionsSmul r ≫ f) hL.symm))


end EPIPaperISexticProj.E0AlgebraicSpecialization
