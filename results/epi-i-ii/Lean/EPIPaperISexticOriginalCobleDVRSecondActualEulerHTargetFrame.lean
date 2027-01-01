import EPIPaperISexticOriginalCobleDVRSecondActualEulerLaurentFrameGeometry
import EPIPaperISexticOriginalCobleDVRSecondWActualFramedRankBridge
import EPIPaperISexticOriginalCobleWCanonicalDirectFrameEdges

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

theorem original_Coble_actual_Euler_horizontal_target_direct_frame (d t : ℕ)
    (b : TargetFrames K (v K) (p_z K) d)
    (hb : OriginalCobleWCanonicalEulerTargetTransitions b) :
    let P₀ := P K d t b p₀
    let P₁ := P K d t b pYInf
    let T := H K
    let h₀ : T ≤ P₀.U := inf_le_left
    let h₁ : T ≤ P₁.U := inf_le_right
    let M := B K (v K) d
    let y := originalActualEulerYUnit K
    (nativeDirectSubopenFrame h₁ M P₁.targetFrame).hom =
      (O T.toScheme).globalSectionsSmul ((↑(y^(2*((d/6 : ℕ) : ℤ))) : Γ(T.toScheme,⊤)) *
          ((↑(y^(-(40*((d/6 : ℕ) : ℤ)))) : Γ(T.toScheme,⊤)) *
            (↑(y^(6*(d : ℤ))) : Γ(T.toScheme,⊤)))) ≫
      (nativeDirectSubopenFrame h₀ M P₀.targetFrame).hom :=
  original_Coble_W_canonical_direct_target_horizontal_edge K (v K) (p_z K) d b hb ⟨1⟩ ⟨0⟩ ⟨0⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
