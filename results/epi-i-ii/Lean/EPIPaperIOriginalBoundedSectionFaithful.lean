import EPIPaperIActualPlaneFixedDegreeSection
import EPIPaperIOriginalX0BaseFrameCoefficient

/-! Recover the original bounded polynomial, not its polynomial function,
from the actual section of O(D), using the same X₀ frame. -/
open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

namespace EPIPaperI.OriginalBoundedSectionFaithful

open EPIPaperI.ActualPlaneChartZero EPIPaperI.ActualPlaneChartZero.NativeScheme
open EPIPaperI.ActualPlaneChartZero.NativeScheme.SectionReadback (top_le_preimage_originalOpen)
open EPIPaperI.ActualPlaneChartZero.NativeScheme.TwistFrame (x₀Frame)
open EPIPaperI.ActualPlaneFixedDegreeSection
open EPIPaperI.OriginalX0BaseFrameCoefficient (coefficientLin coefficientLin_frame)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem original_sectionFromBounded_restriction_eq_implies_same_polynomial
    {K : Type u} [Field K] (D : ℕ) (P Q : Poly₂ K)
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D)
    (h : (Proj.twistingSheaf (grade K) (D : ℤ)).presheaf.map
        (homOfLE (show originalOpen K ≤ ⊤ from le_top)).op (sectionFromBounded K D P hP) =
      (Proj.twistingSheaf (grade K) (D : ℤ)).presheaf.map
        (homOfLE (show originalOpen K ≤ ⊤ from le_top)).op (sectionFromBounded K D Q hQ)) : P = Q := by
  let U := originalOpen K
  let L := Proj.twistingSheaf (grade K) (D : ℤ)
  let k : U ⟶ U := homOfLE le_rfl
  let b : U ⟶ (⊤ : (originalPlane K).Opens) := homOfLE le_top
  let C := coefficientLin K D (le_rfl : U ≤ U)
  let w := x₀Frame K D
  have hRestr : L.presheaf.map k.op w = w := by
    have hk : k.op = 𝟙 (op U) := Subsingleton.elim _ _
    have hMap : L.presheaf.map k.op = 𝟙 (L.presheaf.obj (op U)) :=
      (congrArg L.presheaf.map hk).trans (L.presheaf.map_id (op U))
    exact ConcreteCategory.congr_hom hMap w
  have hOne : C w = 1 :=
    (congrArg C hRestr).symm.trans (coefficientLin_frame K D (le_rfl : U ≤ U))
  have hRead (G : Poly₂ K) (hG : G.totalDegree ≤ D) :
      C (L.presheaf.map b.op (sectionFromBounded K D G hG)) = originalX₀Coefficient K D G hG := by
    let a := originalX₀Coefficient K D G hG
    have hr : L.presheaf.map b.op (sectionFromBounded K D G hG) = a • w :=
      sectionFromBounded_restrict_X₀ K D G hG
    exact (congrArg C hr).trans ((C.map_smul a w).trans
      ((congrArg (fun z : Γ(originalPlane K, U) => a • z) hOne).trans (mul_one a)))
  have hh : originalX₀Coefficient K D P hP = originalX₀Coefficient K D Q hQ :=
    (hRead P hP).symm.trans ((congrArg C h).trans
      (hRead Q hQ))
  let f := (parameterization K).appLE U ⊤ (top_le_preimage_originalOpen K)
  let e := Scheme.ΓSpecIso (CommRingCat.of (Poly₂ K))
  have he : Function.Injective e.inv.hom := (ConcreteCategory.bijective_of_isIso e.inv).1
  exact he ((sectionFromBounded_originalCoefficient_appLE K D P hP).symm.trans
    ((congrArg f.hom hh).trans (sectionFromBounded_originalCoefficient_appLE K D Q hQ)))

theorem original_sectionFromBounded_eq_implies_same_polynomial
    {K : Type u} [Field K] (D : ℕ) (P Q : Poly₂ K)
    (hP : P.totalDegree ≤ D) (hQ : Q.totalDegree ≤ D)
    (h : sectionFromBounded K D P hP = sectionFromBounded K D Q hQ) : P = Q :=
  original_sectionFromBounded_restriction_eq_implies_same_polynomial D P Q hP hQ
    (congrArg (fun s : Γ(Proj.twistingSheaf (grade K) (D : ℤ), ⊤) =>
      (Proj.twistingSheaf (grade K) (D : ℤ)).presheaf.map
        (homOfLE (show originalOpen K ≤ ⊤ from le_top)).op s) h)

end EPIPaperI.OriginalBoundedSectionFaithful
