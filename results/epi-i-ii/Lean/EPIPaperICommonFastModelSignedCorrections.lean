import EPIPaperICommonFastModelGraphMultidegree

/-! I, §7.2. Signed horizontal divisors and their residual classes. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open Scheme.Modules CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedLineSourceIso
open EPI.NativeBinaryClosedUnionHOne
variable {X Y Z C S : Scheme.{u}} {I J : X.IdealSheafData}
open TauCeti (tensorPow)
open CategoryTheory.Functor MonoidalCategory
variable (j : Y ⟶ X) {M N : X.Modules} {L : InvertibleSheaf X}

section
/-! I, §7.2. Restrict a signed sum of horizontal divisors to one component. -/
open TauCeti.AlgebraicGeometry.Chow
open TwoWeights.Applications (degree_zero_on_line)
variable {ι : Type} [Fintype ι]

/-- A signed sum of horizontal divisors on the regular model, in the
Picard group. It is defined for every integral multidegree. -/
def correction (D : ι → LineBundleClass X) (n : ι → ℤ) : LineBundleClass X :=
  ∏ s, D s ^ n s

theorem correction_pull (D : ι → LineBundleClass X) (n : ι → ℤ) (j : Y ⟶ X) :
    LineBundleClass.pullback j (correction D n) =
      correction (fun s => LineBundleClass.pullback j (D s)) n := by
  change pullbackHom j (∏ s, D s ^ n s) = ∏ s, pullbackHom j (D s) ^ n s
  rw [map_prod]
  exact Finset.prod_congr rfl (fun _ _ => map_zpow _ _ _)

theorem correction_single (D : ι → LineBundleClass X) (n : ι → ℤ) (j : Y ⟶ X)
    (s : ι) (e : ∀ t, t ≠ s → LineBundleClass.pullback j (D t) = 1) :
    LineBundleClass.pullback j (correction D n) = LineBundleClass.pullback j (D s) ^ n s := by
  rw [correction_pull,correction,Finset.prod_eq_single s]
  · intro t _ h;rw [e t h,one_zpow]
  simp

theorem correction_away (D : ι → LineBundleClass X) (n : ι → ℤ) (j : Y ⟶ X)
    (e : ∀ t, LineBundleClass.pullback j (D t) = 1) :
    LineBundleClass.pullback j (correction D n) = 1 := by
  rw [correction_pull,correction]
  exact Finset.prod_eq_one (fun z _ => by rw [e,one_zpow])
end

section
/-! I, §7.2. The residual class after subtracting the signed horizontal divisor. -/
open TauCeti.AlgebraicGeometry.Chow
open TwoWeights.Applications (degree_zero_on_line)
variable {ι : Type} [Fintype ι]

/-- Remove the horizontal contribution, with the sign given by the original
multidegree. The result is unchanged away from the supporting sections. -/
def residual (T : LineBundleClass X) (D : ι → LineBundleClass X) (n : ι → ℤ) :
    LineBundleClass X := T * correction D (fun i => - n i)

theorem residual_away (T : LineBundleClass X) (D : ι → LineBundleClass X) (n : ι → ℤ)
    (j : Y ⟶ X) (e : ∀ t, LineBundleClass.pullback j (D t) = 1) :
    LineBundleClass.pullback j (residual T D n) = LineBundleClass.pullback j T := by
  rw [residual,LineBundleClass.pullback_mul,correction_away _ _ _ e,mul_one]

theorem residual_on_line [Y.Over (Spec (.of K))]
    (E : Y ≅ projectiveLine K)
    (hE : E.hom ≫ projectiveLine K ↘ Spec (.of K) = Y ↘ Spec (.of K))
    (T : LineBundleClass X) (D : ι → LineBundleClass X) (n : ι → ℤ) (j : Y ⟶ X)
    (s : ι) (h : ∀ t, t ≠ s → LineBundleClass.pullback j (D t) = 1)
    (unit : eulerDegree K (LineBundleClass.pullback j (D s)) = 1)
    (l : eulerDegree K (LineBundleClass.pullback j T) = n s) :
    LineBundleClass.pullback j (residual T D n) = 1 := by
  let : E.hom.IsOver (Spec (.of K)) := (Scheme.Hom.isOver_iff _).mpr hE
  let : IsProper (Y ↘ Spec (.of K)) := by rw [← hE];infer_instance
  let : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    E.smoothOfRelativeDimension_one_of_projectiveLine
  have : IsIntegral Y := IsIntegral.of_isIso E.inv
  have := relativeDimensionLE_of_smoothOfRelativeDimension 1 (Y ↘ Spec (.of K))
  apply degree_zero_on_line E hE
  rw [residual,LineBundleClass.pullback_mul,correction_single _ _ _ s h,
    eulerDegree_mul_of_smooth,eulerDegree_zpow_of_isIntegral,unit,l]
  simp
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
