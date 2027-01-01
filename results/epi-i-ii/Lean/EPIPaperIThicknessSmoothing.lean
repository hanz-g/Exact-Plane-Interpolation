import EPIPaperIThicknessComparison

/-! Smoothing data including thickness one at every non-domain point of the entire special fibre. -/
namespace EPI.Incidence.Coble.Thickness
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
variable {X Y Z U : Scheme.{u}}
variable {I J : X.IdealSheafData} {x : X}
open EPI.Incidence.Coble.TwoBranches
open IsLocalRing
open scoped nonZeroDivisors
variable {D O E : X.IdealSheafData}

open EPI.Incidence.Coble.Hypersurface (principal)
variable {p : X ⟶ SpecOf (PowerSeries K)}

structure SmoothingData (p : X ⟶ SpecOf (PowerSeries K)) (D O E C T : X.IdealSheafData)
    (n : ℕ) : Prop where
  family : Thickness.Family p D O E
  regular : TauCeti.AlgebraicGeometry.IsRegular D.subscheme
  central : (principal (PowerSeries.X : PowerSeries K)).comap p = T
  localForm : LocalForm K (D ⊔ T) C
  split : SplitCurve K n (D ⊔ T).subscheme
  equation : ∀ y : D.subscheme, D.subschemeι y ∈ C.support →
    ∃ a b : D.subscheme.presheaf.stalk y, a*b = time (baseMap D p) y ∧
      Ideal.span {a,b} = maximalIdeal (D.subscheme.presheaf.stalk y) ∧
      a ∈ nonZeroDivisors _ ∧ b ∈ nonZeroDivisors _ ∧
      axis D O y = Ideal.span {a} ∧ axis D E y = Ideal.span {b}

theorem assemble [IsAlgClosed K] {C T : X.IdealSheafData}
    (c : Thickness.Family p D O E)
    (h : O * E = T) (w : (D ⊔ O) ⊔ (D ⊔ E) = C) (r : LocalForm K (D ⊔ T) C)
    (s : Nat.card ↥C.support = n) : SmoothingData p D O E C T n := by
  refine ⟨c,c.regular,c.divisor.trans h,r,r.count s,?_⟩
  intro y hy
  rw [← w] at hy
  exact c.thickness_one y hy

end
end EPI.Incidence.Coble.Thickness
