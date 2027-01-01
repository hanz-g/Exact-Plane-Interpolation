import EPIPaperIEulerRationalPoint

/-! The reduced seam computes the full Euler term, including the residue field structures. -/
namespace EPI.Incidence.Coble.CurveEuler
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
open EPI.Incidence.Coble.TwoBranches
open Scheme.Modules

open CategoryTheory CategoryTheory.Limits
variable [X.Over (Spec (.of K))]
variable {M N : X.Modules} {a b c : ℤ} {d : ℕ}

variable {α : Type} [Fintype α] {b₀ : Y ⟶ SpecOf K} {D : Y.IdealSheafData}
variable {p : α → (SpecOf K ⟶ Y)}

theorem separate_images (f : α → (Y ⟶ X)) [∀ i, IsClosedImmersion (f i)]
    (r : ∀ i j, i ≠ j → Disjoint (Set.range (f i)) (Set.range (f j)))
    (q : ∀ i, Value K (f i).ker.pushforwardSubscheme (d+1) 1) (hd : d ≤ 1) :
    Value K (⨅ i, (f i).ker).pushforwardSubscheme (d+1) (Fintype.card α : ℤ) := by
  refine separate_sum _ ?_ q hd
  intro i j n
  have h := r i j n
  rw [← support_range,← support_range] at h
  exact disjoint_iff.mpr (bot_unique fun y hy => Set.disjoint_left.mp h hy.1 hy.2 |>.elim)

theorem at_seam (f : Y ⟶ X) [IsClosedImmersion f] (c : OldNodes.Cut b₀ D p)
    (w : f ≫ X ↘ Spec (.of K) = b₀) :
    Value K (D.map f).pushforwardSubscheme 1 (Fintype.card α : ℤ) := by
  have := c.closed
  rw [TwoBranches.split f c]
  refine separate_images _ (fun _ _ n => disjoint_comp _ _ f (c.ranges n)) ?_ (Nat.zero_le _)
  intro i
  exact at_point _ (by rw [Category.assoc,w,c.ground])

end
end EPI.Incidence.Coble.CurveEuler
