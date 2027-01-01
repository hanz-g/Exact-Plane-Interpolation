import EPIPaperICommonCoarseSimultaneousOrders

/-! I, §7.5. Transfer paired orders on each completed node to all the columns read by that same node. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Record one actual pair of completed branches, their ordinary generators and their exact column orders. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsClosedImmersion i] {y : Y}
  (M : X.Modules) (F : Fin (k+1) → X.Modules)
  {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
variable {M F} (a : IsoOn M (∏ᶜ F) U) {l : ∀ j, Chart s h (F j) (c j)}

open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}

/-- Paired order of a whole symmetric column expressed in the three
orders of the ordinary scalar and the two rank-two generators. -/
def columnOrders (d e z : ℤ × ℤ) (k : ℕ) (j : Fin (k+1)) : ℤ × ℤ :=
  (columnWeight d.1 e.1 z.1 k j,columnWeight d.2 e.2 z.2 k j)

theorem side_column (d e z : ℤ × ℤ) (j : Fin (k+1)) (a : Fin 2) :
    sideOrder (columnOrders d e z k j) a =
      columnWeight (sideOrder d a) (sideOrder e a) (sideOrder z a) k j := by
  unfold sideOrder
  split <;> rfl

structure OrderedColumns (B : ∀ j, OnFibre i (F j) D.O) (d e z : ℤ × ℤ) where
  character : Fin (k+1) → ℤ
  charts : ∀ j, Chart s h (F j) (character j)
  record : ColumnRead i M F t s h character a charts
  orders : ∀ j, TwoOrders h (B j) (charts j) (columnOrders d e z k j)
end

section
/-! I, §7.5. Read every power of a subline and quotient in one completed node of the total model. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsClosedImmersion i] {y : Y}
  (M : X.Modules) (F : Fin (k+1) → X.Modules)
  {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
variable {M F} (a : IsoOn M (∏ᶜ F) U) {l : ∀ j, Chart s h (F j) (c j)}

open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
variable {i t s h} {L : X.Modules}
    {u v₁ w₁ : ℤ} {d e z : ℤ × ℤ}
    {M N P : X.Modules}
    {a₀ : OnFibre i M D.O} {b₀ : OnFibre i N D.O} {c₀ : OnFibre i P D.O}
    {l₀ : Chart s h M u} {l₁ : Chart s h N v₁} {l₂ : Chart s h P w₁}

theorem ordered_column_read [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [N.IsFinitePresentation] [P.IsFinitePresentation]
    (g : TwoOrders h a₀ l₀ d) (f : TwoOrders h b₀ l₁ e) (v : TwoOrders h c₀ l₂ z)
    {a : IsoOn L (∏ᶜ columns M N P k) U} (q : AcceptsCharts i t s h a) :
    Nonempty (OrderedColumns i t s h a (a₀.col b₀ c₀ k) d e z) := by
  obtain ⟨p⟩ := q _ (powerColumn _ _ l₀ l₁ l₂ k)
  exact ⟨⟨_,_,p,fun j => g.col f v k j⟩⟩

theorem ordered_extension_read [IsLocallyNoetherian X] [M.IsFinitePresentation]
    [N.IsFinitePresentation] [P.IsFinitePresentation]
    (g : TwoOrders h a₀ l₀ (-d)) (f : TwoOrders h b₀ l₁ e) (v : TwoOrders h c₀ l₂ z)
    {a : IsoOn L (∏ᶜ columns (dualOf M) (product M N) P k) U}
    (q : AcceptsCharts i t s h a) :
    Nonempty (OrderedColumns i t s h a (a₀.dual.col (a₀.prod b₀) c₀ k) d (e-d) z) := by
  have := finite_dual M
  have := finite_product M N
  have l := g.dual
  have r := g.prod f
  rw [neg_neg] at l
  rw [neg_add_eq_sub] at r
  exact ordered_column_read l r v q
end

section
/-! I, §7.5. The recorded node supplies the column orders on every one of the actual principal overlaps. -/
open IsLocalRing Specialization Plumbing Descent EPI.Incidence.Coble.TwistedNode
variable {K : Type u} [Field K] {m : ℕ} {ξ : K} {ι : Type}
attribute [local instance] weightModule
open FirstRank (CompletedNode)
variable {k : ℕ} (i : Y ⟶ X) {π : X ⟶ Spec (.of (PowerSeries K))} {b : Y ⟶ Spec (.of K)}
  [IsClosedImmersion i] {y : Y}
  (M : X.Modules) (F : Fin (k+1) → X.Modules)
  {p q : formalRing (X.presheaf.stalk (i y))}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  (t : Completion.PairedAt y v w) (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  (h : IsPrimitiveRoot ξ m) (c : Fin (k+1) → ℤ)
open CategoryTheory.Limits Overlap
variable {M F} (a : IsoOn M (∏ᶜ F) U) {l : ∀ j, Chart s h (F j) (c j)}

open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
variable {i t s h a} {B : ∀ j, OnFibre i (F j) D.O} {d e z : ℤ × ℤ}
    (R : OrderedColumns i t s h a B d e z)
    {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {j₀ : Fin 2} (r : Coordinate.ChartOverlap A
      (R.record.node.coarse (N:=i ⁻¹ᵁ U) R.record.point j₀) φ)

theorem OrderedColumns.on_side (u : IsAffineOpen U) (j : Fin (k+1)) :
    (on_axis s R.record.axes u r).Order (B j) (R.charts j)
      (columnWeight (sideOrder d j₀) (sideOrder e j₀) (sideOrder z j₀) k j) := by
  rw [← side_column]
  exact (R.orders j).at_overlap R.record.axes u r
end

end
end EPI.FastChain.Coarse
