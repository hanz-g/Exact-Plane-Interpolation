import EPIPaperICommonCoarseNormalizationToAxis

/-! I, §7.5. Bind both branch readings to one chart. Paired powers, horizontal corrections and the auxiliary ideal. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Orders on the two punctured normalized branches read in one completed coordinate. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent Pole
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
  {m d : ℕ} {y : Y} {i : Y ⟶ X} [IsClosedImmersion i] {F : Y.Modules}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  {p q : formalRing (X.presheaf.stalk (i y))} {t : Completion.PairedAt y v w}
  (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  {c : CompletedNode K F y d} (e : c.e = t.equiv)
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
  {b : Y ⟶ Spec (.of K)} {D : FourPoint ρ o b}
  {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
open Overlap
variable {ξ : K} (h : IsPrimitiveRoot ξ m) {j : ℤ} {s}
    {g : OnFibre i M D.O} {l : Chart s h M j}
    {a : ℤ × ℤ}

def sideOrder (d : ℤ × ℤ) (r : Fin 2) : ℤ := if r = 0 then d.1 else d.2

/-- One fixed completed coordinate and one fixed ordinary frame,
tested on both branches and on any principal overlap of the rank test. -/
structure TwoOrders (g : OnFibre i M D.O) (l : Chart s h M j) (a : ℤ × ℤ) : Prop where
  at_overlap : ∀ {U : X.Opens} {d : ℕ} {F : Y.Modules} {c : CompletedNode K F y d}
    {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {k : Fin 2} {hy : i y ∈ U} (e : c.e = t.equiv) (u : IsAffineOpen U)
    (r : Coordinate.ChartOverlap A (c.coarse (N:=i ⁻¹ᵁ U) hy k) φ),
    (on_axis s e u r).Order g l (sideOrder a k)

variable {h}
theorem TwoOrders.reindex (v : TwoOrders h g l a) {z : ℤ} (e : j = z) :
    TwoOrders h g (Descent.reindex s h e l) a :=
  ⟨fun d u r => (v.at_overlap d u r).reindex e⟩

theorem line_orders (h : IsPrimitiveRoot ξ m)
    {τ σ : Spec (.of (PowerSeries K)) ⟶ S}
    {t' : Completion.PairedAt y (τ ≫ D.ν) (σ ≫ D.ν)}
    (s' : Uniformization (localBase π (i y)) (specializeAt i t') p q m)
    (L : InvertibleSheaf X) (g : OnFibre i L.obj D.O)
    (o : ArcOrder τ (g.gen₀.onPreimage D.ν) a.1)
    (r : ArcOrder σ (g.gen₀.onPreimage D.ν) a.2) :
    TwoOrders h g (lineChart s' h L) (m*a.1,m*a.2) := by
  constructor
  intro U d F c A φ k hy e u z
  have v := reads_pair t' e
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact order_on_axis s' e z h u L g o v.1
  exact order_on_axis s' e z h u L g r v.2
end

section
/-! I, §7.5. Transport the pair of branch orders through the columns of the power construction. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent Pole
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
  {m d : ℕ} {y : Y} {i : Y ⟶ X} [IsClosedImmersion i] {F : Y.Modules}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  {p q : formalRing (X.presheaf.stalk (i y))} {t : Completion.PairedAt y v w}
  (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  {c : CompletedNode K F y d} (e : c.e = t.equiv)
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
  {b : Y ⟶ Spec (.of K)} {D : FourPoint ρ o b}
  {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
open Overlap
variable {ξ : K} (h : IsPrimitiveRoot ξ m) {j : ℤ} {s}
    {g : OnFibre i M D.O} {l : Chart s h M j}
    {a : ℤ × ℤ}
variable {h} [IsLocallyNoetherian X] [M.IsFinitePresentation]
  {j' : ℤ} {g' : OnFibre i N D.O} {l' : Chart s h N j'} {a' : ℤ × ℤ}

theorem TwoOrders.dual (v : TwoOrders h g l a) :
    TwoOrders h g.dual (dualChart s h l) (-a) := by
  constructor
  intro U d F c A φ k hy e u r
  have w := (v.at_overlap e u r).dual
  have b : sideOrder (-a) k = -sideOrder a k := by
    unfold sideOrder; split <;> rfl
  rw [b]
  exact w

theorem TwoOrders.prod [N.IsFinitePresentation]
    (v : TwoOrders h g l a) (w : TwoOrders h g' l' a') :
    TwoOrders h (g.prod g') (productChart s h l l') (a+a') := by
  constructor
  intro U d F c A φ k hy e u r
  have b : sideOrder (a+a') k = sideOrder a k + sideOrder a' k := by
    unfold sideOrder; split <;> rfl
  rw [b]
  exact (v.at_overlap e u r).prod (w.at_overlap e u r)

theorem TwoOrders.col [N.IsFinitePresentation] [P.IsFinitePresentation]
    {j₀ : ℤ} {g₀ : OnFibre i P D.O} {l₀ : Chart s h P j₀} {a₀ : ℤ × ℤ}
    (v : TwoOrders h g l a) (w : TwoOrders h g' l' a') (z : TwoOrders h g₀ l₀ a₀)
    (n : ℕ) (b : Fin (n+1)) :
    TwoOrders h (g.col g' g₀ n b) (powerColumn s h l l' l₀ n b)
      (columnWeight a.1 a'.1 a₀.1 n b,columnWeight a.2 a'.2 a₀.2 n b) := by
  constructor
  intro U d F c A φ k hy e u r
  have q := (v.at_overlap e u r).col (w.at_overlap e u r) (z.at_overlap e u r) n b
  by_cases h₁ : k = 0
  · simpa only [sideOrder,ite_eq_left h₁] using q
  simpa only [sideOrder,ite_eq_right h₁] using q
end

section
/-! I, §7.5. Add a signed sum of graph orders in both branches before fixing the overlap. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent Pole
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
  {m d : ℕ} {y : Y} {i : Y ⟶ X} [IsClosedImmersion i] {F : Y.Modules}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  {p q : formalRing (X.presheaf.stalk (i y))} {t : Completion.PairedAt y v w}
  (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  {c : CompletedNode K F y d} (e : c.e = t.equiv)
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
  {b : Y ⟶ Spec (.of K)} {D : FourPoint ρ o b}
  {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
open Overlap
variable {ξ : K} (h : IsPrimitiveRoot ξ m) {j : ℤ} {s}
    {g : OnFibre i M D.O} {l : Chart s h M j}
    {a : ℤ × ℤ}
variable {h} {j' : ℤ} {g' : OnFibre i N D.O} {l' : Chart s h N j'} {a' : ℤ × ℤ}

/-- A signed horizontal correction is tested on the two sides of
the same completed chart. -/
theorem TwoOrders.shift (v : TwoOrders h g l a)
    (w : ∀ {U : X.Opens} (u : Branch i D.O U s) {z : ℤ},
      u.Order g l z → u.Order g' l' (z + sideOrder a' u.side)) :
    TwoOrders h g' l' (a+a') := by
  constructor
  intro U d F c A φ k hy e u r
  have b : sideOrder (a+a') k = sideOrder a k + sideOrder a' k := by
    unfold sideOrder;split <;> rfl
  rw [b]
  exact w _ (v.at_overlap e u r)

theorem TwoOrders.adjust (v : TwoOrders h g l a)
    {ι : Type} [Fintype ι] {D₀ : ι → ℤ} {k : ι → ℕ}
    (w : ∀ {U : X.Opens} (u : Branch i D.O U s) {z : ℤ},
      u.Order g l z → u.Order g' l' (z + amount m u.side k D₀)) :
    TwoOrders h g' l' (a + (amount m 0 k D₀,amount m 1 k D₀)) := by
  apply v.shift
  intro U u z p
  have e : sideOrder (amount m 0 k D₀,amount m 1 k D₀) u.side =
      amount m u.side k D₀ := by
    rcases (show u.side = 0 ∨ u.side = 1 by omega) with v | v <;> rw [v] <;> rfl
  rw [e]
  exact w u p
end

section
/-! I, §7.5. The chosen auxiliary ideal and the line at the marking in one ordinary frame. -/
open IsLocalRing EPI.Incidence.Coble.TwistedNode Specialization Plumbing Descent Pole
open FirstRank (CompletedNode)
variable {K : Type u} [Field K] {π : X ⟶ Spec (.of (PowerSeries K))}
  {m d : ℕ} {y : Y} {i : Y ⟶ X} [IsClosedImmersion i] {F : Y.Modules}
  {v w : Spec (.of (PowerSeries K)) ⟶ Y}
  {p q : formalRing (X.presheaf.stalk (i y))} {t : Completion.PairedAt y v w}
  (s : Uniformization (localBase π (i y)) (specializeAt i t) p q m)
  {c : CompletedNode K F y d} (e : c.e = t.equiv)
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
  {b : Y ⟶ Spec (.of K)} {D : FourPoint ρ o b}
  {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
open Overlap
variable {ξ : K} (h : IsPrimitiveRoot ξ m) {j : ℤ} {s}
    {g : OnFibre i M D.O} {l : Chart s h M j}
    {a : ℤ × ℤ}
variable {h}

theorem TwoOrders.ideal [IsLocallyNoetherian X] {I : X.IdealSheafData} {j : ℕ}
    (p₀ : D.O ≤ i ⁻¹ᵁ I.support.compl) (e : Descent.AtNode s h j I) (b : j < m) :
    TwoOrders h (fibreIdeal p₀) (idealChart s h e b)
      (-(graphOrder m 0 j : ℤ),-(j:ℤ)) := by
  constructor
  intro U d F c A φ k hy e' u r
  have z : sideOrder (-(graphOrder m 0 j : ℤ),-(j:ℤ)) k = -(graphOrder m k j : ℤ) := by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
  rw [z]
  exact (on_axis s e' u r).ideal p₀ e b

theorem TwoOrders.pole_ideal [IsLocallyNoetherian X] {I : X.IdealSheafData} {j : ℕ}
    (p₀ : D.O ≤ i ⁻¹ᵁ I.support.compl) (e : Descent.AtNode s h j I) (b : j < m)
    (L : InvertibleSheaf X) {n : OnFibre i L.obj D.O}
    (v : TwoOrders h n (lineChart s h L) a) :
    ∃ r : Chart s h (product L.obj I.sheaf) (j:ℤ),
      TwoOrders h (n.prod (fibreIdeal p₀)) r (a.1 - graphOrder m 0 j,a.2 - j) := by
  have := isFinitePresentation_of_isInvertible L.obj
  have := finite_ideal I
  have z := (v.prod (TwoOrders.ideal (D:=D) (s:=s) (h:=h) (I:=I) p₀ e b)).reindex (zero_add (j:ℤ))
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact ⟨_,z⟩
end

end
end EPI.FastChain.Coarse
