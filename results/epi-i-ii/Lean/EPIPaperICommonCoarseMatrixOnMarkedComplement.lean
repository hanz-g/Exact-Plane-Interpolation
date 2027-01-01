import EPIPaperICommonCoarseIntegralAtAllFourEnds

/-! I, §7.5. One matrix identity off the mark implies all ordinary tests, with no hypotheses on the completions. -/

namespace EPI.FastChain.Coarse
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite
open Scheme.Modules TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens} {x : X}

section
/-! I, §7.5. Evaluate in the prescribed coordinate on every ordinary subopen and on actual arcs. -/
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
open Pole
variable {i a} {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open FirstRank (coordinate toMark end_units)
variable {W : Y.Opens} {j : W ⟶ D.O} {β : Γ(Y,W) →+* PowerSeries K}

/-- The same polynomial coordinate on every ordinary subopen,
including those through the mark. -/
def ordinaryParameter (A : Coordinate.Chart D) (j : W ⟶ D.O) : Away A.z Γ(Y,W) :=
  ⟨coordinate (toMark j A.α),end_units _⟩

theorem ordinary_value (a : Polynomial K) :
    (ordinaryParameter A j).φ a = baseMap j (A.poly a) := rfl

theorem ordinary_unit (e : W ≤ Y.basicOpen (A.poly Polynomial.X)) :
    IsUnit ((ordinaryParameter A j).φ Polynomial.X) :=
  Coordinate.unit_res j _ e

theorem ordinary_map {L : Y.Opens} (k : L ⟶ W) :
    (ordinaryParameter A j).map (baseMap k) = ordinaryParameter A (k ≫ j) := by
  apply Away.ext
  intro a
  change baseMap k (baseMap j (A.poly a)) = baseMap (k ≫ j) (A.poly a)
  unfold baseMap
  rw [op_comp,Functor.map_comp]
  rfl

theorem ordinary_arc (r : Coordinate.ChartOverlap A β φ) :
    ((ordinaryParameter A r.j).map r.γ).φ = φ :=
  RingHom.ext r.ordinary
end

section
/-! I, §7.5. The ordinary expression implies the completed tests on the actual four ends. -/
open CategoryTheory.Limits Overlap
variable {K : Type u} [Field K] {k : ℕ} {i : Y ⟶ X} {b : Y ⟶ Spec (.of K)}
    {F : Fin (k+1) → X.Modules} {a : IsoOn M (∏ᶜ F) U}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open FirstRank (coordinate toMark end_units)
variable {W : Y.Opens} {j : W ⟶ D.O} {β : Γ(Y,W) →+* PowerSeries K}
open Coordinate (taylorMap)
variable {f : FourShifts} {r N : ℕ} {p₀ : PivotPolys A.z f.uFin f.vFin N (f.precision r)}
    {a₀ a₁ d e : ℤ}

/-- Expression in the ordinary line generators off the marked point.
This condition involves no completed nodes. -/
def WrittenFar {l : ℕ} {u v : Fin 3 → ℤ}
    (A : Coordinate.Chart D) (p₀ : PivotPolys A.z u v N l)
    (B : ∀ j, OnFibre i (F j) D.O) (a : IsoOn M (∏ᶜ F) U)
    (G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))) : Prop :=
  ∀ {W : Y.Opens} (j : W ⟶ D.O) (g : W ≤ i ⁻¹ᵁ U)
    (e : IsUnit ((ordinaryParameter A j).φ Polynomial.X)),
    OrdinaryChange B a j.le g G (p₀.matrix (ordinaryParameter A j) e)

theorem WrittenFar.finite_at (g : WrittenFar A p₀ B a G) (j₀ : Fin 3)
    (s₁ : (f.finite j₀).a = a₀-d) (s₂ : (f.finite j₀).b = a₁-d)
    (s₃ : e = a₀+a₁-d) :
    MatrixAt B a G A (taylorMap (A.z j₀)) (f.finite j₀).pos.ne' a₀ a₁ d e := by
  intro β q
  have h := ordinary_unit (j:=q.j) q.coord
  exact ⟨_,_,g q.j q.k.le h,pivot_left _ _ _,
    integral_finite p₀ _ h _ A.nonzero A.different j₀ (ordinary_arc q) s₁ s₂ s₃⟩

theorem WrittenFar.last_at (g : WrittenFar A p₀ B a G) (fit : f.Fits r N)
    (s₁ : (f.last.shift r).a = a₀-d) (s₂ : (f.last.shift r).b = a₁-d)
    (s₃ : e = a₀+a₁-d) :
    MatrixAt B a G A (reverseMap K one_ne_zero) f.last.pos.ne' a₀ a₁ d e := by
  intro β q
  have h := ordinary_unit (j:=q.j) q.coord
  exact ⟨_,_,g q.j q.k.le h,pivot_left _ _ _,
    integral_last p₀ _ h _ A.nonzero (ordinary_arc q) fit s₁ s₂ s₃⟩
end

section
/-! I, §7.5. The coordinates read from a split bundle on the special fibre restrict on every ordinary subopen. -/
open CategoryTheory.Limits Overlap
variable {K : Type u} [Field K] {k : ℕ} {i : Y ⟶ X} {b : Y ⟶ Spec (.of K)}
    {F : Fin (k+1) → X.Modules} {a : IsoOn M (∏ᶜ F) U}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open FirstRank (coordinate toMark end_units)
variable {W : Y.Opens} {j : W ⟶ D.O} {β : Γ(Y,W) →+* PowerSeries K}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink nested)
variable {L : Y.Opens}

theorem coord_below (m : OnFibre i M D.O) (w : W ≤ D.O) (g : L ⟶ W)
    (s : Γ((Scheme.Modules.pullback i).obj M,W)) :
    m.coord (g.le.trans w) (shrink _ g s) = baseMap g (m.coord w s) := by
  have e := gen_scale m.gen₀ w g (m.coord w s)
  rw [m.coord_apply] at e
  rw [e]
  exact m.coord_gen _ _

theorem far_below (B : ∀ j, OnFibre i (F j) D.O) (a : IsoOn M (∏ᶜ F) U)
    (w : W ≤ D.O) (t : W ≤ i ⁻¹ᵁ U) (g : L ⟶ W)
    (s : Γ((Scheme.Modules.pullback i).obj M,W)) :
    farRow B a (g.le.trans w) (g.le.trans t) (shrink _ g s) =
      baseMap g ∘ farRow B a w t s := by
  funext j
  simp only [farRow,Function.comp_apply]
  rw [(pullMany i a).natural t g]
  exact (congrArg ((B j).coord (g.le.trans w)) (component_shrink (pulled i F)
    ((pullMany i a).app t s) g j)).trans (coord_below (B j) w g _)
end

section
/-! I, §7.5. A single identity on the ordinary open minus the mark suffices for every test. -/
open CategoryTheory.Limits Overlap
variable {K : Type u} [Field K] {k : ℕ} {i : Y ⟶ X} {b : Y ⟶ Spec (.of K)}
    {F : Fin (k+1) → X.Modules} {a : IsoOn M (∏ᶜ F) U}
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {S : Scheme.{u}} {ρ : S ⟶ Spec (.of K)} {o : Spec (.of K) ⟶ S}
    {D : FourPoint ρ o b}
open Pole
variable {A : Coordinate.Chart D} {φ : Polynomial K →+* LaurentSeries K}
    {B : ∀ j, OnFibre i (F j) D.O}
    {G : LineCover.Frame ((Scheme.Modules.pullback i).obj M) D.O (Fin (k+1))}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open FirstRank (coordinate toMark end_units)
variable {W : Y.Opens} {j : W ⟶ D.O} {β : Γ(Y,W) →+* PowerSeries K}
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (shrink nested)
variable {L : Y.Opens}
variable {u v : Fin 3 → ℤ} {N l : ℕ} {p₀ : PivotPolys A.z u v N l}

theorem OrdinaryChange.below {w : W ≤ D.O} {t : W ≤ i ⁻¹ᵁ U} {p : Two Γ(Y,W)}
    (e : OrdinaryChange B a w t G p) (g : L ⟶ W) :
    OrdinaryChange B a (g.le.trans w) (g.le.trans t) G (extendPair (baseMap g) p) := by
  intro j
  let s := shrink ((Scheme.Modules.pullback i).obj M) (homOfLE w) (G j)
  have q : shrink _ (homOfLE (g.le.trans w)) (G j) =
      shrink ((Scheme.Modules.pullback i).obj M) g s :=
    (nested _ _ _ _ _).symm
  erw [q,far_below B a w t g s,act_over]
  dsimp [s]
  erw [e j]
  funext i
  simp [Pi.single_apply,apply_ite (baseMap g)]

theorem matrix_cast {c d : Away A.z Γ(Y,W)} (e : c = d)
    {h : IsUnit (c.φ Polynomial.X)} {t : IsUnit (d.φ Polynomial.X)} :
    p₀.matrix c h = p₀.matrix d t := by
  subst d
  rfl

theorem WrittenFar.of_meet
    (h : IsUnit ((ordinaryParameter A
      (homOfLE (inf_le_left (a:=D.O) (b:=i ⁻¹ᵁ U)))).φ Polynomial.X))
    (g : OrdinaryChange B a inf_le_left inf_le_right G
      (p₀.matrix (ordinaryParameter A (homOfLE inf_le_left)) h)) :
    WrittenFar A p₀ B a G := by
  intro L j v w
  let k := homOfLE (le_inf j.le v)
  have e := g.below k
  have t : (ordinaryParameter A (homOfLE (inf_le_left (b:=i ⁻¹ᵁ U)))).map (baseMap k) =
      ordinaryParameter A j := ordinary_map _
  rw [p₀.map_matrix] at e
  exact (matrix_cast (p₀:=p₀) t (h:=h.map (baseMap k)) (t:=w)) ▸ e
end

end
end EPI.FastChain.Coarse
