import EPIPaperICommonSymbolsThickening093
import EPIPaperICommonFiniteStatement

/-! Paper I, Lemma 3.1. First common order for arbitrary prescribed normal classes and both preceding spaces. -/

namespace EPI.Incidence.Coble.TwoWeights.Disk
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open AlgebraicGeometry.Scheme.Modules
open ProjectiveMarks BlowCenter BlowBase Hartogs
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix
open BiranII Module IntegralSpecialization
open Bridge Seam Smoothing MarkedSlice PowerSeries
open scoped AlgebraicGeometry
noncomputable section
set_option autoImplicit false
universe u
attribute [local instance] Hartogs.over
variable {K : Type u} [Field K] {b : Ten → PowerSeries K × PowerSeries K}
variable (e : Function.Injective (centres b)) {D T A B : Div} {x y : coeffRing K} {q p a c w : ℕ}

open CentralJets Cusp Germ MarkedCharts

attribute [local instance 2100] Field.toCommRing
variable {v : Ten → K × K} {W : Variables → PowerSeries K} {f s : Bin K}
  {r : TestRow fast → K} {l : TestRow slow → K}

open EPI.Incidence.Coble.SmoothingWithArcs
open EPI.Incidence.Coble.Transverse EPI.Incidence.Coble.Normal
variable {H : Germ.Chart} {k : Ten × Fin 2} {J : Columns K}
variable {U : Coker v fast} {V : Coker v slow}

open EPI.ActualNormalConnecting
open BinaryFrame (OnDivisor Wspace LineFrame target obey along)
attribute [local instance] overClosed

section
/-! The two inequalities, the exact increment, division and stabilization. -/
variable {i : Function.Injective v} {P : Submodule K Γ(strict v T,⊤)}
    {d₁ d₂ : ℕ} {e : Function.Injective (centres b)}
variable {L : Type*} [Field L] {u₀ : Ten → L × L}

/-- Lemma 3.1 on a fixed arc. Here P is the common residual space,
d₁ and d₂ are the actual preceding dimensions and w is the order reached.
The lift in the last field is for the central section. -/
structure TwoSymbols (e : Function.Injective (centres b)) (i : Function.Injective v)
    (D T : Div) (f s : Bin K) (a c w : ℕ) (P : Submodule K Γ(strict v T,⊤))
    (d₁ d₂ : ℕ) (u₀ : Ten → L × L) : Prop where
  image : (restored e i D T f s a c P).map (plane e D) = P.map (restore i T f s a c)
  codim : finrank K (↥(imageAt e D w) ⧸
      (restored e i D T f s a c P).submoduleOf (imageAt e D w)) ≤ d₁ + d₂
  lower : finrank L Γ(strict u₀ D,⊤) ≤ finrank K (imageAt e D w)
  difference : finrank K (imageAt e D w) = thickDim D b (w+1) - thickDim D b w
  upper : finrank K (imageAt e D w) ≤ finrank K P + (d₁ + d₂)
  divide : d₁ = 0 → d₂ = 0 → ∃! J : imageAt e D w →ₗ[K] P, Function.Injective J ∧
    ∀ x, plane e D x.val = f^a * s^c * (planeEquiv i T (J x).val).val
  stable : finrank K (imageAt e D w) ≤ finrank L Γ(strict u₀ D,⊤) → Whole e D w

theorem FiniteComparison.two_symbols
    (h : FiniteComparison e i D T f s a c w P d₁ d₂)
    (X : Actual v fast f) (Y : Actual v slow s) (z : centres b = v)
    (d : 0 ≤ D.1) (u : T = TwoWeights.remainder D a c)
    (hw : 0 < w) (g : EPI.Ten.VeryGeneral u₀) :
    TwoSymbols e i D T f s a c w (withDegree P) d₁ d₂ u₀ := by
  have eq := restore_withDegree e i X Y z d u P
  have m : FiniteComparison e i D T f s a c w (withDegree P) d₁ d₂ := by
    apply compare_from_codim e i X.nz Y.nz hw
    rw [eq]
    exact h.codim
  have cmp := comparison_on_X e g D w
  refine ⟨?_,m.quotient_loss,cmp.1,?_,m.estimate,m.divides,fun h => (cmp.2 h).1⟩
  · rw [eq]
    exact agrees_after_restoring e i X Y z d u P
  rw [← thick_increment e D w,Nat.add_sub_cancel]
end

section
/-! Paper I, Lemma 3.1 at N = max(qa,pb) for the two prescribed initial forms. -/
variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}

variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')
  (R : C.rows) (N : G.rows)

/-- The statement at the first simultaneous order. The same two classes,
arc and special fibre work for every choice of the powers. -/
def AtFirstOrder (W : Variables → PowerSeries K) (q p : ℕ) (L : Type*) [Field L] : Prop :=
  ∃ e : Function.Injective (centres (marksOf W)),
    ∀ (D : Div) (a c : ℕ), 0 ≤ D.1 → 0 < a → 0 < c →
    ∀ u₀ : Ten → L × L, EPI.Ten.VeryGeneral u₀ →
      let T := TwoWeights.remainder D a c
      TwoSymbols e i D T f s a c (max (q*a) (p*c))
        (withDegree (commonResidual F S R N D T q p a c))
        (profileSize i C G D R q p a c (a-1))
        (profileSize i G C D N p q c a (c-1)) u₀

theorem AllLevels.first_order (L : Type*) [Field L] (hq : 0 < q)
    (z : centres (marksOf W) = v) (m : AllLevels F S R N W q p) :
    AtFirstOrder F S R N W q p L := by
  obtain ⟨e,h⟩ := m
  refine ⟨e,fun D a c d ha hc u₀ gen => ?_⟩
  have b := h D a c _ d ha hc (le_max_left _ _) (le_max_right _ _)
  exact b.two_symbols X Y z d rfl (lt_of_lt_of_le (Nat.mul_pos hq ha) (le_max_left _ _)) gen

/-- The two initial forms, for any arc with the specified contacts. -/
theorem TestedArc.lemma_3_1 [Infinite K]
    [IsIntegral C.ideal.subscheme] [IsIntegral G.ideal.subscheme]
    (L : Type*) [Field L] (cop : IsRelPrime f s) {hq : 0 < q} {hp : 0 < p}
    (t : TestedArc i X Y H k J hq hp (g (C.cls R)) (l' (G.cls N)) W) :
    AtFirstOrder F S R N W q p L :=
  (t.all_levels F S R N cop).first_order F S R N L hq t.contacts.2.1.1
end

section
/-! All pairs of prescribed leading classes on the same marked model. -/
variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}

variable {g : C.group → Coker v fast} {l' : G.group → Coker v slow}
  (F : Readings i C G X s g) (S : Readings i G C Y f l')

def PrescribedSymbols (L : Type*) [Field L] : Prop :=
  ∀ τ : Fin 4 ↪ Ten, ∃ (H : Germ.Chart) (k : Ten × Fin 2) (J : Columns K),
    H.four = τ ∧ Adapted v f s H k J ∧
    ∀ (R : C.rows) (N : G.rows) (q p : ℕ) (hq : 0 < q) (hp : 0 < p),
      ∃ W, TestedArc i X Y H k J hq hp (g (C.cls R)) (l' (G.cls N)) W ∧
    AtFirstOrder F S R N W q p L

/-- For every pair of extension representatives and every two positive
contact orders, choose the same adapted chart and take the prescribed arc. -/
theorem prescribed_symbols (L : Type*) [Field L] (u : Lift.Prescribed F S) :
    PrescribedSymbols F S L := by
  intro τ
  obtain ⟨_,H,k,J,x,y,z⟩ := u τ
  refine ⟨H,k,J,x,y,fun R N q p hq hp => ?_⟩
  obtain ⟨W,w,_,bnd,_⟩ := z R N q p hq hp
  exact ⟨W,w,bnd.first_order F S R N L hq w.contacts.2.1.1⟩
end

section
/-! Fix the central model and both conormal identifications before making any tests. -/
variable {i : Function.Injective v} {C : Realized K (strict v fast)}
    {G : Realized K (strict v slow)} {X : Actual v fast f} {Y : Actual v slow s}

/-- Keep the surface and the two fixed divisors of the geometric model.
The isomorphisms on normal classes and both families of readings can be
chosen once, prior to specifying either class. -/
theorem symbols_on_pair (L : Type*) [Field L]
    (h : Lift.BothInitialForms C G (TangentBase.simultaneous i) i X Y) :
    ∃ (g : C.group ≃ₗ[K] Coker v fast) (l : G.group ≃ₗ[K] Coker v slow)
      (F : Readings i C G X s g) (S : Readings i G C Y f l),
      PrescribedSymbols F S L := by
  obtain ⟨_,_,_,_,_,g,l,_,_,_,F,S,u⟩ := h.data
  exact ⟨g,l,F,S,prescribed_symbols F S L u⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Disk
