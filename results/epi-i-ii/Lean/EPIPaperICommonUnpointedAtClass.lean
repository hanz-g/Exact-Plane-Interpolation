import EPIPaperICommonAddPointOneDegeneration

/-! I, A and B. The precise unpointed geometric obligations for the two upper bounds, on the given fast curve. The choices of chains and both numerical tests are supplied. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber SmoothingWithArcs
open Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse Cusp
open EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
universe u
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
open EPI.Mixed EPI.Elliptic EPI.Directional ShortContact
open Filter Topology BiranII BinaryFrame Module
open Disk Branch CentralJets
attribute [local instance] BinaryFrame.row_coherent
variable {C : Realized K (strict v fast)} {G : Realized K (strict v slow)}
  {X : Actual v fast f} {Y : Actual v slow s}
  {i : Function.Injective v} {D : Div} {P : Powers} {z : ℚ} {m : ℝ}
variable {A : MarkedRows v f s}
open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image EPI.NativeSymmetricLineSheaf
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open BinaryFrame.Presented EPI.FastChain.EqualRay
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay
open EPI.Incidence.Coble.ActualTail

section
/-! I, A. One unpointed degeneration on the actual fast curve gives exactly the pair used by the residual argument. -/
open EPI.FastChain.AddPoint EPI.FastChain.Pole
variable {d n : ℕ} {t : EPI.Moment.Rotation.Model d n}

/-- The prescribed class on the fast component admits the ordinary open
chart and the two completed charts for the indicated degree arrays. -/
def MarkedRows.degenerates (A : MarkedRows v f s) (D : Div)
    (r : ℕ) (H : EPI.FastChain.Pole.Branches) : Prop :=
  ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (b : Fin 3 → k),
    Function.Injective b ∧ (∀ j, b j ≠ 0) ∧
      Degeneration K (conormalBundle A.C.cartier) A.markAtThree (A.fastOn D)
        b r H (pair D fast)

theorem MarkedRows.equal_bounds {S : Subdivision t}
    (h : A.degenerates (AlgebraicGerm.EqualRay.system d n) t.r.n (longShort S)) :
    A.firstAux (AlgebraicGerm.EqualRay.system d n) (AlgebraicGerm.EqualRay.powers t) t.z ∧
    A.onePole (AlgebraicGerm.EqualRay.system d n) (AlgebraicGerm.EqualRay.powers t) t.z
      (fastNeed (AlgebraicGerm.EqualRay.system d n) (AlgebraicGerm.EqualRay.powers t) t.z).toNat := by
  let _ := A.smoothF
  let _ := Disk.curve_proper A.C
  obtain ⟨k,hk,hch,b,hb,hn,g⟩ := h
  rw [actual_tail_equal_fast_pair] at g
  have y := g.equal hb hn
  unfold MarkedRows.firstAux MarkedRows.onePole
  rw [equal_deficit]
  simp only [Int.toNat_natCast]
  exact y
end

section
/-! I, B. The exact numerical chain choices, without any geometric comparison or strengthening. -/
open EPI.FastChain.AddPoint EPI.FastChain.Pole
open EPI.FastChain (Rounded inner LongModel ShortModel UnitTwist)
open EPI.Mixed.Effective

/-- A choice of actual refined chains for the given class and speed. -/
structure Chains (D : Div) (P : Powers) (z : ℚ) where
  w : Wide.Window (slotProblem D P z Slots.positions) 0.84
  c : Placement w (fourth D Slots.positions)
  μ : ℤ
  l : ℚ
  s : ℚ
  lift : Wide.Lift μ
  long : 0 < l ∧ l < 1
  short : 0 < s ∧ s < 1
  k : ℕ
  hk : 0 < k
  big : LongModel k ((oldClass D).2 ∘ Slots.positions) (firstPair D Slots.positions) l
  small : ShortModel k ((oldClass D).2 ∘ Slots.positions) μ s
  ends : ∀ i, i < P.a.toNat →
    UnitTwist (inner 15 k) (big.degree (P.a.toNat-1) i) ((c.series μ).P 0 i)
      ((c.series μ).P 1 (P.a.toNat-1-i)) ∧
    UnitTwist (inner 5 k) (small.degree (P.a.toNat-1) i) ((c.series μ).P 2 i)
      ((c.series μ).R (P.a.toNat-1-i))
  weights : ∀ i, i < P.a.toNat → (c.series μ).q i =
    order z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1-i)

namespace Chains
variable (u₀ : Chains D P z)

def branches : EPI.FastChain.Pole.Branches :=
  paired (P.a.toNat-1) (inner 15 u₀.k) (inner 5 u₀.k)
    (u₀.big.degree (P.a.toNat-1)) (u₀.small.degree (P.a.toNat-1))

def ranks : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (b : Fin 3 → k), (∀ j, b j ≠ 0) →
    Function.Injective ((u₀.c.series u₀.μ).jets b (pair D fast)) ∧
    (finrank k (LinearMap.ker ((u₀.c.series u₀.μ).jets b (pair D fast+1))):ℤ)
      = P.a-fastNeed D P z

theorem rounded (a : 0 < P.a.toNat) : Rounded (u₀.c.series u₀.μ)
    (inner 15 u₀.k) (inner 5 u₀.k)
    (u₀.big.degree (P.a.toNat-1)) (u₀.small.degree (P.a.toNat-1)) := by
  have h (i : ℕ) (hi : i ≤ P.a.toNat-1) := u₀.ends i (by omega)
  exact ⟨fun i v => (h i v).1.sharp,fun i v => (h i v).2.sharp⟩

end Chains
end

section
/-! I, B. For a prescribed contact use one ordinary degeneration for both upper estimates. -/
open EPI.FastChain.AddPoint EPI.FastChain.Pole
open EPI.FastChain (Rounded inner LongModel ShortModel UnitTwist)
open EPI.Mixed.Effective

theorem selected_chains (h : Joint.{u} D P z) :
    ∃ c : Chains D P z, c.ranks.{u} := by
  obtain ⟨w,c,μ,l,s,b,hl,hl',hs,hs',⟨k,hk,A,B,he⟩,hq,hr⟩ :=
    EPI.FastChain.tested_chains h.2.2.2.2 h.2.2.2.1
  refine ⟨⟨w,c,μ,l,s,b,⟨hl,hl'⟩,⟨hs,hs'⟩,k,hk,A,B,he,hq⟩,?_⟩
  intro k _ _ x hx
  exact ⟨(hr k x hx).1,(hr k x hx).2.2⟩

theorem loss_count {a n : ℤ} {d : ℕ} (p : 0 < n) (q : (d:ℤ) = a-n) :
    d + n.toNat ≤ a.toNat := by omega

theorem MarkedRows.varied_bounds (t : Contact P z)
    (loss : 0 < fastNeed D P z) (hP : fastNeed D P z < P.a) {c : Chains D P z}
    (ranks : c.ranks.{u}) (g : A.degenerates D (P.a.toNat-1) c.branches) :
    A.firstAux D P z ∧ A.onePole D P z (fastNeed D P z).toNat := by
  let _ := A.smoothF
  let _ := Disk.curve_proper A.C
  obtain ⟨k,hk,hch,b,hb,hn,h⟩ := g
  obtain ⟨x,y⟩ := ranks k b hn
  have a : 0 < P.a.toNat := by omega
  have g₀ := Degeneration.varied (r:=c.c.series c.μ)
    (w:=order z.den z.num.toNat P.a.toNat P.b.toNat) (k:=(fastNeed D P z).toNat)
    (l₁:=inner 15 c.k) (l₂:=inner 5 c.k)
    (J:=c.big.degree (P.a.toNat-1)) (B:=c.small.degree (P.a.toNat-1))
    h hb hn (c.rounded a) (mono_order z.num.toNat z.den P.a.toNat P.b.toNat)
    (order_step (contact_three t).le _ _) c.weights a x (loss_count loss y)
  exact g₀
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
