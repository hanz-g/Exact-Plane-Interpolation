import EPIPaperICommonApplicationChainTests
import EPIPaperICommonGraphScalarEquation
import EPIPaperICommonChainFiniteTests
import EPIPaperICommonChainEndpointSharp
import EPIPaperICommonChainScaledFrame

/-! Both tests on one graph subline follow from specialization preserving nonvanishing support. -/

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
open EPI.Incidence.Image


attribute [local instance] openAlgebra
variable {T : Div} {q p a c : ℕ}

open scoped Polynomial
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_readout)
variable (U : Submodule K (OnFast A.C (EPI.Mixed.residual D P)))

open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble (restrictTo)
open MvPolynomial hiding X C constantCoeff
open EPI.Incidence.Coble.BlowBase (coordsOf)
open EPI.Incidence.Coble.ProjCoordinates
variable (N : A.G.rows)
variable {O : Fin 2 → K}

variable {Q : Fin 2 → K} (b : A.PointedFast Q)

open TauCeti.AlgebraicGeometry (InvertibleSheaf)

open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
variable {O₀ : A.C.ideal.subscheme.Opens}
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals
open EPI.NativeMatchedPoleFirstOrder
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.NativeProjectedClosedJet EPI.NativeClosedBundleSectionKernel
open EPI.FastChain (ChainTest Family)
variable {k R : Type u} [Field k] [CommRing R] [Algebra R K]
  {ρ : R →+* k} {π : R}
  {W Z : Type u} [AddCommGroup W] [Module k W] [AddCommGroup Z] [Module k Z]

section
/-! Actual saturated weighted sections of the prescribed graph row admit comparison by point values alone. -/
open BinaryFrame.Presented
open EPI.FastChain (Sampled posLine negLine onCut companion prescribedRow prescribed_det)
variable {Y₀ : Scheme.{u}} [Y₀.Over (Spec (.of K))]
  {M B L : InvertibleSheaf Y₀} {I J : Y₀.IdealSheafData}
  {w : ℕ → ℕ} {rr : Series} {x : Fin 3 → k} {E : ℤ}

def sampledRow (K : Type u) [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (M B : InvertibleSheaf Y) {I : Y.IdealSheafData} (c : I.IsEffectiveCartier)
    (f : onCut (I*I) (posLine c B) ⟶ onCut (I*I) (posLine c (companion M B)))
    (J : Y.IdealSheafData) (w : ℕ → ℕ) (a : ℕ) (L : InvertibleSheaf Y)
    (r : Series) (x : Fin 3 → k) (E : ℤ) :=
  let D := companion M B
  let U := prescribedRow c D B f
  let _ := line_row_qc (negLine c D) (posLine c B) U
  Sampled K (actualSaturatedWeightedSections (K:=K) U.i U.p J w a L.obj) r x E

theorem sampledRow.bound {c : I.IsEffectiveCartier}
    {g : onCut (I*I) (posLine c B) ⟶ onCut (I*I) (posLine c (companion M B))}
    (h : sampledRow K M B c g J w a L rr x E) (hx : ∀ i, x i ≠ 0)
    {m : ℕ} (hr : finrank k (FastChain.Kernel rr x E) ≤ m) :
    anyBound K M J w a L m := by
  let D := companion M B
  let U := prescribedRow c D B g
  let _ := line_row_qc (negLine c D) (posLine c B) U
  refine ⟨_,_,U,⟨prescribed_det c M B⟩,?_⟩
  exact (Sampled.bound h hx).2.trans hr
end

section
/-! Both pole tests can use the same doubled Cartier divisor, graph row and subline. -/
open BinaryFrame.Presented
open EPI.FastChain (Sampled posLine negLine onCut companion prescribedRow prescribed_det)

def MarkedRows.sameSubline (A : MarkedRows v f s) (D : Div) (P : Powers) (z : ℚ)
    (r : Series) (x : Fin 3 → k) : Prop :=
  let Y := A.C.ideal.subscheme
  let M := conormalBundle A.C.cartier
  let F := A.fastOn D
  let w := order z.den z.num.toNat P.a.toNat P.b.toNat
  ∃ (I : Y.IdealSheafData) (c : I.IsEffectiveCartier) (B : InvertibleSheaf Y)
    (g : onCut (I*I) (posLine c B) ⟶ onCut (I*I) (posLine c (companion M B))),
    sampledRow K M B c g A.markAtThree w (P.a.toNat-1) F r x (pair D fast) ∧
    ∃ (q : SpecOf K ⟶ Y) (p : q.ker.IsEffectiveCartier),
      q ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ ∧
      sampledRow K M B c g A.markAtThree w (P.a.toNat-1) (withPole p ⊗ F) r x (pair D fast+1)

theorem sampled_room {a d : ℤ} {r : ℕ} (ha : 0 ≤ d) (hr : (r:ℤ) = a-d) :
    r ≤ a.toNat-d.toNat ∧ d.toNat ≤ a.toNat := by omega

theorem MarkedRows.sameSubline.tests {r : Series} {x : Fin 3 → k}
    (h : A.sameSubline D P z r x) (a : 0 ≤ fastNeed D P z) (hx : ∀ i, x i ≠ 0)
    (hi : Function.Injective (r.jets x (pair D fast)))
    (hr : (finrank k (FastChain.Kernel r x (pair D fast+1)):ℤ) = P.a-fastNeed D P z) :
    A.firstAux D P z ∧ ∀ d ≤ (fastNeed D P z).toNat, A.onePole D P z d := by
  obtain ⟨I,c,B,g,e,q,u,v,l⟩ := h
  refine ⟨e.bound hx ?_,fun d hd => ?_⟩
  · rw [FastChain.Kernel,LinearMap.ker_eq_bot.mpr hi,finrank_bot]
  obtain ⟨hs,hp⟩ := sampled_room a hr
  exact ⟨q,u,v,P.a.toNat-(fastNeed D P z).toNat,
    (Nat.add_le_add_left hd _).trans (Nat.sub_add_cancel hp).le,l.bound hx hs⟩
end

section
/-! The single-section graph comparison suffices on the selected contact powers. -/
def MarkedRows.graphRestriction (A : MarkedRows v f s)
    (D : Div) (P : Powers) (z : ℚ) (σ : Equiv.Perm Ten) : Prop :=
  ∀ (w : Wide.Window (slotProblem D P z σ) 0.84) (c : Placement w (fourth D σ))
    (μ : ℤ), Wide.Lift μ → 0 < w.width (fourth D σ) →
    FastChain.AllSlopes.{u} w (fourth D σ) ((oldClass D).2 ∘ σ) μ (c.series μ) →
    (∀ i, i < P.a.toNat → (c.series μ).q i =
        order z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1-i)) →
    ∃ (k : Type u) (_ : Field k) (_ : CharZero k) (x : Fin 3 → k), (∀ i, x i ≠ 0) ∧
      A.sameSubline D P z (c.series μ) x

theorem MarkedRows.from_graph (h : 0 ≤ fastNeed D P z) {σ : Equiv.Perm Ten}
    (t : FastChain.ShearTest.{u} D P z σ) (g : A.graphRestriction D P z σ) :
    A.firstAux D P z ∧ ∀ d ≤ (fastNeed D P z).toNat, A.onePole D P z d := by
  obtain ⟨w,c,μ,hu,hw,hs,hq,hr⟩ := t
  obtain ⟨k,ik,ic,x,hx,hh⟩ := g w c μ hu hw hs hq
  obtain ⟨inj,_,room⟩ := hr k x hx
  exact hh.tests h hx inj room

def MarkedRows.graphTests (A : MarkedRows v f s) : Prop :=
  ConeEventually (fun D m => Critical D m →
    let B := EPI.Mixed.select D m
    let z := EPI.Mixed.speed D m
    Prepared v D m B z → FastData D B z →
    A.graphRestriction D B z Slots.positions)
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.single_of_graph (N : A.G.rows) (g : A.graphTests) : A.singleTests N := by
  obtain ⟨ε,t,M,n,l⟩ := g
  refine ⟨ε,t,M,n,?_⟩
  intro D m u w e _ _ b r
  obtain ⟨c,h⟩ := A.from_graph r.loss.1 (FastChain.one_shear r) (l D m u w e b r)
  exact ⟨c,h _ (min_le_right _ _)⟩

theorem MarkedRows.graph_of_all
    (h : ∀ D P z, FastData D P z → A.graphRestriction D P z Slots.positions) :
    A.graphTests := by
  refine ⟨1,by norm_num,1,by norm_num,?_⟩
  intro D m _ _ _ _ _ _ g
  exact h D _ _ g
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
