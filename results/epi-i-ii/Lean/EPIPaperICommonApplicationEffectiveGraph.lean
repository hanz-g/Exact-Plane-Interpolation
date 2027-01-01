import EPIPaperICommonApplicationGraphTransfer
import EPIPaperICommonApplicationSaturationOnFast
import EPIPaperICommonCapAllDegrees

/-! At finite thresholds the graph for the long-loop condition suffices on all surviving spaces. -/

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
/-! Only the long-loop congruence is used for the two tests at the effective thresholds. -/
open EPI.Mixed.Effective
variable {j : Row} {x : Site} {r : ℝ}
open EPI.Incidence.Coble.SectionCurve BinaryFrame.Presented

theorem Joint.shear (q : Joint.{u} D P z) : FastChain.ShearTest.{u} D P z Slots.positions :=
  FastChain.tested_shear q.2.2.2.2 q.2.2.2.1

theorem MarkedRows.from_trial (t : Trial j D P z x r) (v : CapOrder D.2)
    (g : A.graphRestriction D P z Slots.positions) :
    A.firstAux D P z ∧ ∀ d ≤ (fastNeed D P z).toNat, A.onePole D P z d :=
  A.from_graph t.fneed.1.le (t.joint v).shear g

variable [IsAlgClosed K] [CharZero K]

theorem MarkedRows.independent_at_contact
    (c : Crossing.One v 67 f 6 s O) (l : SamePair v f s) (t : Contact P z)
    (h : A.firstAux D P z) (d : ℕ) (e : A.onePole D P z d) :
    A.atGeneralPole O D P z d := by
  let _ := Disk.curve_proper A.C
  let _ := A.integralF
  let _ := A.smoothF
  obtain ⟨⟨a⟩,b⟩ := A.fast_line_data c l
  refine A.from_independent c l A.saturated_fast d ?_ ?_
  · unfold MarkedRows.firstAux at h
    unfold MarkedRows.firstPure
    rw [a.cut] at h ⊢
    exact (anyBound.zero K a.x a.base A.genusF b (mono_order _ _ _ _)
      (order_step (contact_three t).le _ _) (A.fastOn D) _).mp h
  obtain ⟨g,T₀,n,y⟩ := A.auxPoles_of_one (O:=O) d e
  refine ⟨g,T₀,n,?_⟩
  intro Q u w hf s' g' k p
  have f₀ := y Q u w hf s' g' k p
  unfold MarkedRows.PointedFast.secondAux at f₀
  unfold MarkedRows.PointedFast.secondPure
  rw [a.cut] at f₀ ⊢
  exact (poleBound.iff K a.x a.base A.genusF b (mono_order _ _ _ _)
    (order_step (contact_three t).le _ _) (withPole p.cartier ⊗ A.fastOn D) _ _).mp f₀
end

section
/-! Construct a test on exactly the needed subspace without an asymptotic preparation. -/
open EPI.Incidence.Coble.SectionCurve


theorem MarkedRows.pencils_at_contact [Infinite K]
    (l : A.fixedFast) (t : Contact P z) (d : ℕ) (h : A.atGeneralPole O D P z d) :
    A.pencilsOnOpen O D P z d := by
  obtain ⟨g,T,n,y⟩ := h
  refine ⟨g,T,n,?_⟩
  intro Q away o f₀ s₀ g₀ t₀ b _
  obtain ⟨R,p,d⟩ := y Q away o f₀ s₀ g₀ t₀ b
  exact b.pencil_by_directions R l away t _ p d

variable [IsAlgClosed K] [CharZero K]
theorem MarkedRows.small_at_contact [Infinite K]
    (n : ¬ f ∣ s) (pr : Prime f) (p₀ : MarkedMeet.Crossing v f s O)
    (t : Contact P z) (a₀ : 0 ≤ fastNeed D P z)
    (h : A.pencilsOnOpen O D P z
      (min (finrank K (A.survivingOnFast N D P z)) (fastNeed D P z).toNat)) :
    A.smallFastTest N D P z := by
  have := A.surviving_on_fast_finite (D:=D) (P:=P) (z:=z) N
  obtain ⟨U,k,w,_⟩ := small_subspace (A.survivingOnFast N D P z) _ a₀
  obtain ⟨g,T,y,r⟩ := h
  obtain ⟨j,_,u,Q,c,b,a,e,v,l,q,f₀,i⟩ := A.select_ordinary U N k n pr p₀ g y T
  have z₀ := r Q c b a e v l q f₀
  have dim : min (finrank K (A.survivingOnFast N D P z)) (fastNeed D P z).toNat =
      finrank K U := by omega
  rw [dim] at z₀
  have ha : 0 < P.a.toNat := by have := t.left; omega
  exact (A.small_fast_iff N n ha).mpr
    ⟨U,k,w,q.choose_class U N k e u i (q.pencil_fibre e ha z₀)⟩
end

section
/-! The graph comparison tests every slow row, including the nonzero row selected on the elliptic component. -/
open EPI.Incidence.Coble.SectionCurve
variable [IsAlgClosed K] [CharZero K]

theorem MarkedRows.survivors_of_graph [Infinite K]
    (n : ¬ f ∣ s) (pr : Prime f) (p₀ : MarkedMeet.Crossing v f s O)
    (c : Crossing.One v 67 f 6 s O) (l : SamePair v f s) (k : A.fixedFast)
    (t : Contact P z) (a₀ : 0 ≤ fastNeed D P z) (j : Joint.{u} D P z)
    (g : A.graphRestriction D P z Slots.positions) :
    A.smallFastTest N D P z := by
  obtain ⟨h,e⟩ := A.from_graph a₀ j.shear g
  apply A.small_at_contact N n pr p₀ t a₀
  exact A.pencils_at_contact k t _ (A.independent_at_contact c l t h _ (e _ (min_le_right _ _)))
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
