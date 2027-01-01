import EPIPaperICommonApplicationEffectiveGraph
import EPIPaperICommonAbsoluteCriterion

/-! Use one elliptic row with the graph and one linked estimate for both residuals. -/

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
/-! Obtain exactness from the linked upper bound alone, without requiring either residual to have expected dimension. -/
theorem MarkedRows.target_pair (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (r : Contact P z)
    (e : fast.1 ≤ (EPI.Mixed.residual D P).1 ∧ slow.1 ≤ (EPI.Mixed.residual D P).1)
    (t : Target v (EPI.Mixed.residual D P) (fastNeed D P z) (slowNeed D P z)
      (pair (EPI.Mixed.residual D P) slow) ≤ max 0 (euler D))
    (h : Slow A.i A.C N D P z) (q : A.smallFastTest N D P z) :
    ExactOnDisk v D (lengthAt P z) := by
  let _ := A.integralF
  let _ := A.integralS
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨R,h₃,h₄⟩ := A.small_fast_rank N q
  have a : 0 < P.a.toNat := by have := r.left; omega
  have b : 0 < P.b.toNat := by have := r.right; omega
  obtain ⟨W,o,l⟩ := arc_after A.F A.S R N A.prescribed z.den_pos r.numerator.1
  obtain ⟨i,g⟩ := l.sharp A.F A.S R N nf ns d a b h₄
  refine ThroughArc.optimal ?_ d t
  refine ⟨W,o,i,fun w hw => ?_⟩
  have k := g w hw
  change _ ≤ _ + max ((h0 v (EPI.Mixed.residual D P - fast):ℤ) + _)
    ((h0 v (EPI.Mixed.residual D P - slow):ℤ) + _ - _) at k
  unfold MarkedRows.fastPrevious at h₃
  rw [h₁,h₂,h₃,Int.natCast_zero,zero_add,add_zero,
    h0_eq (sub_nonneg.mpr e.1),h0_eq (sub_nonneg.mpr e.2)] at k
  unfold Target
  refine k.trans (max_le_max le_rfl ?_)
  omega

theorem exact_formula {q : TenOrders} {d r : ℕ} {σ : Equiv.Perm Ten}
    (h : ExactOnDisk v (planeData (q ∘ σ) d) r) : Formula q d := by
  have k := le_antisymm (upper_of_exact h) (expected_le _ _)
  exact ⟨k,(genericDim_eq_iff _ _).mp k⟩
end

section
/-! The single chosen elliptic pair needs only the contact and loss conditions. The interval parameter is immaterial. -/
theorem contact_interval (r : SlowData D P z) (c : (P.b : ℝ) ≤ 0.095*m) :
    RangeData D m P.a P.b.toNat z ∧
    (P.b.toNat : ℤ) - P.a - (EPI.Mixed.numbers D).x -
      EPI.Elliptic.loss P.a (EPI.Mixed.numbers D).x P.b.toNat z =
        pair (EPI.Mixed.residual D P) slow - slowNeed D P z := by
  obtain ⟨_,d,k⟩ := r.counts
  have b := r.contact.right
  rw [show P.b.toNat-1+1 = P.b.toNat by omega] at k
  have y : (P.b.toNat:ℤ) = P.b := by omega
  have e : (P.b.toNat:ℝ) = P.b := by exact_mod_cast y
  have f : (EPI.Mixed.numbers D).x = -pair D slow := rfl
  refine ⟨⟨e.trans_le c,by linarith [r.contact.lower],r.contact.upper.le,?_,?_,?_⟩,?_⟩
  · rw [e]
    linarith [r.contact.gap]
  · rw [f,k]
    exact r.loss.1
  · rw [f,k,y,← d]
    exact sub_nonneg.mp r.top.1
  rw [f,k,y,d]

theorem read_contact (r : SlowData D P z)
    (b : EllipticConclusion A.i N D A.C P.a P.b.toNat z) :
    Slow A.i A.C N D P z := by
  have e (n : ℕ) : profileSize A.i A.G A.C D N z.num.toNat z.den P.b.toNat P.a.toNat n =
      finrank K (slowSections A.i N D A.C P.a P.b.toNat z n) :=
    by rw [← same_weights (D:=D) (C:=A.C) A.i N (weights r.contact) n]
  have c : (P.b:ℝ) ≤ 0.095*(20*P.b) := by
    have k : 2 ≤ (P.b:ℝ) := by exact_mod_cast r.contact.right
    linarith
  rw [Slow,e,e,b.predecessor,b.dimension,(contact_interval r c).2]
  simp

theorem MarkedRows.target_contact (nf : ¬ f ∣ s) (ns : ¬ s ∣ f)
    (d : 0 ≤ D.1) (r : SlowData D P z)
    (e : fast.1 ≤ (EPI.Mixed.residual D P).1 ∧ slow.1 ≤ (EPI.Mixed.residual D P).1)
    (t : Target v (EPI.Mixed.residual D P) (fastNeed D P z) (slowNeed D P z)
      (pair (EPI.Mixed.residual D P) slow) ≤ max 0 (euler D))
    (h : EllipticConclusion A.i N D A.C P.a P.b.toNat z) (q : A.smallFastTest N D P z) :
    ExactOnDisk v D (lengthAt P z) :=
  A.target_pair N nf ns d r.contact e t (read_contact N r h) q
end

section
/-! Use just one elliptic row and a graph open for the two numerical strips. -/
open EPI.Mixed.Effective EPI.Quartet.Criteria
variable {j : Row} {x : Site} {r : ℝ} {m₀ : TenOrders} {d : ℕ}

def MarkedRows.ellipticRow (A : MarkedRows v f s) (D : Div) (P : Powers) (z : ℚ) :=
  ∃ N : A.G.rows, EllipticConclusion A.i N D A.C P.a P.b.toNat z

def MarkedRows.twoChecks (A : MarkedRows v f s) (D : Div) (P : Powers) (z : ℚ) :=
  A.ellipticRow D P z ∧ A.graphRestriction D P z Slots.positions

def MarkedRows.capChecks (A : MarkedRows v f s) (j : Row) :=
  ∀ D : Div, Nonnegative D → CapOrder D.2 → Band j (capStrip D) →
    Effective.Cone j (Effective.Ten.mean D.2) (Effective.Ten.norm D.2) →
    ∀ (P : Powers) (x : Site) (r : ℝ), ∃ N : ℕ, ∀ z : ℚ, N < z.den →
      Trial j D P z x r → Extra j x r → Joint.{u} D P z → A.twoChecks D P z

def MarkedRows.absoluteChecks (A : MarkedRows v f s) :=
  ∀ (D : Div), Nonnegative D → Effective.Ten.Fixed D.2 D.1 → Effective.Ten.Best D.2 0 →
    CapOrder D.2 → ∀ (a : Absolute.Zone) (P : Powers) (x : Site) (r : ℝ), ∃ N : ℕ,
      ∀ z : ℚ, N < z.den → FixedTrial a D P z x r → Joint.{u} D P z → A.twoChecks D P z

theorem nonnegative_plane (m : TenOrders) (d : ℕ) : Nonnegative (planeData m d) := by
  exact ⟨Int.natCast_nonneg _,fun i => Int.natCast_nonneg _⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
