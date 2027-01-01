import EPIPaperICommonApplicationOrderTwoPeriod
import EPIPaperICommonApplicationRealSpeedEllipticRank
import EPIPaperICommonFiniteMarkTwoMillion
import EPIPaperICommonApplicationTwoChecks

/-! Use the retained elliptic label for an arbitrary admissible speed or an actual contact. -/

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
variable (A : MarkedRows v f s)

open EPI.Elliptic.Binary EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar TopologicalSpace
variable {a : ℤ} {n : ℕ} {w : ℝ}



open scoped LaurentSeries PowerSeries.WithPiTopology Classical
variable {F : Type*} [Field F] [CharZero F] {S : Type*} [Field S] [Algebra (LaurentSeries F) S]
attribute [local instance] discreteK discreteK'
open EPI.Elliptic.FiniteMark FirstNormalNativeConductor
variable {σ : Fin 9 → Fin 9}

section
/-! A pair of finite period tests at the retained label suffices on the actual nonsplit elliptic row. -/
theorem MarkedRows.rank_by_label (q : Nonnegative D) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (d : A.ByLabel D σ) (N : A.G.rows) (r : A.G.cls N ≠ 0)
    {k : ℕ} (y : RangeData D m a k w) (j : Two D σ k) :
    EllipticConclusion A.i N D A.C a k w := by
  have x₀ : 0 ≤ (EPI.Mixed.numbers D).x := by omega
  have pos := (y.powers x₀).2
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  obtain ⟨c,b,F,f₀,f₁,S,s₀,s₁,s₂,s₃,u,l,e⟩ := d
  have p := y.profile.squares
  obtain ⟨u',a₀,h₀⟩ := A.with_label_step c e (step_pos p.small (by omega))
  obtain ⟨t',a₁,h₁⟩ := A.with_label_step c e (step_pos p.large (by omega))
  have t : A.CubicBridge c S t' (n+1) := by
    unfold CubicBridge CubicReads scalarPeriod
    simpa only [LineAtlas.Carries,Nat.cast_add_one] using h₁
  have y₀ := A.finite_from_cubic q x c b h₀ p.small
  have y₁ := A.finite_from_cubic q x c b t (by simpa only [Nat.cast_add_one] using p.large)
  rw [Nat.cast_add_one] at j
  obtain ⟨k₀,k₁⟩ := Two.vanish u' t' y.profile (by omega)
    (by rwa [a₀,l]) (by rwa [a₁,l])
  have lower := A.finite_test q x₀ c b y₀ k₀ p.small
  have upper := A.finite_test q x₀ c b y₁ k₁ (by simpa only [Nat.cast_add_one] using p.large)
  obtain ⟨Z,_,i⟩ := A.lift_lines (A.neq_of_test q x₀ c p.small lower) N r c
  exact Z.scalar_ranks q y (i _ _ lower) (i _ _ upper)
end

section
/-! Apply the retained label at the precise natural degree and rational speed of a slow contact. -/
theorem MarkedRows.finite_contact (q : Nonnegative D) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (d : A.ByLabel D σ) (N : A.G.rows) (r : A.G.cls N ≠ 0)
    (h : SlowData D P z) (j : Two D σ P.b) :
    EllipticConclusion A.i N D A.C P.a P.b.toNat z := by
  have c : (P.b:ℝ) ≤ 0.095*(20*P.b) := by
    have k : 2 ≤ (P.b:ℝ) := by exact_mod_cast h.contact.right
    linarith only [k]
  apply A.rank_by_label q x d N r (contact_interval h c).1
  rw [Int.toNat_of_nonneg (by have := h.contact.right; omega)]
  exact j

theorem MarkedRows.slow_at_label (q : Nonnegative D) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (d : A.ByLabel D σ) (N : A.G.rows) (r : A.G.cls N ≠ 0)
    (h : SlowData D P z) (j : Two D σ P.b) :
    Slow A.i A.C N D P z :=
  read_contact N h (A.finite_contact q x d N r h j)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
