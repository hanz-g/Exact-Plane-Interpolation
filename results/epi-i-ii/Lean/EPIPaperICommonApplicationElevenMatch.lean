import EPIPaperICommonApplicationElevenMarked

/-! The two periods may require different embeddings of the original coefficient field. Keep the same curve, mark and three line bundles. Choose the base change separately for each power. -/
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


def MarkedRows.ElevenBridge (c : A.ThreeLines D) (S : Type*) [Field S]
    [Algebra (LaurentSeries F) S] (u : Torus F D) (n : ℕ) : Prop :=
  ∃ _ : Algebra K S, A.ElevenReads c S u n

theorem MarkedRows.eleven_bridge (q : Nonnegative D) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (c : A.ThreeLines D) (p : c.Simple) {u : Torus F D} {l : ℕ → ℤ}
    (e : A.ElevenBridge c S u n) (w : Balanced n ((n:ℤ)-2*(EPI.Mixed.numbers D).x) l) :
    A.LowBridge c S u n := by
  obtain ⟨a,h⟩ := e
  exact ⟨a,A.eleven_marked q x c p h w⟩

def MarkedRows.ElevenMatch (D : Div) (b : ℕ) : Prop :=
  ∃ (c : A.ThreeLines D) (n : ℕ), b = n+1 ∧ c.Simple ∧
    ∃ (F : Type u) (_ : Field F) (_ : CharZero F) (S : Type u) (_ : Field S)
      (_ : Algebra (LaurentSeries F) S) (u t : Torus F D),
      A.ElevenBridge c S u n ∧ A.ElevenBridge c S t (n+1)

theorem MarkedRows.eleven_match (q : Prepared v D m P z) (x : 5 ≤ (EPI.Mixed.numbers D).x)
    (e : A.ElevenMatch D P.b.toNat) : A.LowMatch D P.b.toNat := by
  obtain ⟨c,n,k,b,F,f₀,f₁,S,s₀,s₁,u,t,g,h⟩ := e
  have y : RangeData D m P.a (n+1) z := by rw [← k];exact q.range
  have l := y.profile.squares
  exact ⟨c,n,k,b,F,f₀,f₁,S,s₀,s₁,u,t,A.eleven_bridge q.basic x c b g l.small,
    A.eleven_bridge q.basic x c b h (by simpa only [Nat.cast_add_one] using l.large)⟩

def MarkedRows.elevenMatches : Prop :=
  ConeEventually (fun D m => Critical D m →
    Prepared v D m (EPI.Mixed.select D m) (EPI.Mixed.speed D m) →
    A.ElevenMatch D (EPI.Mixed.select D m).b.toNat)
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.eleven_matches (e : A.elevenMatches) : A.lowMatches := by
  apply cone_of_sequences
  intro D m h
  have w := scale_grows h.data.x (by unfold EPI.Mixed.X₀; linarith [EPI.Tail.root_bounds.2]) h.grows
  filter_upwards [pull_cone e h,w.eventually (eventually_ge_atTop 5)] with i g p
  exact fun u v => A.eleven_match v (by exact_mod_cast p) (g u v)

end
end EPI.Incidence.Coble.TwoWeights.Applications
