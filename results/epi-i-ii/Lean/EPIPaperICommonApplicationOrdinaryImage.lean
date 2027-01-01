import EPIPaperICommonApplicationCentralSlow

/-! It suffices to exhibit one Taylor expansion ordinary on the particular surviving image, only up to the required length. -/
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
variable {g : C.group → Coker v fast} {l : G.group → Coker v slow}
    (F : Readings i C G X s g) (S : Readings i G C Y f l)
    (R : C.rows) (N : G.rows)
open EPI.MovingZero
open FastCurve Smoothing Seam MarkedSlice IntegralSpecialization
open EPI.Incidence.Image
variable {T : Div} {q p a c e : ℕ}

def AtImage (X : Actual v fast f) (D T : Div) (s : Bin K) (B : Submodule K (Coord s))
    (q p a c e : ℕ) : Prop :=
  let V := (surviving v T f B).map (MarkedCharts.multiplier f s c)
  ∃ ρ : Coord f →ₐ[K] PowerSeries K, Function.Injective ρ ∧
    min (finrank K V) e ≤ finrank K (V.map (sectionJets ρ e)) ∧
    BinaryAt X D s q p a c e ρ

theorem image_rank [CharZero K] {B : Submodule K (Coord s)}
    (d : IsRelPrime f s) (h : 0 < a) (x : AtImage X D T s B q p a c e) :
    ∃ u : TestRow fast → K, finrank K (space X D s u q p a c (a-1)) = 0 ∧
      FastRank v T f s (output X D s u q p a c) B (e:ℤ) := by
  obtain ⟨ρ,i,k,r⟩ := x
  have : FiniteDimensional K (surviving v T f B) := surviving_finite _
  obtain ⟨w,g,y⟩ := r.choose (U:=surviving v T f B) d h i k
  refine ⟨w,g,?_⟩
  rw [surviving,← LinearMap.range_comp] at y
  unfold FastRank
  dsimp only
  exact_mod_cast y

theorem image_of_dense [CharZero K] (r : Prime f)
    (B : Submodule K (Coord s)) (h : DenseBinary X D s q p a c e) :
    AtImage X D T s B q p a c e := by
  have := coord_domain r
  have : FiniteDimensional K (surviving v T f B) := surviving_finite _
  obtain ⟨b,t,z⟩ := ordinary_open (tangentMap f) ((surviving v T f B).map (MarkedCharts.multiplier f s c))
  obtain ⟨ρ,k,u,w⟩ := h b t
  exact ⟨ρ,k.faithful,(z ρ k u).all_lengths e |>.ge,w⟩


end
end EPI.Incidence.Coble.TwoWeights.Applications
