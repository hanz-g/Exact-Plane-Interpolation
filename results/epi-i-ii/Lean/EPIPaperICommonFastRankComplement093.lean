import EPIPaperICommonFastRankTwoTests093
import EPIPaperICommonFastRankIntrinsic093

/-! I, §6. Openness of disjointness and the fixed complementary test. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Openness of disjointness by restriction of polynomial equations. -/
open Filter BinaryFrame AffineParameters
variable {k H : Type u} [Field k] [AddCommGroup H] [Module k H]
  [FiniteDimensional k H] {σ : Type}

/-- Restrict the separating equations to a prescribed subspace. This
also works if the ambient space of equations has no finite basis. -/
theorem open_disjoint (a : σ → k) (Y : (σ → k) → Submodule k H) (U : Submodule k H)
    (h : ∀ x : H, x ∉ Y a → ∃ l ∈ AffineParameters.tests a (fun t (x : H) => x ∈ Y t), l x ≠ 0)
    (i : Disjoint U (Y a)) : ∀ᶠ t in around a, Disjoint U (Y t) := by
  let Z := fun t (x : U) => x.val ∈ Y t
  have d (x : U) (n : x ≠ 0) : ∃ l ∈ AffineParameters.tests a Z, l x ≠ 0 := by
    have b : x.val ∉ Y a :=
      fun y => n (Subtype.ext (Submodule.disjoint_def.mp i x x.property y))
    obtain ⟨_,⟨L,rfl,p,r⟩,j⟩ := h x.val b
    exact ⟨(L a).comp U.subtype,
      ⟨fun t => (L t).comp U.subtype,rfl,fun v => p v.val,fun t v => r t v.val⟩,j⟩
  filter_upwards [AffineParameters.detect a Z d] with t k
  exact Submodule.disjoint_def.mpr fun x b y => congrArg Subtype.val (k ⟨x,b⟩ y)
end

section
/-! Discharge the dimension and codimension requirements of §6.1 at once. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open Copies (SpecOf)
open ProjectiveMarks BlowCenter IntegralFiber Scheme.IdealSheafData
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix Bridge Hartogs
open EPI.PolynomialJet EPI.Incidence.Coble.Normal Transverse
open EPI.ActualNormalConnecting
open Filter Topology BiranII BinaryFrame Disk Branch CentralJets
open EPI.MovingZero EPI.Incidence.Image
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
attribute [local instance] Hartogs.over overClosed BinaryFrame.row_coherent
attribute [local instance 2100] Field.toCommRing
variable {K : Type u} [Field K] {v : Ten → K × K} {f s : Bin K}
variable {A : MarkedRows v f s} {Q O : Fin 2 → K}
open LineExtension EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.SectionCurve
open EPI.NativeSymmetricLineGlobalFilteredDivision
variable (A) (R : A.C.rows)
variable (L U : Submodule K (A.fastH D P))

/-- The prescribed subspace in the full last quotient, as in §6.1. -/
def MarkedRows.transverse (z : ℚ) : Prop :=
  let F := A.finalProjection R D P z
  A.fastPrevious R D P z = 0 ∧ Function.Injective F ∧
    (finrank K ((A.fastH D P) ⧸ LinearMap.range F) : ℤ) = jetLoss D P z ∧
    (finrank K (L ⊓ LinearMap.range F : Submodule K _):ℤ) =
      max 0 ((finrank K L:ℤ)-jetLoss D P z)

theorem MarkedRows.from_joined (h : Nonnegative D) (a : 0≤P.a) (b : 0≤P.b) (t : 0<z)
    (s : 2<pair D fast+9*P.a-P.b)
    (d : (finrank K U:ℤ)=jetLoss D P z) (k : L≤U ∨ U≤L)
    (p : A.fastPrevious R D P z = 0) (x : Function.Injective (A.joined_sections R U z)) :
    A.transverse R L z := by
  have := A.finite_H D P
  obtain ⟨i,j⟩ := A.joined_exact R U x
  have y : (finrank K (A.fastH D P):ℤ)-jetLoss D P z ≤
      finrank K (LinearMap.range (A.finalProjection R D P z)) := by
    rw [A.dimension_H h a b s, LinearMap.finrank_range_of_inj i]
    exact A.top_lower R h a b t
  exact ⟨p,i,(adapted_intersection L U _ d k j y).2⟩

/-- Pick the auxiliary plane before choosing the extension class. -/
theorem MarkedRows.adapted (h : Nonnegative D) (a : 0≤P.a) (b : 0≤P.b) (t : 0<z)
    (s : P.a+3 ≤ pair D fast+9*P.a-P.b) (r : 0≤jetLoss D P z ∧ jetLoss D P z≤P.a) :
    ∃ U : Submodule K (A.fastH D P), (finrank K U:ℤ) = jetLoss D P z ∧
      ∀ R : A.C.rows, A.fastPrevious R D P z = 0 →
        Function.Injective (A.joined_sections R U z) → A.transverse R L z := by
  have := A.finite_H D P
  have c : 2 < pair D fast+9*P.a-P.b := by omega
  obtain ⟨U,d,k⟩ := adapted_plane L r.1 (by rw [A.dimension_H h a b c]; omega)
  exact ⟨U,d,fun R => A.from_joined R L U h a b t c d k⟩
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
