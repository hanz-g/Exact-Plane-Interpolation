import EPIPaperICommonApplicationFixedPoleTwoMotions
import EPIPaperICommonLiftPresentationOnOverlap
import EPIPaperICommonLiftCentralAtlas

/-! A single ordinary pole chart gives exact readings for all fast classes -/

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
open Lift EPIPaperI.CriticalProjectiveX0WeightFrame
open IsLocalRing
variable {O₀ : A.C.ideal.subscheme.Opens}

section
/-! Evaluation of a plane coordinate on any arc in the affine chart factors through the same curve ring -/
variable {Z : Scheme.{u}} [Z.Over (Spec (.of K))] {I : Z.IdealSheafData}
  (T₀ : AtTrace (K:=K) I K) {U₀ : Z.Opens} (u : T₀.g (closedPoint (PowerSeries K)) ∈ U₀)
  (d : Z ⟶ ProjectiveMarks.Plane K) (h : U₀ ≤ d ⁻¹ᵁ face K 0)
  (ρ : Coord f →ₐ[K] PowerSeries K) (e : T₀.g ≫ d = Branch.plane ρ)

include e in
theorem read_affine (w : Bin K) :
    T₀.read u (affineRing d h w) = ρ (res f w) := by
  let φ := ρ.toRingHom.comp (res f).toRingHom
  have m : ⊤ ≤ (T₀.g ≫ d) ⁻¹ᵁ face K 0 := (T₀.full u).trans (T₀.g.preimage_mono h)
  change T₀.g ≫ d = affineTest φ at e
  have n : ⊤ ≤ affineTest φ ⁻¹ᵁ face K 0 := e ▸ m
  have a := (at_comp T₀.g d (T₀.full u) h m (planeRing K w)).trans
    ((at_same e m n _).trans (Lift.test_value φ n w))
  exact (congrArg (fun r => (Scheme.ΓSpecIso (.of (PowerSeries K))).hom r) a).trans
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (PowerSeries K))).inv_hom_id _)

include e u in
theorem read_curve [QuasiSeparatedSpace Z] :
    ∃ ψ : Coord f →+* Γ(Z,U₀), (∀ w, T₀.read u (ψ w) = ρ w) ∧
      ∀ w, ψ (res f w) = affineRing d h w := by
  have a : affineRing d h f = 0 := by
    apply T₀.injective u
    have b : res f f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
    rw [read_affine T₀ u d h ρ e,b,map_zero,map_zero]
  refine ⟨quotient_read _ a,?_,quotient_read_res _ a⟩
  intro w
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective w
  exact read_affine T₀ u d h ρ e x
end

section
/-! An affine neighbourhood on the central curve at any unmarked pole, independent of all extension models -/
open TopologicalSpace


abbrev ordinaryChart (v : Ten → K × K) : (Surface (Hartogs.coordinates v)).Opens :=
  (down (Hartogs.coordinates v) ⁻¹ᵁ face K 0) ⊓
    (down (Hartogs.coordinates v) ⁻¹ᵁ outside (Hartogs.coordinates v))

theorem MarkedRows.PointedFast.ordinary_affine (avoids : ∀ i, Q ≠ markCoordinate (v i)) :
    ∃ O : A.C.ideal.subscheme.Opens, b.atPole O ∧ IsAffineOpen O ∧
      O ≤ A.C.ideal.subschemeι ⁻¹ᵁ ordinaryChart v := by
  have u : Set.range (Branch.plane b.ρ) ⊆ Set.range (outside (coordsOf v)).ι := by
    apply in_open
    rw [plane_special b.atQ]
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,Lift.away_at avoids A.i ((Spec.map (CommRingCat.ofHom (algebraMap K K))) x)⟩,rfl⟩
  let z : SpecOf (PowerSeries K) := closedPoint (PowerSeries K)
  have a : (b.arc.g ≫ centralProjection A.C) z ∈
      face K 0 ⊓ outside (Hartogs.coordinates v) := by
    have e : b.arc.g ≫ centralProjection A.C = Branch.plane b.ρ := b.plane
    rw [e]
    obtain ⟨x,hx⟩ := u (Set.mem_range_self z)
    refine ⟨?_,?_⟩
    · let y := Spec.map (CommRingCat.ofHom (b.ρ.toRingHom.comp (res f).toRingHom))
      exact top_le_xZeroParameterization_preimage K (show y z ∈ ⊤ from trivial)
    · rw [← hx]
      exact x.property
  obtain ⟨O,d,l,k⟩ := Opens.isBasis_iff_nbhd.mp A.C.ideal.subscheme.isBasis_affineOpens
    (show b.germ.g z ∈ A.C.ideal.subschemeι ⁻¹ᵁ ordinaryChart v from a)
  exact ⟨O,l,d,k⟩

theorem affine_intersection {Z : Scheme.{u}} [IsIntegral Z] {O W : Z.Opens}
    (n : Nonempty O) (m : Nonempty W) :
    ∃ D : Z.Opens, IsAffineOpen D ∧ Nonempty D ∧ Nonempty (D ⟶ O) ∧ Nonempty (D ⟶ W) := by
  obtain ⟨p⟩ := n
  obtain ⟨q⟩ := m
  obtain ⟨y,z⟩ := nonempty_preirreducible_inter O.isOpen W.isOpen
    ⟨p.val,p.property⟩ ⟨q.val,q.property⟩
  obtain ⟨D,d,yd,k⟩ := Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
    (show y ∈ O ⊓ W from z)
  exact ⟨D,d,⟨⟨y,yd⟩⟩,⟨homOfLE (k.trans inf_le_left)⟩,⟨homOfLE (k.trans inf_le_right)⟩⟩
end

section
/-! At the pole, the unmarked quotient and twist frames give equality of the top coefficients on each intersection -/
open TopologicalSpace
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals
open EPI.ActualNormalConnecting.Realized
variable (h : O₀ ≤ A.C.ideal.subschemeι ⁻¹ᵁ ordinaryChart v)

def MarkedRows.fixedFast (A : MarkedRows v f s) : Prop :=
  ∀ x D T, CentralAtlas (A.F.charts x D T)

theorem MarkedRows.exact_overlap (e : A.fixedFast) (n : Nonempty O₀)
    (ψ : Coord f →+* Γ(A.C.ideal.subscheme,O₀))
    (r : ∀ w, ψ (res f w) =
      affineRing (centralProjection A.C) (h.trans (A.C.ideal.subschemeι.preimage_mono inf_le_left)) w)
    (x : A.C.group) :
    let B := A.fastChart x D P
    let l := ordinaryOnCurve inf_le_left inf_le_right A.i A.C D h
    let d := conormalFrame A.C (ordinaryOnCurve inf_le_left inf_le_right A.i A.C fast h)
    ∃ (W : A.C.ideal.subscheme.Opens) (_ : IsAffineOpen W) (_ : Nonempty W)
        (i : W ⟶ O₀) (k : W ⟶ B.chart.ref.domain),
      (d.restrict i).section₀ = (B.chart.ref.good.projects.choose.restrict k).section₀ ∧
      (l.restrict i).section₀ = (B.chart.ref.twist.restrict k).section₀ ∧
      ∀ w, baseMap k (B.chart.φ w) = baseMap i (ψ w) := by
  let _ := A.integralF
  have a := e x D (EPI.Mixed.residual D P)
  obtain ⟨W,g,u,⟨i⟩,⟨k⟩⟩ := affine_intersection n a.1
  have y := a.2 inf_le_left inf_le_right h i k
  refine ⟨W,g,u,i,k,y.1,y.2.1,?_⟩
  intro w
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective w
  refine (y.2.2 p).trans ?_
  exact ((congrArg (baseMap i) (r p)).trans
    (cut_after (centralProjection A.C) _ i (planeRing K p))).symm
end

section
/-! Equality at the chosen pole holds with scalar one for all extension classes and all sections -/
open TopologicalSpace
open EPI.NativeSymmetricLineSheaf
open EPIPaperI.ActualInitialWeightIdeals
open EPI.ActualNormalConnecting.Realized
variable (h : O₀ ≤ A.C.ideal.subschemeι ⁻¹ᵁ ordinaryChart v)

theorem MarkedRows.PointedFast.read_exact [Infinite K] (e : A.fixedFast)
    (hQ : b.atPole O₀) (a : IsAffineOpen O₀) :
    b.agreesAtPole D P z hQ a
      (conormalFrame A.C (ordinaryOnCurve inf_le_left inf_le_right A.i A.C fast h))
      (ordinaryOnCurve inf_le_left inf_le_right A.i A.C D h) 1 := by
  let _ := A.integralF
  let _ := Disk.curve_proper A.C
  have : QuasiSeparatedSpace A.C.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.C.ideal.subscheme ↘ Spec (.of K))
  obtain ⟨ψ,k,t⟩ := read_curve b.germ hQ (centralProjection A.C)
    (h.trans (A.C.ideal.subschemeι.preimage_mono inf_le_left)) b.ρ b.plane
  let l := ordinaryOnCurve inf_le_left inf_le_right A.i A.C D h
  let d := conormalFrame A.C (ordinaryOnCurve inf_le_left inf_le_right A.i A.C fast h)
  intro x y u c
  obtain ⟨W,g,w,i,j,r,s₀,v₀⟩ := A.exact_overlap (P:=P) (D:=D) h e ⟨⟨_,hQ⟩⟩ ψ t x
  let B := A.fastChart x D P
  have a₀ := scalar_from_overlap (M:=conormalBundle A.C.cartier) (L:=A.fastOn D)
    B.model.short B.chart.ref a d l g w i j 1 1
    (r.trans (one_smul _ _).symm) (s₀.trans (one_smul _ _).symm) y.val (1 : K)
    (by rw [one_pow,one_mul,map_one]) (ψ u) ((congrArg (baseMap j) c).trans (v₀ u))
  rw [map_one,one_mul] at a₀
  rw [one_mul]
  exact (congrArg (b.germ.read hQ) a₀).trans (k u)

theorem MarkedRows.PointedFast.from_fixed [Infinite K] (e : A.fixedFast)
    (avoids : ∀ i, Q ≠ markCoordinate (v i)) (D : Div) (P : Powers) (z : ℚ) :
    b.normalized D P z := by
  obtain ⟨O,hQ,a,h⟩ := b.ordinary_affine avoids
  have eq := b.read_exact (D:=D) (P:=P) (z:=z) h e hQ a
  exact b.normalize hQ a _ _ isUnit_one (MarkedRows.PointedFast.agreesAtPole.projective b hQ a _ _ eq)
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
