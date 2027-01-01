import EPIPaperICommonFastModelAuxiliarySlopes
import EPIPaperICommonDescentGraphComponent

/-! I, §7.2. Horizontal sections for all fifteen and all five positions on the very same marked regular surface and coarse curve. -/

namespace EPI.Incidence.Coble.AlgebraicGerm.FastModel
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open Scheme.IdealSheafData
open EPI.ActualNormalConnecting
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.LineBundleClass
open TwoWeights.BinaryFrame
universe u
variable {K : Type u} [Field K]
open EPI.Incidence.Marked hiding X
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open ModifiedCentre (gentleStrict swiftStrict actual_swift_strict_cartier actual_swift_model_conormal)
open Thickness (diskMap baseMap)
open ActualSecondGeometry TwoWeights TwoWeights.Applications
open EPIOneMarkedRees Hartogs
attribute [local instance] overClosed Hartogs.over
attribute [local instance 2100] Field.toCommRing
variable [CharZero K] [IsAlgClosed K]
    {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
    {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
    {μ : Geometric K} {V : Cover T (μ • s)}
    {W : Ten → Fin 2 → PowerSeries K} {t : BlowBase.central e ⟶ Surface W}
    {a : FiberEquation.Complete V W}
    {h : FiberEquation.Over W PowerSeries.constantCoeff (specialList e) t}
    {A : MarkedRows v f s}
open SpecialUnion (swiftPiece)
open ModifiedCentre (Old)
open CenterMeet
variable {P : Fin 2 → Geometric K} {y : Input → PowerSeries K}
open SpecialUnion (special swiftBridge)
open EPI.FastChain.LineCover (origin)
open IsLocalRing
variable {σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme}
open FastContacts RulingPoint TauCeti.AlgebraicGeometry.Chow
open EPI.Mixed EPI.Elliptic
open EPI.FastChain (bigLoop smallLoop stretch along across dot)
variable {ψ : Fin 11 → ((FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t)}
    {θ : (FiberEquation.center V).subscheme ⟶ AlphaActualSecond V t}
open SpecialUnion (parametrization)
variable (o : Old a h) (l : LabelFrame.Atlas V) (d : ModifiedFamily.Simultaneous a h)
  (r : CurveField.Rational V) (g : Diagram a h ψ θ)
attribute [local instance] CurveEuler.groundOver
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section
/-! I, §7.2. Lift every coarse section all the way to the original regular surface. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
open EPI.FastChain.Descent

theorem MarkedFamily.lift_section (x : MarkedFamily A a h)
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    (y : Contracted p (baseMap (swiftStrict V t) (diskMap V t)))
    {s : SpecOf (PowerSeries K) ⟶ y.target} (w : s ≫ y.base = 𝟙 _) :
    ∃ l : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme,
      l ≫ y.c = s ∧ l ≫ baseMap (swiftStrict V t) (diskMap V t) = 𝟙 _ := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap (Laurent K) (Geometric K)))
  have : Flat f := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstance :
    Module.Flat (Laurent K) (Geometric K)))
  have : Surjective f := ⟨fun z => ⟨closedPoint (Geometric K),Subsingleton.elim _ _⟩⟩
  have a : f ≫ Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) (Laurent K))) =
      PlaneBase.ofRing (genericMap K) := by
    unfold f
    rw [← Spec.map_comp]
    rfl
  have := y.contraction
  have q := x.sq
  rw [← y.over] at q
  obtain ⟨l,h₀,t⟩ := EPI.FastChain.Descent.lift_section q (x.coarse y).2.2.2.2.1 f a w
  exact ⟨l,h₀,by rw [← y.over]; exact t⟩
end

section
/-! I, §7.2. A single horizontal divisor before and after contraction of a labelled loop. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target] [IsLocallyNoetherian Z]

open EPI.FastChain.Descent
open EPI.FastChain.Thickness (Route)
open EPI.FastChain.Plumbing (Uniformization specializeAt branch_over fourth_over)
variable {u : OriginalFrame x y ψ k b} {z : Z} {n j : ℕ} {ξ : K}
  {g₀ g₁ : SpecOf (PowerSeries K) ⟶ Z} {t₀ : EPI.FastChain.Completion.PairedAt z g₀ g₁}
  {l₀ : Lift k y.base t₀}

/-- A single horizontal divisor with both of its descriptions, before
contraction and in the completed local ring after contraction. -/
structure PathGraph (u : OriginalFrame x y ψ k b) (R : Route n)
    (S : Uniformization (localBase y.base (k z)) (specializeAt k t₀) l₀.u l₀.v (n+1))
    (η : IsPrimitiveRoot ξ (n+1)) (j : ℕ) where
  coarse : Located S η j
  σ : SpecOf (PowerSeries K) ⟶ (swiftStrict V t).subscheme
  image : σ ≫ y.c = coarse.σ
  base : σ ≫ baseMap (swiftStrict V t) (diskMap V t) = 𝟙 _
  touches : ∀ v : Vertex, σ (closedPoint (PowerSeries K)) ∈ Set.range (u.C.line v) ↔ v = R.v j

omit [IsSeparated b] in
theorem path_graph (q : IsPullback k b y.base (origin K))
    (e : g₀ ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    (e' : g₁ ≫ b = Spec.map (CommRingCat.ofHom PowerSeries.C))
    {R : Route n} (p : OverPath u.D z R)
    (S : Uniformization (localBase y.base (k z)) (specializeAt k t₀) l₀.u l₀.v (n+1))
    (η : IsPrimitiveRoot ξ (n+1)) (j₀ : 0 < j) (j₁ : j ≤ n)
    (d : let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
         ∃ _i : IsIntegral (space K 1), Measured u.C R y.c l₀) :
    Nonempty (PathGraph u R S η j) := by
  have := x.total
  have : Flat y.base := (x.coarse y).2.2.1
  let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
  obtain ⟨i,d⟩ := d
  obtain ⟨v⟩ := located S η q e e' j₀ (Nat.lt_succ_of_le j₁)
  obtain ⟨σ,w,b⟩ := x.lift_section y v.base
  exact ⟨⟨v,σ,w,b,v.component p u.model d y.over w j₁⟩⟩
end

section
/-! I, §7.2. All fifteen and all five internal positions on the same original smoothing. -/
open ProjCoordinates (space ground)
variable {x : MarkedFamily A a h}
    {p : Pencil (poleLine x.markedCartier 4) x.section₀.ker.support.compl}
    {y : Contracted p (baseMap (swiftStrict V t) (diskMap V t))}
variable {Z : Scheme.{u}} {k : Z ⟶ y.target} {b : Z ⟶ SpecOf K}
open EPI.FastChain.Coordinate
open EPI.FastChain.Thickness (Configuration)
open EPI.FastChain.Thickness (Identified Measured longRoute shortRoute)
open EPI.FastChain.Plumbing (Lift Presented localBase)
variable [IsSeparated b] [IsClosedImmersion k]
    [IsLocallyNoetherian y.target] [IsLocallyNoetherian Z]

open EPI.FastChain.Descent
open EPI.FastChain.Thickness (Route)
open EPI.FastChain.Plumbing (Uniformization specializeAt branch_over fourth_over)
variable {u : OriginalFrame x y ψ k b} {z : Z} {n j : ℕ} {ξ : K}
  {g₀ g₁ : SpecOf (PowerSeries K) ⟶ Z} {t₀ : EPI.FastChain.Completion.PairedAt z g₀ g₁}
  {l₀ : Lift k y.base t₀}

theorem OriginalNodes.all_graphs (s : OriginalNodes x y u)
    (q : IsPullback k b y.base (origin K))
    (L : Uniformization (localBase y.base (k _)) (specializeAt k u.coord.longPair)
      s.first.u s.first.v 16)
    (M : Uniformization (localBase y.base (k _)) (specializeAt k u.coord.shortPair)
      s.second.u s.second.v 6) {η : K}
    (e : IsPrimitiveRoot ξ 16) (f : IsPrimitiveRoot η 6) :
    (∀ i, 0 < i → i ≤ 15 → Nonempty (PathGraph u longRoute L e i)) ∧
    (∀ i, 0 < i → i ≤ 5 → Nonempty (PathGraph u shortRoute M f i)) := by
  have : IsProper (ground K 1) := ProjCoordinates.proper K 1
  let _ : (space K 1).Over (SpecOf K) := ⟨ground K 1⟩
  obtain ⟨I,a,b⟩ := s.profile
  exact ⟨fun _ j k => path_graph q (branch_over u.coord 0) (branch_over u.coord 1)
    .long L e j k ⟨I,a⟩,fun _ j k => path_graph q (branch_over u.coord 2)
    (fourth_over u.coord) .short M f j k ⟨I,b⟩⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
