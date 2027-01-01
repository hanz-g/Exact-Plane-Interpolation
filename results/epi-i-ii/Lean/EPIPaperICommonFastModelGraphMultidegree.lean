import EPIPaperICommonFastModelTransverseDegree

/-! I, §7.2. Each original graph is a Cartier divisor. Its multidegree on the very same labels is the corresponding standard vector. -/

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
/-! I, §7.2. Compare the twenty positions with the actual ambient central component ideals. -/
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
open EPI.FastChain.LineCover (origin_closed)
variable {R : Route n} {η : IsPrimitiveRoot ξ (n+1)}
  {S : Uniformization (localBase y.base (k z)) (specializeAt k t₀) l₀.u l₀.v (n+1)}
  (G : PathGraph u R S η j)

include g in
theorem closed_components :
    (actualSwiftScalarCentralToTotal V t ≫ (swiftStrict V t).subschemeι).ker =
      ⨅ v, actualSwiftVertexIdeal a h ψ v := by
  rw [show actualSwiftScalarCentralToTotal V t ≫ (swiftStrict V t).subschemeι =
    (swiftStrict V t ⊔ SpecialUnion.special V t).subschemeι from inclusion_subschemeι _,
    ker_subschemeι,whole g]
  exact le_antisymm
    (le_iInf ((path_cover (actualSwiftVertexIdeal a h ψ) _).mp le_rfl))
    ((path_cover (actualSwiftVertexIdeal a h ψ) _).mpr fun _ => iInf_le _ _)

omit [IsSeparated b] [IsLocallyNoetherian Z] [IsLocallyNoetherian y.target] in
theorem PathGraph.support (v : Vertex) :
    (origin K ≫ G.σ ≫ (swiftStrict V t).subschemeι) (closedPoint K) ∈
      (actualSwiftVertexIdeal a h ψ v).support ↔ v = R.v j := by
  have := u.C.closed v
  rw [← u.images,← G.touches]
  let ι := (swiftStrict V t).subschemeι
  change ι (G.σ (origin K (closedPoint K))) ∈
    (((u.C.line v ≫ ι).ker).support : Set _) ↔ _
  rw [origin_closed,TwoBranches.support_range]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,ι.isClosedEmbedding.injective h⟩
  rintro ⟨a,h⟩
  exact ⟨a,congrArg ι h⟩
end

section
/-! I, §7.2. All original graph sections are Cartier on the upstream family. -/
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
open EPI.FastChain.LineCover (origin_closed)
variable {R : Route n} {η : IsPrimitiveRoot ξ (n+1)}
  {S : Uniformization (localBase y.base (k z)) (specializeAt k t₀) l₀.u l₀.v (n+1)}
  (G : PathGraph u R S η j)

include o l d r g in
omit [IsSeparated b] [IsLocallyNoetherian Z] [IsLocallyNoetherian y.target] in
theorem PathGraph.cartier (m : 0 < j) (n₀ : j ≤ n) :
    G.σ.ker.IsEffectiveCartier := by
  have := x.smoothing.family.proper
  have := x.smoothing.family.flat
  have := x.smoothing.regular
  let Y := swiftStrict V t ⊔ SpecialUnion.special V t
  let i := (swiftStrict V t).subschemeι
  let a₀ := actualSwiftScalarCentralToTotal V t
  have sq : IsPullback a₀ (Y.subscheme ↘ Spec (.of K))
      (baseMap (swiftStrict V t) (diskMap V t)) (origin K) :=
    CurveEuler.central_square (e:=rfl) x.smoothing.central _
  have l₀ := internal_line o l d r g _ (R.internal j m n₀)
  have t₀ : Y.subscheme ↘ Spec (.of K) =
      a₀ ≫ i ≫ diskMap V t ≫ CurveEuler.fieldMap K := by
    rw [← Category.assoc,show a₀ ≫ i = Y.subschemeι from inclusion_subschemeι _]
    rfl
  obtain ⟨J,eq,off⟩ := isolate (actualSwiftVertexIdeal a h ψ) (R.v j)
    ((closed_components g).trans (inf_top_eq _).symm)
    (fun w e => mt (G.support w).mp e) (by rw [support_top];exact fun v => v)
  exact transverse_cartier G.base sq (diskMap V t) rfl t₀ l₀ eq
    ((G.support _).mpr rfl) off
end

section
/-! I, §7.2. Read the Kronecker delta multidegree on the original component parametrizations. -/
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
open EPI.FastChain.LineCover (origin_closed)
variable {R : Route n} {η : IsPrimitiveRoot ξ (n+1)}
  {S : Uniformization (localBase y.base (k z)) (specializeAt k t₀) l₀.u l₀.v (n+1)}
  (G : PathGraph u R S η j)

include g in
omit [IsSeparated b] [IsLocallyNoetherian Z] [IsLocallyNoetherian y.target] in
theorem PathGraph.degree (D : G.σ.ker.IsEffectiveCartier) (v : Vertex)
    (L : RationalLine K (actualSwiftVertexIdeal a h ψ v)) :
    let J := actualSwiftVertexIdeal a h ψ v
    let _ : J.subscheme.Over (SpecOf K) := ⟨J.subschemeι ≫ diskMap V t ≫ CurveEuler.fieldMap K⟩
    ∀ i : J.subscheme ⟶ (swiftStrict V t).subscheme, IsClosedImmersion i →
      i ≫ (swiftStrict V t).subschemeι = J.subschemeι →
      (lineOn i (withPole D)).eulerDegree K = if v = R.v j then 1 else 0 := by
  intro J hJ i ci e
  have := x.smoothing.family.proper
  let Y := swiftStrict V t ⊔ SpecialUnion.special V t
  let a₀ := actualSwiftScalarCentralToTotal V t
  let l := (swiftStrict V t).subschemeι
  have sq : IsPullback a₀ (Y.subscheme ↘ Spec (.of K))
      (baseMap (swiftStrict V t) (diskMap V t)) (origin K) :=
    CurveEuler.central_square (e:=rfl) x.smoothing.central _
  have z : Y.subscheme ↘ Spec (.of K) = a₀ ≫ l ≫ (AlphaActualSecond V t) ↘ Spec (.of K) := by
    rw [← Category.assoc,show a₀ ≫ l = Y.subschemeι from inclusion_subschemeι _]
    rfl
  split
  · next eq =>
      exact degree_of_hit G.base sq z D L i e ((closed_components g).trans_le (iInf_le _ _))
        ((G.support v).mpr eq)
  next eq =>
    apply degree_of_miss (i:=l) G.base D i
    rw [show i ≫ l = _ from e,ker_subschemeι]
    exact mt (G.support v).mp eq
end

section
/-! I, §7.2. Every horizontal correction restricts trivially to the root and all unchosen components. -/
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
open EPI.FastChain.LineCover (origin_closed)
variable {R : Route n} {η : IsPrimitiveRoot ξ (n+1)}
  {S : Uniformization (localBase y.base (k z)) (specializeAt k t₀) l₀.u l₀.v (n+1)}
  (G : PathGraph u R S η j)

omit [IsSeparated b] [IsLocallyNoetherian Z] [IsLocallyNoetherian y.target] in
theorem PathGraph.misses (D : G.σ.ker.IsEffectiveCartier) {v : Vertex} (w : v ≠ R.v j)
    {C : Scheme.{u}} (i : C ⟶ (swiftStrict V t).subscheme) [IsClosedImmersion i]
    (e : (i ≫ (swiftStrict V t).subschemeι).ker = actualSwiftVertexIdeal a h ψ v) :
    G.σ.ker.comap i = ⊤ ∧ LineBundleClass.mk (lineOn i (withPole D)) = 1 := by
  have := x.smoothing.family.proper
  apply class_of_miss (i:=(swiftStrict V t).subschemeι) G.base D i
  rw [e]
  exact mt (G.support v).mp w

omit [IsSeparated b] [IsLocallyNoetherian Z] [IsLocallyNoetherian y.target] in
theorem PathGraph.root_trivial (D : G.σ.ker.IsEffectiveCartier) (m : 0 < j) (p : j ≤ n) :
    LineBundleClass.mk (lineOn (u.C.line lineV) (withPole D)) = 1 := by
  have := u.C.closed lineV
  exact (G.misses D (R.internal j m p).symm _ (u.images lineV)).2
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
