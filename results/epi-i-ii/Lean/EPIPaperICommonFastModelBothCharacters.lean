import EPIPaperICommonFastModelAllCyclicCharts
import EPIPaperICommonDescentIndependentCharacters

/-! I, §7.5. The two horizontal ideals on the same actual ramified curve cancel any prescribed signed characters, leaving the whole marked trait untouched. -/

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
/-! I, §7.5. One horizontal factor supplies any two prescribed characters in the actual ramified family. -/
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
open EPI.FastChain.Plumbing (powerBase Uniformization specializeAt transport branch_over fourth_over)
variable {u : OriginalFrame x y ψ k b} {R : Scheme.{u}} {w : R ⟶ y.target}
    {π : R ⟶ SpecOf (PowerSeries K)} {j : Z ⟶ R} {n : ℕ} {hn : n ≠ 0}
open EPI.FastChain.Plumbing (finite_change marked_generic fixed_fibre fixed_mark)
variable {Y : Scheme.{u}} {γ : Y ⟶ R} {α : Y ⟶ SpecOf (Laurent K)}
open EPI.FastChain.Descent
variable {s₀ : OriginalNodes x y u} {D : IsPullback w π y.base (powerBase K hn)}
    {q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))}
    (B : Ramified s₀ D q)
    {ξ η : K} {j₀ j₁ : ℕ}
attribute [local instance] Ramified.closed

/-- Prescribe both characters independently on this actual family. Away from
the two nodes the horizontal factor on the special fibre is trivial. -/
theorem Ramified.prescribe (h₀ : IsPrimitiveRoot ξ (16*n)) (h₁ : IsPrimitiveRoot η (6*n))
    (v : j₀ < 16*n) (z : j₁ < 6*n) :
    ∃ I J : R.IdealSheafData, SectionOrUnit π I ∧ SectionOrUnit π J ∧
      Nonempty (AtNode B.charts.long h₀ j₀ (I*J)) ∧
      Nonempty (AtNode B.charts.short h₁ j₁ (I*J)) ∧
      u.D.O ≤ B.i ⁻¹ᵁ (I*J).support.compl := by
  have := B.flat
  have := B.proper
  have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsProper (ground K 1) := ProjCoordinates.proper K 1
  let a := s₀.first.change B.square hn D.w
  let b := s₀.second.change B.square hn D.w
  obtain ⟨I,J,A,C,H,E,t⟩ := independent (l:=a) (l':=b) B.charts.long h₀ B.charts.short h₁
    B.charts.fibre u.D.distinct (branch_over u.coord 0) (branch_over u.coord 1)
    (branch_over u.coord 2) (fourth_over u.coord) v z
  refine ⟨I,J,A,C,H,E,?_⟩
  intro x h
  obtain ⟨r,t'⟩ := (u.D.mem x).mp h
  exact t x r t'
end

section
/-! I, §7.5. The ideal frame can be made opposite to a chosen generator of any signed integer weight. -/
open EPI.FastChain.Descent TwistedNode

omit [CharZero K] [IsAlgClosed K] in
theorem opposite_character {m : ℕ} (hm : m ≠ 0) {ξ : K} (h : IsPrimitiveRoot ξ m)
    (N : ℤ) :
    ∃ j : ℕ, j < m ∧ (m:ℤ) ∣ j+N ∧
      cyclicAction ξ (equationAt K m j) = ξ^N • equationAt K m j := by
  let j := (-N % (m:ℤ)).toNat
  have p : (0:ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hj : (j:ℤ) = -N % (m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne')
  have v : j < m := by have := Int.emod_lt_of_pos (-N) p;omega
  have d : (m:ℤ) ∣ j+N := by
    refine ⟨-(-N/(m:ℤ)),?_⟩
    rw [hj,mul_neg]
    linarith only [Int.emod_add_mul_ediv (-N) (m:ℤ)]
  have u : ξ ^ ((j:ℤ)+N) = 1 := by
    obtain ⟨w,e⟩ := d
    rw [e,zpow_mul,zpow_natCast,h.pow_eq_one,one_zpow]
  have e : (ξ⁻¹)^j = ξ^N := by
    apply mul_left_cancel₀ (pow_ne_zero j (h.ne_zero hm))
    rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (h.ne_zero hm))]
    rw [zpow_add₀ (h.ne_zero hm),zpow_natCast] at u
    exact u.symm
  refine ⟨j,v,d,?_⟩
  by_cases z : j = 0
  · rw [equationAt,ite_eq_left z,map_one,← e,z,pow_zero,one_smul]
  rw [equationAt,ite_eq_right z,graphEquation_character m j v.le h hm,e]
end

section
/-! I, §7.5. The prescribed horizontal factor is trivial on the whole marked trait and carries the required characters on both cyclic charts. -/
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
open EPI.FastChain.Plumbing (powerBase Uniformization specializeAt transport branch_over fourth_over)
variable {u : OriginalFrame x y ψ k b} {R : Scheme.{u}} {w : R ⟶ y.target}
    {π : R ⟶ SpecOf (PowerSeries K)} {j : Z ⟶ R} {n : ℕ} {hn : n ≠ 0}
open EPI.FastChain.Plumbing (finite_change marked_generic fixed_fibre fixed_mark)
variable {Y : Scheme.{u}} {γ : Y ⟶ R} {α : Y ⟶ SpecOf (Laurent K)}
open EPI.FastChain.Descent
variable {s₀ : OriginalNodes x y u} {D : IsPullback w π y.base (powerBase K hn)}
    {q : IsPullback γ α π (PlaneBase.ofRing (algebraMap (PowerSeries K) (Laurent K)))}
    (B : Ramified s₀ D q)
    {ξ η : K} {j₀ j₁ : ℕ}
attribute [local instance] Ramified.closed
open TwistedNode

omit [IsLocallyNoetherian Z] in
theorem Ramified.along_mark {U : R.Opens} (e : u.D.O ≤ B.i ⁻¹ᵁ U) :
    ⊤ ≤ B.σ ⁻¹ᵁ U := by
  have t : (origin K ≫ B.σ) ≫ π = 𝟙 _ ≫ origin K := by
    rw [Category.assoc,B.base,Category.id_comp,Category.comp_id]
  let z := B.charts.fibre.lift _ _ t
  have d : z ≫ B.i = origin K ≫ B.σ := B.charts.fibre.lift_fst _ _ t
  have p : B.i (z (closedPoint K)) = B.σ (closedPoint (PowerSeries K)) :=
    (congrArg (fun k : SpecOf K ⟶ R => k (closedPoint K)) d).trans
      (congrArg B.σ (EPI.FastChain.LineCover.origin_closed K))
  have a : B.i (z (closedPoint K)) ∈ B.U := p.symm ▸
    (show B.σ (closedPoint (PowerSeries K)) ∈ B.U from B.marked trivial)
  exact (Scheme.preimage_eq_top_of_closedPoint_mem B.σ
    (show B.σ (closedPoint (PowerSeries K)) ∈ U from p ▸
      (show B.i (z (closedPoint K)) ∈ U from e (B.inside a)))).ge

/-- Cancel the characters of the two chosen lines in regular frames, with no
condition on the positions or periods of the marked family. -/
theorem Ramified.auxiliary (h₀ : IsPrimitiveRoot ξ (16*n)) (h₁ : IsPrimitiveRoot η (6*n))
    (L M : ℤ) :
    ∃ (I J : R.IdealSheafData) (j₀ j₁ : ℕ), SectionOrUnit π I ∧ SectionOrUnit π J ∧
      j₀ < 16*n ∧ j₁ < 6*n ∧
      Nonempty (AtNode B.charts.long h₀ j₀ (I*J)) ∧
      Nonempty (AtNode B.charts.short h₁ j₁ (I*J)) ∧
      cyclicAction ξ (equationAt K (16*n) j₀) = ξ^L • equationAt K (16*n) j₀ ∧
      cyclicAction η (equationAt K (6*n) j₁) = η^M • equationAt K (6*n) j₁ ∧
      u.D.O ≤ B.i ⁻¹ᵁ (I*J).support.compl ∧ ⊤ ≤ B.σ ⁻¹ᵁ (I*J).support.compl := by
  obtain ⟨a,v,_,w⟩ := opposite_character B.charts.long.nz h₀ L
  obtain ⟨b,z,_,t⟩ := opposite_character B.charts.short.nz h₁ M
  obtain ⟨I,J,p,q,r,d,e⟩ := B.prescribe h₀ h₁ v z
  exact ⟨I,J,a,b,p,q,v,z,r,d,w,t,e,B.along_mark e⟩
end

end
end EPI.Incidence.Coble.AlgebraicGerm.FastModel
