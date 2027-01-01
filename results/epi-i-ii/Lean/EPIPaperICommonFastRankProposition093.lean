import EPIPaperICommonFastRankComplement093
import EPIPaperICommonFastRankMovingRow093
import EPIPaperICommonFastRankOneTest093

/-! I, §§6.1–6.3. For any fixed subspace, on a single original curve. -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open Finset Module
universe u
variable {D : Div} {P : Powers} {z : ℚ}

section
/-! Convert the open pair of ranks and moving-zero condition to pencil data. -/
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
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineGlobalFilteredDivision
open EPIPaperI.ActualInitialWeightIdeals
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_fixed_fibre unit_preserves_jets)
attribute [local instance] BinaryFrame.openAlgebra
variable {U : Submodule K (A.fastH D P)}
  (i : U →ₗ[K] PowerSeries K) (b : A.PointedFast Q)
variable (S : A.C.rows) {W : A.C.ideal.subscheme.Opens}
attribute [local instance] row_quasi

theorem MarkedRows.PointedFast.motions_of_moving [Infinite K] (D : Div)
    (w : MovingRow K (conormalBundle A.C.cartier) (A.markAtThree^3) b.pole.x S) :
    ∃ W : A.C.ideal.subscheme.Opens, b.atPole W ∧ IsAffineOpen W ∧
      ∃ (B : Pair S.E W) (p : LineFrame (withPole b.cartier).obj W),
        Nonempty (LineFrame (A.fastOn D).obj W) ∧ b.twoMotions (D₀:=unitBundle _) B p S.i := by
  let _ := Disk.curve_proper A.C
  have : QuasiSeparatedSpace A.C.ideal.subscheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.C.ideal.subscheme ↘ Spec (.of K))
  let o := b.germ.g (IsLocalRing.closedPoint (PowerSeries K))
  obtain ⟨U,h,⟨l⟩⟩ := line_around (A.fastOn D) o
  obtain ⟨V,g,⟨d⟩⟩ := line_around (conormalBundle A.C.cartier) o
  obtain ⟨W,a,hQ,j,p,u,v,k⟩ := canonical_pole_chart b.germ
    (show o ∈ U ⊓ V from ⟨h,g⟩) b.cartier b.pole b.uniform
  let e := d.restrict (homOfLE (j.trans inf_le_right))
  obtain ⟨B,t₁,t₂⟩ := signed_exists (M:=conormalBundle A.C.cartier) S.short a e
  refine ⟨W,hQ,a,B,p,⟨l.restrict (homOfLE (j.trans inf_le_left))⟩,?_⟩
  exact b.second_from_first S B p
    (b.first_at_frame S B p (b.moving_directions S w) hQ a e u v k t₁ t₂)

theorem MarkedRows.PointedFast.pure_of_exact {d : ℕ}
    (a : 0 ≤ P.a) (x : A.fastPrevious S D P z = 0)
    (y : (finrank K (A.withPoint S b.cartier D P z):ℤ) = P.a-d) :
    b.pureRanks S D P z d := by
  let _ := Disk.curve_proper A.C
  have t := (weighted_zero (M:=conormalBundle A.C.cartier) K A.markAtThree (A.fastOn D)
    (order z.den z.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1) S).mp x
  refine ⟨t,?_⟩
  change finrank K (A.withPoint S b.cartier D P z) + d ≤ P.a.toNat
  omega
end

section
/-! One ordinary pole suffices to exhibit a transverse row. -/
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
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineGlobalFilteredDivision
open EPIPaperI.ActualInitialWeightIdeals
open EPI.MovingZero.Binary (liftsKernel initialJets kernel_fixed_fibre unit_preserves_jets)
attribute [local instance] BinaryFrame.openAlgebra
variable {U : Submodule K (A.fastH D P)}
  (i : U →ₗ[K] PowerSeries K) (b : A.PointedFast Q)
variable (S : A.C.rows) {W : A.C.ideal.subscheme.Opens}
attribute [local instance] row_quasi

/-- A row with the two ranks and the moving-zero property gives an
extension for the prescribed test. Only the first row is fixed. -/
theorem MarkedRows.PointedFast.make_example [CharZero K]
    (v : z.den ≤ 3*z.num.toNat) (a : 0 < P.a)
    (o : b.pole.x (IsLocalRing.closedPoint K) ∉ A.markAtThree.support)
    (c : b.compatibleRead i) (j : Function.Injective (initialJets i (finrank K U)))
    (w : MovingRow K (conormalBundle A.C.cartier) (A.markAtThree^3) b.pole.x S)
    (x : A.fastPrevious S D P z = 0)
    (y : (finrank K (A.withPoint S b.cartier D P z):ℤ) = P.a-(finrank K U:ℤ)) :
    ∃ R : A.C.rows, Function.Injective (A.joined_sections R U z) := by
  obtain ⟨W,h,k,B,p,⟨l⟩,u⟩ := b.motions_of_moving S D w
  exact b.joined_from_pencil i o a j
    (b.pencil_for_sample i S c v (b.pure_of_exact S a.le x y) h k B p l u)
end

section
/-! Paper I, Lemma 6.3 from independent auxiliary witnesses on the marked curve. -/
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
open LineExtension TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.SectionCurve
attribute [local instance] cohomologyBaseModule
attribute [local instance 2100] AffineParameters.zariski
open BinaryFrame.Presented
open IsLocalRing
variable [IsAlgClosed K] [CharZero K] (A)

/-- Lemma 6.3 on the original curve. The two ranks may be attained
by unrelated auxiliary data. The test plane is chosen before Q. -/
theorem MarkedRows.two_ranks_transverse
    (pr : Prime f) (p : MarkedMeet.Crossing v f s O)
    (c : Crossing.One v 67 f 6 s O) (k : SamePair v f s)
    (h : Nonnegative D) (a : 0 < P.a) (b : 0 ≤ P.b) (t : 0 < z)
    (j : z.den ≤ 3*z.num.toNat)
    (s₀ : P.a+3 ≤ pair D fast+9*P.a-P.b) (r : 0≤jetLoss D P z ∧ jetLoss D P z≤P.a)
    (x : A.firstAux D P z) (y : A.onePole D P z (jetLoss D P z).toNat)
    (L : Submodule K (A.fastH D P)) :
    GeneralRows K (conormalBundle A.C.cartier) (fun R => A.transverse R L z) := by
  let _ := A.integralF
  let _ := coord_domain pr
  have o := A.open_pair c k h a t j x y
  obtain ⟨_,_,_,⟨_,_,g⟩,_⟩ := A.pole_for_space (Algebra.linearMap K (Coord f))
    (algebraMap K (Coord f)).injective pr p o
  refine A.from_one_extension L c k h a.le b t s₀ r (g.mono fun _ e => e.2.1) ?_
  intro U d
  obtain ⟨Q,q,⟨w,_,f₁⟩,i,i₀,i₁⟩ := A.ordinary_sample U pr p o
  obtain ⟨S,m,w₀,w₁⟩ := f₁.exists_row
  exact q.make_example i S j a w i₀ i₁ m w₀ (by rw [d]; exact w₁)
end

section
/-! Paper I, Proposition 6.1 with an arbitrary prescribed subspace. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open EPI.FastChain.AddPoint EPI.FastChain.Pole
open EPI.FastChain (inner)
open EPI.Incidence.Coble.AlgebraicGerm
open BinaryFrame EPI.Mixed.Effective
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPIOneMarkedRees Hartogs ActualSecondGeometry CenterMeet
open EPI.PolynomialJet FastContacts EPI.Incidence.Image
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {Q : Fin 2 → Geometric K} {y : Input → PowerSeries K} {μ : Geometric K}
variable {V : Cover T (μ • s)} {W : Ten → Fin 2 → PowerSeries K}
variable {A : MarkedRows v f s}
open MarkedSlice IntegralSpecialization EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
open IsLocalRing

/-- Proposition 6.1 in the original numerical window, for every
prescribed subspace of H. The open set can depend on that subspace. -/
theorem MarkedRows.proposition_6_1 (H : LocalModel e v f s Q T)
    (n₀ : μ ≠ 0) (c : Classified V Q y W) (f₀ : FullPair (s:=s) (μ:=μ) Q V W)
    (hd : Nonnegative D) (a : 2 ≤ P.a) (b : 2 ≤ P.b) (e₀ : 2 ∣ P.a)
    (w : EPI.Mixed.Window D P z)
    (j : 4 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions))
    (L : Submodule (Geometric K) (A.fastH D P)) :
    GeneralRows (Geometric K) (conormalBundle A.C.cartier) (fun R => A.transverse R L z) := by
  let _ := Deform.geometric_charZero K
  have hz : 0 < z := Rat.num_pos.mp (by have := window_step w; omega)
  obtain ⟨x,y⟩ := MarkedRows.window_bounds (A:=A) n₀ c f₀ hd a b e₀ w j
  obtain ⟨d,g⟩ := window_hypotheses a b e₀ w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_,_,_,p,q,_⟩ := f₀
  exact A.two_ranks_transverse H.fast_prime q r p.pair hd (by omega) (by omega) hz
    (window_step w).le g d x y L
end

section
/-! One model for all subspaces in the fast rank test. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open EPI.Incidence.Marked hiding X
open EPI.FastChain.AddPoint EPI.FastChain.Pole
open EPI.FastChain (inner)
open EPI.Incidence.Coble.AlgebraicGerm
open BinaryFrame EPI.Mixed.Effective
open EPI.Incidence.Coble.Copies EPI.Incidence.Coble.BlowCenter
open EPI.Incidence.Coble.BlowBase EPI.Incidence.Coble.LocalDisk
open EPI.Incidence.Coble.RelativeCurve EPI.Incidence.Coble.Bridge EPI.Incidence.Coble.Normal
open EPI.Incidence.Coble.ProjectiveMarks EPI.Incidence.Coble.FastCurve
open EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.FiberEquation
open EPIOneMarkedRees Hartogs ActualSecondGeometry CenterMeet
open EPI.PolynomialJet FastContacts EPI.Incidence.Image
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
variable {e : FieldOfDefinition →+* K} {v : Ten → Geometric K × Geometric K}
variable {f s : Bin (Geometric K)} {T : FastContacts.Family e v f}
variable {Q : Fin 2 → Geometric K} {y : Input → PowerSeries K} {μ : Geometric K}
variable {V : Cover T (μ • s)} {W : Ten → Fin 2 → PowerSeries K}
variable {A : MarkedRows v f s}
open MarkedSlice IntegralSpecialization EPI.ActualNormalConnecting
attribute [local instance] Hartogs.over overClosed
attribute [local instance 2100] Field.toCommRing
open IsLocalRing
open EPI.Directional EPI.Elliptic.MarkedCubic ValuedArc
attribute [local instance] baseLaurent geometricAlgebraic

/-- On a single original marked model, first choose the numerical
data and the subspace in the last quotient, then the open family of rows. -/
theorem original_transversality (e : FieldOfDefinition →+* K) :
    ∃ v f s Q T, LocalModel e v f s Q T ∧
      ∃ μ : Geometric K, μ ≠ 0 ∧ ∃ V : Cover T (μ • s), ∃ y W,
        Classified V Q y W ∧ AlgebraicMarking e v y W ∧ FullPair (s:=s) (μ:=μ) Q V W ∧
        ∃ A : MarkedRows v f s, A.ellipticStatement ∧ A.slowMatches ∧ A.fixedFast ∧
          ∀ (D : Div) (P : Powers) (z : ℚ), Nonnegative D →
          2 ≤ P.a → 2 ≤ P.b → 2 ∣ P.a → EPI.Mixed.Window D P z →
          4 ∣ Slots.long ((oldClass D).2 ∘ Slots.positions) →
          ∀ L : Submodule (Geometric K) (A.fastH D P),
            GeneralRows (Geometric K) (conormalBundle A.C.cartier) (fun R => A.transverse R L z) := by
  obtain ⟨v,f,s,Q,T,H,μ,n,V,y,W,c,t,h,A,l,m,d,_⟩ := central_marked_rows e
  refine ⟨v,f,s,Q,T,H,μ,n,V,y,W,c,t,h,A,l,m,d,?_⟩
  exact fun _ _ _ => MarkedRows.proposition_6_1 H n c h
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
