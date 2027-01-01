import EPIPaperICommonChainGenericRanks
import EPIPaperICommonApplicationSinglePointRows

/-! Actual saturated sections and auxiliary ranks on the original marked fast curve, given suitable restriction families. -/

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
/-! Reading the actual saturated weighted sections of an arbitrary subline in a two-sheeted degeneration. -/
open BinaryFrame.Presented
variable {Y₀ : Scheme.{u}} [Y₀.Over (Spec (.of K))]

def LimitOnCurve (ρ : R →+* k) (π : R) (K : Type u) [Field K] [Algebra R K]
    {Y : Scheme.{u}} [Y.Over (Spec (.of K))]
    (M : InvertibleSheaf Y) (J : Y.IdealSheafData) (w : ℕ → ℕ) (m : ℕ)
    (L : InvertibleSheaf Y) (j : W →ₗ[k] Z) : Prop :=
  ∃ (B N : InvertibleSheaf Y) (r : EPI.ExtRow B.obj N.obj),
    Nonempty (B.obj ⊗ N.obj ≅ M.obj) ∧
    let _ := line_row_qc B N r
    Nonempty (Family ρ π K (actualSaturatedWeightedSections (K:=K) r.i r.p J w m L.obj) j)

theorem LimitOnCurve.bound {M L : InvertibleSheaf Y₀} {J : Y₀.IdealSheafData}
    {w : ℕ → ℕ} {r : ℕ} {j : W →ₗ[k] Z}
    (h : LimitOnCurve ρ π K M J w a L j)
    (ht : ∀ (S : Type u) [AddCommGroup S] [Module K S],
      Family ρ π K S j → finrank K S ≤ r) :
    anyBound K M J w a L r := by
  obtain ⟨B,N,D,hd,hf⟩ := h
  let _ := line_row_qc B N D
  obtain ⟨H⟩ := hf
  exact ⟨B,N,D,hd,ht _ H⟩
end

section
/-! Two limits on the marked curve give the first auxiliary test and the single-pole test. -/
open BinaryFrame.Presented

def MarkedRows.atLimit (A : MarkedRows v f s) (ρ : R →+* k) (π : R)
    (P : Powers) (z : ℚ) (L : InvertibleSheaf A.C.ideal.subscheme)
    (j : W →ₗ[k] Z) : Prop :=
  LimitOnCurve ρ π K (conormalBundle A.C.cartier) A.markAtThree
    (order z.den z.num.toNat P.a.toNat P.b.toNat) (P.a.toNat-1) L j

theorem MarkedRows.atLimit.first {j : W →ₗ[k] Z}
    (h : A.atLimit ρ π P z (A.fastOn D) j)
    (e : ∀ (S : Type u) [AddCommGroup S] [Module K S],
      Family ρ π K S j → finrank K S = 0) : A.firstAux D P z :=
  LimitOnCurve.bound h fun S _ _ H => (e S H).le

theorem MarkedRows.atLimit.second {j : W →ₗ[k] Z}
    {q : SpecOf K ⟶ A.C.ideal.subscheme} (c : q.ker.IsEffectiveCartier)
    (r : q ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _)
    (h : A.atLimit ρ π P z (withPole c ⊗ A.fastOn D) j)
    (hD : FastData D P z) {d : ℕ} (hd : d ≤ (fastNeed D P z).toNat)
    (e : ∀ (S : Type u) [AddCommGroup S] [Module K S],
      Family ρ π K S j → finrank K S + (fastNeed D P z).toNat ≤ P.a.toNat) :
    A.onePole D P z d := by
  have hl := hD.loss
  refine ⟨q,c,r,P.a.toNat-(fastNeed D P z).toNat,by omega,?_⟩
  refine LimitOnCurve.bound h fun S _ _ H => ?_
  exact Nat.le_sub_of_add_le (e S H)
end

section
/-! The fast-curve reductions follow from realizing the chain restrictions, with no rank hypotheses. -/
def MarkedRows.chainRestriction (A : MarkedRows v f s)
    (D : Div) (P : Powers) (z : ℚ) (σ : Equiv.Perm Ten) : Prop :=
  ∀ (w : Wide.Window (slotProblem D P z σ) 0.84) (c : Placement w (fourth D σ))
    (μ : ℤ) (l s : ℚ), Wide.Lift μ → 0 < l → l < 1 → 0 < s → s < 1 →
    FastChain.Realized (slotProblem D P z σ) ((oldClass D).2 ∘ σ) μ
        (c.series μ).P (c.series μ).R l s →
    (∀ i, i < P.a.toNat → (c.series μ).q i =
        order z.den z.num.toNat P.a.toNat P.b.toNat (P.a.toNat-1-i)) →
    ∃ (R k : Type u) (_ : CommRing R) (_ : Field k) (_ : Algebra R K) (_ : CharZero k)
      (_ : IsDomain R) (_ : IsPrincipalIdealRing R) (_ : Module.Flat R K)
      (ρ : R →+* k) (π : R), Function.Surjective ρ ∧ π ≠ 0 ∧ ρ π = 0 ∧
    ∃ x : Fin 3 → k, (∀ i, x i ≠ 0) ∧
      A.atLimit ρ π P z (A.fastOn D) ((c.series μ).jets x (pair D fast)) ∧
      ∃ (q : SpecOf K ⟶ A.C.ideal.subscheme) (p : q.ker.IsEffectiveCartier),
        q ≫ (A.C.ideal.subscheme ↘ Spec (.of K)) = 𝟙 _ ∧
        A.atLimit ρ π P z (withPole p ⊗ A.fastOn D) ((c.series μ).jets x (pair D fast+1))

theorem MarkedRows.from_chains (h : FastData D P z) {σ : Equiv.Perm Ten} (t : ChainTest.{u} D P z σ)
    (g : A.chainRestriction D P z σ) :
    A.firstAux D P z ∧ ∀ d ≤ (fastNeed D P z).toNat, A.onePole D P z d := by
  obtain ⟨w,c,μ,l,s,hu,a,b,d,e,hw,hq,hr⟩ := t
  obtain ⟨R,k,ir,ik,ia,ic,id,ip,it,ρ,π,hρ,hπ,hp,x,hx,j,q,u,v,k'⟩ :=
    g w c μ l s hu a b d e hw hq
  obtain ⟨inj,_,room⟩ := hr k x hx
  exact ⟨j.first (fun _ _ _ H => H.vanish hρ hπ hp inj),
    fun _ hd => k'.second u v h hd (fun _ _ _ H => H.room hρ hπ hp h.loss.1 room)⟩
end

section
/-! Only geometric restrictions on the selected powers are needed, and the base may depend on the two rational slopes. -/
def MarkedRows.chainTests (A : MarkedRows v f s) : Prop :=
  ConeEventually (fun D m => Critical D m →
    let B := EPI.Mixed.select D m
    let z := EPI.Mixed.speed D m
    Prepared v D m B z → FastData D B z →
    A.chainRestriction D B z Slots.positions)
    EPI.Tail.r (fun _ => 1)

theorem MarkedRows.single_of_chains (N : A.G.rows) (g : A.chainTests) : A.singleTests N := by
  obtain ⟨ε,t,M,n,l⟩ := g
  refine ⟨ε,t,M,n,?_⟩
  intro D m u w e _ _ b r
  obtain ⟨c,h⟩ := A.from_chains r (FastChain.placed r) (l D m u w e b r)
  exact ⟨c,h _ (min_le_right _ _)⟩

theorem MarkedRows.chains_of_all
    (h : ∀ D P z, FastData D P z → A.chainRestriction D P z Slots.positions) :
    A.chainTests := by
  refine ⟨1,by norm_num,1,by norm_num,?_⟩
  intro D m _ _ _ _ _ _ g
  exact h D _ _ g
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
