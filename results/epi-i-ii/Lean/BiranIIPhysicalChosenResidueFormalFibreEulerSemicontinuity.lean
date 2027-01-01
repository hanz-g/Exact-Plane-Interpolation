import BiranIIPhysicalChosenResidueFormalTotalAllFinite
import BiranIINativeCofinalLineStalkFlat
import BiranIINativeFiniteFramedAffineCoverHigherVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-! Actual all residue fibres of the identical chosen complete trait.
The literal residue-field pullback of the very same composite line is
used in each degree. This strengthens the numerical closed/fraction
Euler comparison by the genuine proper-flat official fibre theorem.
No general proper coherent cohomology finiteness is assumed: the
complete native total finiteness is the previous actual theorem. -/
namespace BiranII.PhysicalChosenResidueFormalFibreEulerSemicontinuity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open BiranII.OriginalSecondRelativeReesPhysicalCut
open BiranII.NativeChosenFormalPhysicalPair
open BiranII.PhysicalChosenResidueFormalClosedEuler
open BiranII.PhysicalChosenResidueFormalTotalAllFinite
open BiranII.NativeCofinalLineOfficialInvertible
open BiranII.NativeCofinalLineStalkFlat
open BiranII.NativeFiniteFramedAffineCoverHigherVanishing
open scoped AlgebraicGeometry BigOperators
set_option autoImplicit false
noncomputable section
universe u w w'
variable (k : Type u) [Field k]
local notation "PS" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PS →+* k)))
local notation "param" => (Spec.map (CommRingCat.ofHom
  (Polynomial.eval₂RingHom (PowerSeries.C : k →+* PS) PowerSeries.X)))

def NativeChosenFormalFibreInvariants
    {G E : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) : Prop :=
  let X := pullback p l
  let jA : X ⟶ G := pullback.fst p l
  let rA : X ⟶ Spec (CommRingCat.of PS) := pullback.snd p l
  let MA : X.Modules := (Scheme.Modules.pullback jA).obj M
  let a (q : PrimeSpectrum PS) := Spec.map (CommRingCat.ofHom (algebraMap PS q.asIdeal.ResidueField))
  let Z (q : PrimeSpectrum PS) := pullback rA (a q)
  let W (q : PrimeSpectrum PS) := (Scheme.Modules.pullback (pullback.fst rA (a q))).obj MA
  let beta (q : PrimeSpectrum PS) (n : ℕ) : ℕ :=
    let _ : (Z q).Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) := ⟨pullback.snd rA (a q)⟩
    Module.finrank q.asIdeal.ResidueField (Cohomology (W q) n)
  let chi (cutoff : ℕ) (q : PrimeSpectrum PS) : ℤ :=
    let _ : (Z q).Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) := ⟨pullback.snd rA (a q)⟩
    eulerCharBelow q.asIdeal.ResidueField (Z q) (W q) cutoff
  (∀ q : PrimeSpectrum PS, ∀ n : ℕ,
    let _ : (Z q).Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) := ⟨pullback.snd rA (a q)⟩
    Module.Finite q.asIdeal.ResidueField (Cohomology (W q) n)) ∧
  (∀ n : ℕ, UpperSemicontinuous (fun q => beta q n)) ∧
  (∀ (n : ℕ) (q q' : PrimeSpectrum PS), q ⤳ q' → beta q n ≤ beta q' n) ∧
  ∃ N : ℕ, (∀ (q : PrimeSpectrum PS) (n : ℕ), N ≤ n → Subsingleton (Cohomology (W q) n)) ∧
    ∀ cutoff : ℕ, N ≤ cutoff → IsLocallyConstant (chi cutoff) ∧
      ∀ q q' : PrimeSpectrum PS, chi cutoff q = chi cutoff q'

theorem actual_native_chosen_formal_fibre_invariants
    {G E : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of PS) ⟶ E)
    (M : G.Modules) (h : NativeChosenFormalTotalAllFinite k p l M) :
    NativeChosenFormalFibreInvariants k p l M := by
  obtain ⟨hFlat,hProper,hInt,hM,hfin,_hHigher⟩ := h
  unfold NativeChosenFormalFibreInvariants
  intro X jA rA MA a Z W beta chi
  let _ : X.Over (Spec (CommRingCat.of PS)) := ⟨rA⟩
  let _ : IsProper rA := hProper
  let _ : Flat (X ↘ Spec (CommRingCat.of PS)) := hFlat
  let _ : IsIntegral X := hInt
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace rA
  let _ : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from rA]
    infer_instance
  let _ : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  let _ : MA.IsQuasicoherent :=
    (actual_native_cofinal_line_finitePresentation_and_quasicoherent MA hM).2
  have hStalk (x : X) : Module.Flat PS (MA.presheaf.stalk x) :=
    actual_native_cofinal_line_stalk_flat_over_base PS MA hM x
  obtain ⟨P,_hP₀,hP,_hPactual,hPY⟩ :=
    TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback_of_compactSpace MA hStalk hfin
  have hF (q : PrimeSpectrum PS) (n : ℕ) :
      let _ : (Z q).Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) := ⟨pullback.snd rA (a q)⟩
      Module.Finite q.asIdeal.ResidueField (Cohomology (W q) n) := by
    intro overQ
    let _ : (Z q).Over (Spec (CommRingCat.of q.asIdeal.ResidueField)) := overQ
    obtain ⟨e⟩ := hPY q.asIdeal.ResidueField (Z q) (pullback.fst rA (a q))
      (IsPullback.of_hasPullback rA (a q)) n
    let _ : Module.Finite PS (P.X (n : ℤ)) := (hP (n : ℤ)).1
    let C := ((ModuleCat.extendScalars (algebraMap PS q.asIdeal.ResidueField)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P
    let _ : Module.Finite q.asIdeal.ResidueField (C.homology (n : ℤ)) :=
      P.finite_homology_extendScalars (algebraMap PS q.asIdeal.ResidueField) (n : ℤ)
    exact Module.Finite.equiv e
  have hS (n : ℕ) : UpperSemicontinuous (fun q => beta q n) :=
    TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber MA hStalk hfin n
  have hSpec (n : ℕ) (q q' : PrimeSpectrum PS) (hqq : q ⤳ q') : beta q n ≤ beta q' n := by
    by_contra! hn
    have hO := (hS n).isOpen_preimage (beta q n)
    exact (lt_irrefl (beta q n)) (hqq.mem_open hO hn)
  obtain ⟨N,hN⟩ := actual_native_proper_framed_line_uniform_fibre_higher_zero rA MA hM
  refine ⟨hF,hS,hSpec,N,hN,?_⟩
  intro cutoff hcut
  have hχ : IsLocallyConstant (chi cutoff) :=
    TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber MA hStalk hfin cutoff
      (fun q n hn => hN q n (hcut.trans hn))
  exact ⟨hχ,fun q q' => hχ.apply_eq_of_preconnectedSpace q q'⟩

def NativeChosenPrincipalFormalClosedFibreInvariantResult
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ) : Prop :=
  let E : (Spec R).Opens := PrimeSpectrum.basicOpen δ
  ∃ l : Spec (CommRingCat.of PS) ⟶ E.toScheme,
    (l ≫ E.ι) ≫ μ = param ∧ c ≫ l = Spec.map α ≫ sZero ∧
    NativeChosenFormalHigherPair k b pE K sZero cut α l M ∧
    NativeChosenFormalClosedEulerResult k b pE K sZero cut α l M π D₀ sH nH ∧
    NativeChosenFormalTotalAllFinite k (b ≫ pE) l M ∧
    NativeChosenFormalFibreInvariants k (b ≫ pE) l M

theorem actual_native_chosen_principal_formal_closed_fibre_invariants
    (R : CommRingCat.{u}) (δ : R) (μ : Spec R ⟶ Spec (CommRingCat.of (Polynomial k)))
    {G X : Scheme.{u}} (b : G ⟶ X)
    (pE : X ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (K : CommRingCat.{u}) (sZero : Spec K ⟶ Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen δ))
    (cut : SecondPhysicalCut b (pullback.fst pE sZero)) (α : K ⟶ CommRingCat.of k)
    (M : G.Modules) {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k)) (D₀ : Y.Modules)
    {ι : Type w} {Marks : ι → Type w'} (sH : Finset (Σ i, Marks i))
    (nH : (Σ i, Marks i) → ℕ)
    (h : NativeChosenPrincipalFormalClosedAllFiniteResult k R δ μ b pE K sZero cut α M π D₀ sH nH) :
    NativeChosenPrincipalFormalClosedFibreInvariantResult k R δ μ b pE K sZero cut α M π D₀ sH nH := by
  obtain ⟨l,hl,hResidue,hPair,hC,hAll⟩ := h
  exact ⟨l,hl,hResidue,hPair,hC,hAll,
    actual_native_chosen_formal_fibre_invariants k (b ≫ pE) l M hAll⟩

end

open Lean Lean.Meta Lean.Elab Command
set_option autoImplicit false
set_option maxRecDepth 4096 in
run_cmd do
  let hn := ``BiranII.PhysicalChosenResidueFormalTotalAllFinite.actual_original_physical_chosen_formal_total_all_finite
  let h ← getConstInfo hn
  let (ty,p) ← liftTermElabM <| withExactOriginalFormalPairTelescope h.type #[] #[]
    fun keep args central all => do
      unless central.isAppOfArity ``BiranII.PhysicalChosenResiduePlaneSignedFullEuler.ChosenPhysicalSignedPlaneFullEuler 12 &&
          all.isAppOfArity ``BiranII.PhysicalChosenResidueFormalTotalAllFinite.NativeChosenPrincipalFormalClosedAllFiniteResult 21 do
        throwError "Exact original central and actual all-degree finite predicates differ"
      let nativeArgs := all.getAppArgs
      let hp := mkAppN (mkConst hn (h.levelParams.map Level.param)) args
      let hc := mkAppN (mkConst ``And.left) #[central,all,hp]
      let hf := mkAppN (mkConst ``And.right) #[central,all,hp]
      let nn := ``NativeChosenPrincipalFormalClosedFibreInvariantResult
      let ci ← getConstInfo nn
      let pTy := mkAppN (mkConst nn (ci.levelParams.map Level.param)) nativeArgs
      let fn := ``actual_native_chosen_principal_formal_closed_fibre_invariants
      let fi ← getConstInfo fn
      let pf := mkAppN (mkConst fn (fi.levelParams.map Level.param)) (nativeArgs.push hf)
      return (← mkForallFVars keep (mkAppN (mkConst ``And) #[central,pTy]) (generalizeNondepLet := false),
        ← mkLambdaFVars keep (mkAppN (mkConst ``And.intro) #[central,pTy,hc,pf]) (generalizeNondepLet := false))
  unless !ty.hasFVar && !ty.hasLooseBVars && !ty.hasMVar &&
      !p.hasFVar && !p.hasLooseBVars && !p.hasMVar do
    throwError "Exact original same-l formal fibre Euler and semicontinuity proposition and proof not closed"
  liftCoreM <| addDecl (.thmDecl {
    name := `BiranII.PhysicalChosenResidueFormalFibreEulerSemicontinuity.actual_original_physical_chosen_formal_fibre_euler_semicontinuity
    levelParams := h.levelParams, type := ty, value := p })
end BiranII.PhysicalChosenResidueFormalFibreEulerSemicontinuity
