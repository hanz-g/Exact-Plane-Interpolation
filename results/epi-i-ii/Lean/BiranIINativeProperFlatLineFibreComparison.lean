import BiranIINativeActualInvertibleCofinalFrames
import BiranIINativeFlatFiberComparison
import BiranIINativeFiniteFramedAffineCoverHigherVanishing
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback

/-! The actual proper flat line of Paper II Proposition 2.2 and its literal residue-field
pullbacks. The official coherent proper finiteness theorem removes the earlier supplied finite
cover cohomology hypothesis. The original genuine invertible line supplies the actual flat
stalks; no prescribed frames or comparison data. -/
namespace BiranII.NativeProperFlatLineFibreComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open BiranII.NativeActualInvertibleCofinalFrames BiranII.NativeCofinalLineStalkFlat
open BiranII.NativeFlatFiberComparison BiranII.NativeFiniteFramedAffineCoverHigherVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of R))]
variable [IsProper (X ↘ Spec (CommRingCat.of R))]

omit [IsNoetherianRing R] in
theorem actual_native_proper_invertible_fibre_finite
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M)
    (p : PrimeSpectrum R) (n : ℕ) :
    Module.Finite p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hM
  let a := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
  let Z := pullback (X ↘ Spec (CommRingCat.of R)) a
  let r := pullback.snd (X ↘ Spec (CommRingCat.of R)) a
  let j := pullback.fst (X ↘ Spec (CommRingCat.of R)) a
  let W := (Scheme.Modules.pullback j).obj M
  let _ : Z.Over (Spec (CommRingCat.of p.asIdeal.ResidueField)) := ⟨r⟩
  let _ : IsProper (Z ↘ Spec (CommRingCat.of p.asIdeal.ResidueField)) :=
    inferInstanceAs (IsProper r)
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z W := inferInstance
  let _ : W.IsFinitePresentation := inferInstance
  exact AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper p.asIdeal.ResidueField W n

variable [Flat (X ↘ Spec (CommRingCat.of R))]

/-- Semicontinuity and Euler constancy for the actual same line on
the same proper flat family. The only cutoff condition is that it
really computes full Euler characteristics. All finiteness operands
and flatness of the actual stalks are proved from the proper family. -/
theorem actual_native_proper_flat_invertible_fibre_invariants
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :
    (∀ (p : PrimeSpectrum R) (n : ℕ),
      Module.Finite p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n)) ∧
    (∀ n : ℕ,UpperSemicontinuous (fun p : PrimeSpectrum R => betti M p n)) ∧
    (∀ (n : ℕ) (p q : PrimeSpectrum R),p ≤ q → betti M p n ≤ betti M q n) ∧
    (∀ N : ℕ,
      (∀ (p : PrimeSpectrum R) (n : ℕ),N ≤ n →
        Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n)) →
      IsLocallyConstant (fun p : PrimeSpectrum R => chi M p N) ∧
      ∀ p q : PrimeSpectrum R,p ≤ q → chi M p N = chi M q N) := by
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M := hM
  let _ : M.IsFinitePresentation := inferInstance
  let _ : M.IsQuasicoherent := inferInstance
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (CommRingCat.of R))
  let _ : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (CommRingCat.of R))]
    infer_instance
  let _ : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  have hF := actual_native_genuine_invertible_hasCofinalFrames M hM
  have hStalk (x : X) : Module.Flat R (M.presheaf.stalk x) :=
    actual_native_cofinal_line_stalk_flat_over_base R M hF x
  have hfin (n : ℕ) : Module.Finite R (Cohomology M n) :=
    AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper R M n
  have hS (n : ℕ) : UpperSemicontinuous (fun p : PrimeSpectrum R => betti M p n) :=
    TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber M hStalk hfin n
  refine ⟨fun p n => actual_native_proper_invertible_fibre_finite M hM p n,hS,?_,?_⟩
  · intro n p q hpq
    have z := (PrimeSpectrum.le_iff_specializes _ _).mp hpq
    have ho := upperSemicontinuous_iff_isOpen_preimage.mp (hS n) (betti M q n+1)
    exact Nat.le_of_lt_succ (z.mem_open ho (Nat.lt_succ_self _))
  · intro N hVan
    have hχ : IsLocallyConstant (fun p : PrimeSpectrum R => chi M p N) :=
      TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_fiber M hStalk hfin N hVan
    refine ⟨hχ,?_⟩
    intro p q hpq
    have z := (PrimeSpectrum.le_iff_specializes _ _).mp hpq
    have ho := IsLocallyConstant.iff_isOpen_fiber.mp hχ (chi M q N)
    exact z.mem_open ho (Set.mem_singleton _)

/-- Properness of the original nonempty family also supplies an
actual common cutoff for the full fibre Euler characteristics. -/
theorem actual_native_proper_flat_invertible_uniform_fibre_euler [Nonempty X]
    (M : X.Modules) (hM : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M) :
    ∃ N : ℕ,
      (∀ (p : PrimeSpectrum R) (n : ℕ),N ≤ n →
        Subsingleton (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (CommRingCat.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) n)) ∧
      ∀ cutoff : ℕ,N ≤ cutoff →
        IsLocallyConstant (fun p : PrimeSpectrum R => chi M p cutoff) ∧
        ∀ p q : PrimeSpectrum R,p ≤ q → chi M p cutoff = chi M q cutoff := by
  have hF := actual_native_genuine_invertible_hasCofinalFrames M hM
  obtain ⟨N,hN⟩ := actual_native_proper_framed_line_uniform_fibre_higher_zero
    (X ↘ Spec (CommRingCat.of R)) M hF
  have hC := (actual_native_proper_flat_invertible_fibre_invariants (R := R) (X := X) M hM).2.2.2
  exact ⟨N,hN,fun cutoff hcut => hC cutoff (fun p n hn => hN p n (hcut.trans hn))⟩

end
end BiranII.NativeProperFlatLineFibreComparison
