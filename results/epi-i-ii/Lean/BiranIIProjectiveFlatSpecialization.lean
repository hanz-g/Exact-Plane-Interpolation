import BiranIIProjectiveLineCohomology
import BiranIINativeFlatFiberComparison
import BiranIINativeFiniteFramedAffineCoverHigherVanishing

/-! Projectivity supplies all degrees, and a finite affine cover can
be chosen internally. The Euler comparison is stated for every
sufficiently high cutoff, without imposing a surface cutoff. -/
namespace BiranII.ExplicitProjectivity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EPI.ActualOpenDualFrame
open BiranII.NativeFlatFiberComparison
open BiranII.NativeFiniteFramedAffineCoverHigherVanishing
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
  {r : X ⟶ Spec (.of R)} (h : Projective r) [Flat r]
  (M : X.Modules) (fr : HasNativeCofinalFrames M)

include h fr in
theorem Projective.specialize {ι : Type u} [Fintype ι] [Nonempty ι] (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (cover : ⨆ i, U i = ⊤)
    {p q : PrimeSpectrum R} (s : p ≤ q) :
    let _ : X.Over (Spec (.of R)) := ⟨r⟩
    (∀ n, betti M p n ≤ betti M q n) ∧
    (∀ n ≥ Fintype.card ι, chi M p n = chi M q n) := by
  let _ : X.Over (Spec (.of R)) := ⟨r⟩
  have _ : X.IsProjectiveOver R := h
  have _ : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have _ : Flat (X ↘ Spec (.of R)) := inferInstanceAs (Flat r)
  exact native_specialization M U hU cover fr (fun n _ => h.line M fr n) s

include h fr in
theorem Projective.comparison :
    let _ : X.Over (Spec (.of R)) := ⟨r⟩
    ∃ N, ∀ ⦃p q : PrimeSpectrum R⦄, p ≤ q →
    (∀ n, betti M p n ≤ betti M q n) ∧
    (∀ n ≥ N, chi M p n = chi M q n) := by
  classical
  let _ : X.Over (Spec (.of R)) := ⟨r⟩
  have _ : X.IsProjectiveOver R := h
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  rcases isEmpty_or_nonempty X with empty|inh
  · refine ⟨Fintype.card (ULift.{u} Unit), fun p q hpq =>
      h.specialize M fr (fun _ : ULift.{u} Unit => ⊥) (fun _ => isAffineOpen_bot X) ?_ hpq⟩
    exact SetLike.ext fun x => isEmptyElim x
  obtain ⟨s,U,hs,hcov,hU,_⟩ := actual_native_exists_finite_framed_affine_cover M fr
  let _ : Nonempty s := hs.to_subtype
  refine ⟨Fintype.card s, fun p q hpq =>
    h.specialize M fr (fun i : s => U i) (fun i => hU i i.property) ?_ hpq⟩
  simpa only [Finset.sup_eq_iSup,iSup_subtype] using hcov

end
end BiranII.ExplicitProjectivity
