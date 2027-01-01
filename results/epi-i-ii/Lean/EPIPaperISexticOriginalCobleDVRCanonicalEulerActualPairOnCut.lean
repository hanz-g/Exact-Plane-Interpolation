import EPIPaperISexticOriginalCobleDVRSecondActualPairTransport
import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaUnitAffineTau

/-! Transport one chosen native regular pair from the literal canonical
unit cut. The cut element and the second member are parameters, so the
two-frame expressions never elaborate inside the geometric transport. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev τ (t : actualReesIndex (J K v)) :=
  originalCobleDVRReesAwayCoeff K v (d K v t) (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev S {t : actualReesIndex (J K v)} (f : B K v t) := Localization.Away f
private abbrev lift {t : actualReesIndex (J K v)} (f : B K v t) :
    B K v t →+* S K v f := algebraMap (B K v t) (S K v f)

private theorem localizationAway_domain_and_map_ne_zero
    {R : Type u} [CommRing R] (hD : IsDomain R) (f a : R)
    (hf : f ≠ 0) (ha : a ≠ 0) :
    IsDomain (Localization.Away f) ∧ (algebraMap R (Localization.Away f)) a ≠ 0 := by
  let _ : IsDomain R := hD
  let φ := algebraMap R (Localization.Away f)
  have hP : Submonoid.powers f ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hf
  have hφ : Function.Injective φ :=
    IsLocalization.injective (M := Submonoid.powers f) (S := Localization.Away f) hP
  exact ⟨Localization.Away.isDomain hf,fun h => ha (hφ (h.trans (map_zero φ).symm))⟩

theorem originalCobleDVRCanonicalEulerUnitCut_domain_and_tau_nonzero
    (t : actualReesIndex (J K v)) (f : B K v t) (hf : f ≠ 0) :
    IsDomain (S K v f) ∧ lift K v f (τ K v t) ≠ (0 : S K v f) := by
  have hD := originalCobleDVRSelectedNativeChart_domain_tau K v t (1 : Plane K) one_ne_zero
  exact @localizationAway_domain_and_map_ne_zero (B K v t) _ hD.1 f (τ K v t) hf hD.2.2

private abbrev ψ (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v))
    (ht : (ρ K) t.val = s.val) (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val))) :=
  originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp

theorem originalCobleDVRCanonicalEulerUnitCut_actual_pair
    (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v))
    (ht : (ρ K) t.val = s.val) (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
    (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
      Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
    (f : B K v t) (hf : IsUnit (ψ K v s t ht hn hp f)) (g : S K v f)
    (hI : (IsLocalization.Away.lift (S := S K v f) (g := ψ K v s t ht hn hp) f hf).ker =
      Ideal.span (insert (lift K v f (τ K v t)) (Set.singleton g)))
    (hr : ∀ z : S K v f, g*z ∈ Ideal.span (Set.singleton (lift K v f (τ K v t))) →
      z ∈ Ideal.span (Set.singleton (lift K v f (τ K v t))))
    (hτ : ∀ z : S K v f, (lift K v f (τ K v t))*z ∈ Ideal.span (Set.singleton g) →
      z ∈ Ideal.span (Set.singleton g)) :
    let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
    let E := originalCobleDVRCanonicalNativeGammaUnitSections K v t f
    ∃ r : OriginalCobleDVRSecondCentralPairIndex K v,
      ∃ h : r.U=U,
        cast (congrArg (fun V : (originalCobleDVRFirstGlued K v).affineOpens =>
          (Γ(originalCobleDVRFirstGlued K v,V.val) : Type u)) h) r.tg.val = E.hom.hom g := by
  let ψ₀ := ψ K v s t ht hn hp
  let η := literalRatPointSource K
  have hf₀ : f ≠ 0 := by
    intro e
    have hz : η (ψ₀ f) = 0 :=
      (congrArg (fun z : B K v t => η (ψ₀ z)) e).trans ((congrArg η (map_zero ψ₀)).trans (map_zero η))
    exact not_isUnit_zero ((congrArg IsUnit hz).mp (hf.map η))
  obtain ⟨hD,hNZ⟩ := originalCobleDVRCanonicalEulerUnitCut_domain_and_tau_nonzero K v t f hf₀
  let _ : IsDomain (S K v f) := hD
  let U := originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
  let E := originalCobleDVRCanonicalNativeGammaUnitSections K v t f
  let e : S K v f →+* Γ(originalCobleDVRFirstGlued K v,U.val) := E.hom.hom
  let q : S K v f →+* SrcA K := IsLocalization.Away.lift (S := S K v f) (g := ψ₀) f hf
  let a := lift K v f (τ K v t)
  have ha : q a=0 := RingHom.mem_ker.mp
    ((congrArg (fun L : Ideal (S K v f) => a∈L) hI).mpr (Ideal.subset_span (Set.mem_insert _ _)))
  have hη : (η.comp q) a = 0 := (congrArg η ha).trans (map_zero η)
  have hJ : (originalCobleDVRSecondCenter K v).ideal U = q.ker.map e :=
    originalCobleDVRCanonicalNativeGammaUnitOpen_center_exact K v s t ht hn hp f hf
  have hJ' : (originalCobleDVRSecondCenter K v).ideal U = (Ideal.span (insert a (Set.singleton g))).map e :=
    hJ.trans (congrArg (Ideal.map e) hI)
  have hT : e a = originalCobleDVRSecondAffineTau K v U :=
    originalCobleDVRCanonicalNativeGammaUnitOpen_actual_tau K v t f
  exact originalCobleDVRSecond_actualPair_of_ringIso K v U E (η.comp q) a g hJ' hT hNZ hη hr hτ

end EPIPaperISexticProj.E0AlgebraicSpecialization
