import EPIPaperISexticOriginalCobleDVRCanonicalNativeGammaResidual
import EPIPaperISexticOriginalCobleActualGammaATranslatedFiniteCorrectionAssembly

/-! Actual corrected finite generator in the identical moving
conductor Rees ring, now for the translated prescribed rational class.
The quotient and old radius are unchanged; the lift witnesses are
chosen anew on the translated velocity roster. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj BiranII EPIOneMarkedRees HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev J₀ := OriginalCobleOldCoordinateCenter K
private abbrev ρ := MvPolynomial.map (σ := Fin 2) (PowerSeries.constantCoeff (R := K))
private abbrev d (t : actualReesIndex (J K v)) :=
  originalCobleDVRSelectedReesDenominator K v t (1 : Plane K)
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev β (t : actualReesIndex (J K v)) := originalCobleDVRReesAwayCoeff K v (d K v t)
private abbrev F (t : actualReesIndex (J K v)) :=
  β K v t ((MvPolynomial.map (σ := Fin 2) (PowerSeries.C : K →+* PowerSeries K)) (literalOriginalY0Equation K))
private abbrev u (t : actualReesIndex (J K v)) := β K v t t.val
private abbrev τ (t : actualReesIndex (J K v)) := β K v t (MvPolynomial.C (PowerSeries.X : PowerSeries K))
private abbrev A := (originalCobleCoframeFormFiniteA K)^6
private abbrev P := actualAChartXZPolynomial K (originalCobleEulerAllBranchPolynomial K)
private abbrev η := literalRatPointSource K
private abbrev R (shift : K) := originalCobleActualTranslatedEulerThreePoleRational K shift

variable (s : actualReesIndex (J₀ K)) (t : actualReesIndex (J K v))
variable (ht : (ρ K) t.val = s.val)
variable (hn : originalCobleAffineNormalizationFromPlane K s.val ≠ 0)
variable (hp : (J₀ K).map (originalCobleAffineNormalizationFromPlane K) =
  Ideal.span (Set.singleton (originalCobleAffineNormalizationFromPlane K s.val)))
private abbrev ψ := originalCobleDVRCanonicalNativeGammaCoeff K v s t ht hn hp

theorem originalCobleDVRCanonicalNativeGamma_translated_finite_corrected_generator
    (shift : K) (g H : B K v t) (a : SrcA K)
    (hI : RingHom.ker (ψ K v s t ht hn hp) = Ideal.span (insert (τ K v t) (Set.singleton g)))
    (hF : F K v t - (u K v t)^2*g = τ K v t*H)
    (hU : ψ K v s t ht hn hp (u K v t) = P K) (hP : P K ≠ 0)
    (ha : η K a = originalCobleActualGammaA_translated_finite_correction_value K shift
      (A K * ψ K v s t ht hn hp H)) :
    ∃ α b : B K v t,
      ψ K v s t ht hn hp α = A K ∧ ψ K v s t ht hn hp b = a ∧
      let τ₀ := τ K v t
      let G := α*g + b*τ₀
      let J := α*H - (u K v t)^2*b
      G ∈ RingHom.ker (ψ K v s t ht hn hp) ∧
      α*(F K v t)-(u K v t)^2*G = τ₀*J ∧
      η K (ψ K v s t ht hn hp J) = (η K (P K))^2*R K shift := by
  let q := ψ K v s t ht hn hp
  have hq : Function.Surjective q :=
    (originalCobleConductorReesChartRingHom_surjective K s hn hp).comp
      (originalCobleDVRCanonicalNativeChartReduction_surj K v s t ht)
  obtain ⟨α,hα⟩ := hq (A K)
  obtain ⟨b,hb⟩ := hq a
  let τ₀ := τ K v t
  let u₀ := u K v t
  let F₀ := F K v t
  let G₀ := α*g+b*τ₀
  let J₀ := α*H-u₀^2*b
  refine ⟨α,b,hα,hb,?_⟩
  change G₀ ∈ RingHom.ker q ∧ α*F₀-u₀^2*G₀ = τ₀*J₀ ∧ η K (q J₀) = (η K (P K))^2*R K shift
  have hg : g ∈ RingHom.ker q :=
    (congrArg (fun I : Ideal (B K v t) => g∈I) hI).mpr
      (Ideal.subset_span (Set.mem_insert_of_mem τ₀ (Set.mem_singleton g)))
  have hτ : τ₀ ∈ RingHom.ker q :=
    (congrArg (fun I : Ideal (B K v t) => τ₀∈I) hI).mpr
      (Ideal.subset_span (Set.mem_insert τ₀ _))
  refine ⟨(RingHom.ker q).add_mem ((RingHom.ker q).mul_mem_left α hg)
    ((RingHom.ker q).mul_mem_left b hτ),?_,?_⟩
  · calc
      α*F₀-u₀^2*G₀ = α*(F₀-u₀^2*g)-u₀^2*b*τ₀ := by dsimp [G₀]; ring
      _ = α*(τ₀*H)-u₀^2*b*τ₀ := congrArg (fun z => α*z-u₀^2*b*τ₀) hF
      _ = τ₀*J₀ := by dsimp [J₀]; ring
  · have hDen : (η K (P K))^2 ≠ 0 := pow_ne_zero 2 fun e =>
      hP ((literalRatPointSource_injective K) (e.trans (map_zero _).symm))
    have hval : η K a = η K (A K * q H) / (η K (P K))^2 - R K shift := ha
    have hu : q u₀ = P K := hU
    have hl : q (α*H) = A K * q H :=
      (map_mul q α H).trans (congrArg (fun z : SrcA K => z*q H) hα)
    have hR : q (u₀^2*b) = (P K)^2*a :=
      (map_mul q (u₀^2) b).trans (congrArg₂ (fun x y : SrcA K => x*y)
        ((map_pow q u₀ 2).trans (congrArg (fun z : SrcA K => z^2) hu)) hb)
    have hJ : q J₀ = A K * q H-(P K)^2*a :=
      (map_sub q (α*H) (u₀^2*b)).trans (congrArg₂ (fun x y : SrcA K => x-y) hl hR)
    have hη : η K ((P K)^2*a) = (η K (P K))^2*η K a :=
      (map_mul (η K) ((P K)^2) a).trans
        (congrArg (fun z : RatFunc K => z*η K a) (map_pow (η K) (P K) 2))
    calc
      _ = η K (A K * q H) - (η K (P K))^2 * η K a :=
        (congrArg (η K) hJ).trans ((map_sub (η K) (A K*q H) ((P K)^2*a)).trans
          (congrArg (fun z : RatFunc K => η K (A K*q H)-z) hη))
      _ = _ := by
        rw [hval]
        calc
          _ = η K (A K * q H) -
            (η K (A K * q H) / (η K (P K))^2 * (η K (P K))^2 - (η K (P K))^2*R K shift) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hDen,sub_sub_cancel]

end EPIPaperISexticProj.E0AlgebraicSpecialization
