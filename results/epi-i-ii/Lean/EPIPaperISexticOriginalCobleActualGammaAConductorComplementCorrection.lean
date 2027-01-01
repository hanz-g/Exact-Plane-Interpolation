import EPIPaperISexticOriginalCobleActualGammaAGlobalRationalCoefficient
import EPIPaperISexticOriginalCobleActualEulerSameArcRationalCech

/-! On the true unbranched conductor complement of original Γ_A, the
normalized rational correction is represented by an actual section.
The only denominators are the three prescribed poles, all among the
twenty literal conductor factors. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev E := algebraMap K[X] (RatFunc K)
private abbrev η := literalRatPointSource K
private abbrev p := originalCobleEulerAllBranchPolynomial K
private abbrev P := actualAChartXZPolynomial K (p K)
private abbrev pole (i : Fin 3) := originalCobleEulerPoleParameter K i
private abbrev f (i : Fin 3) : K[X] := Polynomial.X - Polynomial.C (pole K i)
private abbrev Q := f K 0 * f K 1 * f K 2
private abbrev N : K[X] := Polynomial.X - Polynomial.C (pole K 0 + pole K 1 + pole K 2)

theorem originalCobleActualEulerThreePoleDenominator_dvd_conductor : Q K ∣ p K := by
  classical
  let j₀ := originalCobleEulerPoleIndex 0
  let j₁ := originalCobleEulerPoleIndex 1
  let j₂ := originalCobleEulerPoleIndex 2
  let S : Finset ActualE0BranchIndex := {j₀,j₁,j₂}
  let a (j : ActualE0BranchIndex) := Polynomial.X-Polynomial.C (originalCobleEulerAllBranchParameter K j)
  have h01 : j₀ ≠ j₁ := by decide
  have h02 : j₀ ≠ j₂ := by decide
  have h12 : j₁ ≠ j₂ := by decide
  have hS0 : j₀ ∉ ({j₁,j₂} : Finset ActualE0BranchIndex) := by simp [h01,h02]
  have hS1 : j₁ ∉ ({j₂} : Finset ActualE0BranchIndex) := by simp [h12]
  have hprod : (∏ j ∈ S, a j) = Q K := by
    change (∏ j ∈ insert j₀ (insert j₁ {j₂}), a j) = _
    rw [Finset.prod_insert hS0,Finset.prod_insert hS1,Finset.prod_singleton]
    exact (mul_assoc (f K 0) (f K 1) (f K 2)).symm
  exact hprod ▸ Finset.prod_dvd_prod_of_subset S Finset.univ a (Finset.subset_univ S)

theorem originalCobleActualEulerThreePoleRational_mul_conductor_sq :
    ∃ c : SrcA K, originalCobleActualEulerThreePoleRational K * (η K (P K))^2 = η K c := by
  obtain ⟨b,hb⟩ := originalCobleActualEulerThreePoleDenominator_dvd_conductor K
  let F : K[X] →+* RatFunc K := E K
  have hn (a : K) : F (Polynomial.X-Polynomial.C a) ≠ 0 :=
    fun e => Polynomial.X_sub_C_ne_zero a ((RatFunc.algebraMap_injective K) (e.trans (map_zero F).symm))
  have hQ : F (Q K) ≠ 0 := by
    change F (f K 0 * f K 1 * f K 2) ≠ 0
    rw [map_mul,map_mul]
    exact mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _)
  have hP : η K (P K) = F (Q K) * F b :=
    (originalCobleActualA_polynomial_rational K (p K)).trans
      ((congrArg F hb).trans (map_mul F _ _))
  refine ⟨actualAChartXZPolynomial K (N K * Q K * b^2),?_⟩
  have hR : F (N K * Q K * b^2) = F (N K) * F (Q K) * (F b)^2 :=
    (map_mul F (N K * Q K) (b^2)).trans
      (congrArg₂ (fun a z : RatFunc K => a*z) (map_mul F (N K) (Q K)) (map_pow F b 2))
  change (F (N K) / F (Q K)) * (η K (P K))^2 = _
  calc
    _ = (F (N K) / F (Q K)) * (F (Q K) * F b)^2 :=
      congrArg (fun z => (F (N K)/F (Q K))*z^2) hP
    _ = ((F (N K)/F (Q K))*F (Q K)) * (F (Q K)*(F b)^2) := by ring
    _ = F (N K) * (F (Q K)*(F b)^2) :=
      congrArg (fun z => z * (F (Q K)*(F b)^2)) (div_mul_cancel₀ _ hQ)
    _ = F (N K) * F (Q K) * (F b)^2 := (mul_assoc _ _ _).symm
    _ = F (N K * Q K * b^2) := hR.symm
    _ = _ := (originalCobleActualA_polynomial_rational K (N K * Q K * b^2)).symm

omit [CharZero K] [IsAlgClosed K] in
private theorem originalGammaPrincipal_fraction_actual_section
    (d a : SrcA K) (hd : d ≠ 0) (n : ℕ) (x : RatFunc K)
    (hx : x*(η K d)^n = η K a) :
    let U : (Spec (CommRingCat.of (SrcA K))).Opens := PrimeSpectrum.basicOpen d
    ∃ z : Γ(Scheme.Opens.toScheme U,⊤),
      (Scheme.ΓSpecIso (CommRingCat.of (RatFunc K))).hom
        ((originalCobleActualGammaA_principal_generic K d hd).appTop z) = x := by
  let A := CommRingCat.of (SrcA K)
  let W := CommRingCat.of (Localization.Away d)
  let L := CommRingCat.of (RatFunc K)
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen d
  have hd' : η K d ≠ 0 := fun e => hd ((literalRatPointSource_injective K) (e.trans (map_zero _).symm))
  let k : W →+* RatFunc K :=
    IsLocalization.Away.lift (S := ↥W) (g := η K) d (isUnit_iff_ne_zero.mpr hd')
  let β : W ⟶ L := CommRingCat.ofHom k
  let e : U.toScheme ≅ Spec W := basicOpenIsoSpecAway (R := A) d
  let g := originalCobleActualGammaA_principal_generic K d hd
  let δ : Submonoid.powers d := ⟨d^n,⟨n,rfl⟩⟩
  let u : W := IsLocalization.mk' (↥W) a δ
  have hprod : u * algebraMap (SrcA K) (↥W) (d^n) = algebraMap (SrcA K) (↥W) a :=
    IsLocalization.mk'_spec (↥W) a δ
  have hk (b : SrcA K) : k (algebraMap (SrcA K) (↥W) b) = η K b :=
    IsLocalization.Away.lift_eq (S := ↥W) (g := η K) d (isUnit_iff_ne_zero.mpr hd') b
  have hu : k u * (η K d)^n = η K a := by
    have hh := congrArg k hprod
    rw [map_mul,hk,hk,map_pow] at hh
    exact hh
  have hval : k u=x := mul_right_cancel₀ (pow_ne_zero _ hd') (hu.trans hx.symm)
  let uTop := (Scheme.ΓSpecIso W).inv u
  let z := e.hom.appTop uTop
  have hg : g ≫ e.hom = Spec.map β :=
    (Category.assoc _ _ _).trans (by rw [e.inv_hom_id,Category.comp_id])
  have ha : e.hom.appTop ≫ g.appTop = (Spec.map β).appTop :=
    (Scheme.Hom.comp_appTop g e.hom).symm.trans (congrArg Scheme.Hom.appTop hg)
  have hn : (Scheme.ΓSpecIso L).hom ((Spec.map β).appTop uTop) = k u :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality β) uTop).trans
      (congrArg (fun w : W => k w) (ConcreteCategory.congr_hom (Scheme.ΓSpecIso W).inv_hom_id u))
  exact ⟨z,(congrArg (Scheme.ΓSpecIso L).hom (ConcreteCategory.congr_hom ha uTop)).trans
    (hn.trans hval)⟩

theorem originalCobleActualGammaA_correction_on_conductor_complement
    (a : SrcA K) (hP : P K ≠ 0) :
    let U : (Spec (CommRingCat.of (SrcA K))).Opens := PrimeSpectrum.basicOpen (P K)
    ∃ z : Γ(Scheme.Opens.toScheme U,⊤),
      (Scheme.ΓSpecIso (CommRingCat.of (RatFunc K))).hom
        ((originalCobleActualGammaA_principal_generic K (P K) hP).appTop z) =
        η K a / (η K (P K))^2 - originalCobleActualEulerThreePoleRational K := by
  obtain ⟨b,hb⟩ := originalCobleActualEulerThreePoleRational_mul_conductor_sq K
  have hD : (η K (P K))^2 ≠ 0 := pow_ne_zero _ fun e =>
    hP ((literalRatPointSource_injective K) (e.trans (map_zero _).symm))
  apply originalGammaPrincipal_fraction_actual_section K (P K) (a-b) hP 2
  rw [sub_mul,div_mul_cancel₀ _ hD,hb,map_sub]

end EPIPaperISexticProj.E0AlgebraicSpecialization
