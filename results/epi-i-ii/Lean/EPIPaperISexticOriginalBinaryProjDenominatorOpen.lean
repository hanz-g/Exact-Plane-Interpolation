import EPIPaperISexticOriginalBinaryProjRatFuncChart

/-! The denominator open of a polynomial is the true principal open on
the original binary Proj chart, with the actual polynomial Spec chart
arrow and its literal evaluation criterion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry Polynomial

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K]

private abbrev P := Proj (grade K)
private abbrev B := CommRingCat.of K[X]

private theorem originalBinaryProjPolynomialParameter_isAffine (i : Fin 2) :
    IsAffineOpen (originalBinaryProjParameterOpen K i) :=
  Proj.isAffineOpen_basicOpen (grade K) (MvPolynomial.X i)
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i))
    Nat.zero_lt_one

def originalBinaryProjPolynomialSpec (i : Fin 2) :
    Spec (B K) ⟶ P K :=
  Spec.map (originalBinaryProjPolynomialSectionsIso K i).inv ≫
    (originalBinaryProjPolynomialParameter_isAffine K i).fromSpec

instance originalBinaryProjPolynomialSpec_isOpenImmersion (i : Fin 2) :
    IsOpenImmersion (originalBinaryProjPolynomialSpec K i) := by
  unfold originalBinaryProjPolynomialSpec
  infer_instance

theorem originalBinaryProjPolynomialSpec_range (i : Fin 2) :
    (originalBinaryProjPolynomialSpec K i).opensRange = originalBinaryProjParameterOpen K i := by
  let e := originalBinaryProjPolynomialSectionsIso K i
  let h := originalBinaryProjPolynomialParameter_isAffine K i
  change (Spec.map e.inv ≫ h.fromSpec).opensRange = _
  exact (Scheme.Hom.opensRange_comp_of_isIso (Spec.map e.inv) h.fromSpec).trans h.opensRange_fromSpec

def originalBinaryProjPolynomialDenominatorOpen (i : Fin 2) (q : K[X]) : (P K).Opens :=
  (P K).basicOpen ((originalBinaryProjPolynomialSectionsIso K i).hom q)

set_option backward.isDefEq.respectTransparency false in
theorem originalBinaryProjPolynomialDenominator_preimage (i : Fin 2) (q : K[X]) :
    originalBinaryProjPolynomialSpec K i ⁻¹ᵁ originalBinaryProjPolynomialDenominatorOpen K i q =
      PrimeSpectrum.basicOpen q := by
  let e := originalBinaryProjPolynomialSectionsIso K i
  let h := originalBinaryProjPolynomialParameter_isAffine K i
  let a := Spec.map e.inv
  have he : e.inv (e.hom q) = q :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e.hom_inv_id) q
  change (a ≫ h.fromSpec) ⁻¹ᵁ (P K).basicOpen (e.hom q) = _
  calc
    _ = a ⁻¹ᵁ (h.fromSpec ⁻¹ᵁ (P K).basicOpen (e.hom q)) :=
      Scheme.Hom.comp_preimage a h.fromSpec _
    _ = a ⁻¹ᵁ PrimeSpectrum.basicOpen (e.hom q) :=
      congrArg (fun V => a ⁻¹ᵁ V) (h.fromSpec_preimage_basicOpen (e.hom q))
    _ = PrimeSpectrum.basicOpen (e.inv (e.hom q)) := SpecMap_preimage_basicOpen e.inv (e.hom q)
    _ = _ := congrArg PrimeSpectrum.basicOpen he

theorem originalBinaryProjPolynomialDenominator_mem_of_coordinate
    (i : Fin 2) (x : PrimeSpectrum K[X]) (a : K)
    (hx : ∀ p : K[X], p ∈ x.asIdeal ↔ p.eval a = 0) (q : K[X]) :
    originalBinaryProjPolynomialSpec K i x ∈ originalBinaryProjPolynomialDenominatorOpen K i q ↔
      q.eval a ≠ 0 := by
  have he := originalBinaryProjPolynomialDenominator_preimage K i q
  change x ∈ (originalBinaryProjPolynomialSpec K i ⁻¹ᵁ
    originalBinaryProjPolynomialDenominatorOpen K i q) ↔ _
  rw [he]
  exact not_congr (hx q)

end EPIPaperISexticProj
