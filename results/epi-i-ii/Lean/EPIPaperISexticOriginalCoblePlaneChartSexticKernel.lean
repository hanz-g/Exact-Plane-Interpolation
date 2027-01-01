import EPIPaperISexticOriginalY0AffinePrincipalEquation
import EPIPaperISexticOriginalAxisPrincipalChart

/-! Transfer the previously verified principal kernels in polynomial
coordinates back to all three actual homogeneous-localization maps of
the original sextic. Each generator is F/Yᵢ⁶ on the same plane chart. -/
noncomputable section
namespace EPIPaperISexticProj

open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K]

def originalCoblePlaneChartSextic (i : Fin 3) : PlaneChart K i :=
  Away.mk (planeGrade K) (planeY_grade K i) 6
    (literalSexticImplicitEquation K) (literalSexticImplicitEquation_homogeneous K)

private theorem transport_chart_kernel {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (w : R →+* S) (q : S →+* T) (hw : Function.Surjective w) (f : R) (g : S)
    (hK : (q.comp w).ker = Ideal.span {f}) (hf : w f = g) :
    q.ker = Ideal.span {g} := by
  have hc : q.ker.comap w = (q.comp w).ker := RingHom.comap_ker q w
  calc
    q.ker = (q.ker.comap w).map w := (Ideal.map_comap_of_surjective w hw _).symm
    _ = Ideal.span {g} := by rw [hc, hK, Ideal.map_span, Set.image_singleton, hf]

omit [CharZero K] in
private theorem degreeZeroA_ker_of_composition :
    ((literalSexticGradedChartQuotient K 0).comp (planeWrite K).toRingHom).ker =
      affineImageIdeal K := by
  let q := literalSexticGradedChartQuotient K 0
  let e := literalY0AffineImageToNamedChart K
  let v := (actualImageFactorRing K).comp e.symm.toRingHom
  have hv : Function.Injective v := (actualImageFactorRing_injective K).comp e.symm.injective
  have h : v.comp q = chartPullback K := literalY0AffineImageToNamedChart_factor K
  rw [affineImageIdeal_exact]
  apply Ideal.ext
  intro x
  let z := planeWrite K x
  have hAt : v (q z) = chartPullback K z := RingHom.congr_fun h z
  change q z = 0 ↔ chartPullback K z = 0
  constructor
  · intro hx
    exact hAt.symm.trans ((congrArg v hx).trans (map_zero v))
  · intro hx
    apply hv
    exact hAt.trans (hx.trans (map_zero v).symm)

omit [CharZero K] in
private theorem planeChartA_write_F :
    planeWrite K (literalOriginalY0Equation K) = originalCoblePlaneChartSextic K 0 := by
  let z := originalCoblePlaneChartSextic K 0
  have hRead : planeRead K z = literalOriginalY0Equation K :=
    literalOriginalY0PlaneRead_mk K 6 (literalSexticImplicitEquation K)
      (literalSexticImplicitEquation_homogeneous K)
  have hWrite : ∀ t : Tgt0 K, planeWrite K (planeRead K t) = t := by
    intro t
    obtain ⟨p,rfl⟩ := planeWrite_surjective K t
    exact congrArg (planeWrite K) (DFunLike.congr_fun (planeRead_planeWrite K) p)
  exact (congrArg (planeWrite K) hRead.symm).trans (hWrite z)

private theorem planeChartA_kernel :
    (literalSexticGradedChartQuotient K 0).ker =
      Ideal.span {originalCoblePlaneChartSextic K 0} :=
  transport_chart_kernel (planeWrite K).toRingHom (literalSexticGradedChartQuotient K 0)
    (planeWrite_surjective K) (literalOriginalY0Equation K) _
    ((degreeZeroA_ker_of_composition K).trans (literalOriginalY0AffineIdeal_eq_span K))
    (planeChartA_write_F K)

private theorem planeChartAxis_kernel (b : Bool) :
    (literalSexticGradedChartQuotient K (literalOriginalAxisDen b)).ker =
      Ideal.span {originalCoblePlaneChartSextic K (literalOriginalAxisDen b)} := by
  let z := originalCoblePlaneChartSextic K (literalOriginalAxisDen b)
  have hRead : literalOriginalAxisPlaneRead K b z = literalOriginalAxisEquation K b :=
    literalOriginalAxisPlaneRead_mk K b 6 (literalSexticImplicitEquation K)
      (literalSexticImplicitEquation_homogeneous K)
  have hWrite : literalOriginalAxisPlaneWrite K b (literalOriginalAxisEquation K b) = z :=
    (congrArg (literalOriginalAxisPlaneWrite K b) hRead.symm).trans
      (literalOriginalAxisPlaneWrite_read K b z)
  exact transport_chart_kernel (literalOriginalAxisPlaneWrite K b).toRingHom
    (literalSexticGradedChartQuotient K (literalOriginalAxisDen b))
    (literalOriginalAxisPlaneWrite_surjective K b) (literalOriginalAxisEquation K b) z
    (literalOriginalAxisPolynomialToChart_ker K b) hWrite

theorem originalCoblePlaneChartSextic_kernel (i : Fin 3) :
    (literalSexticGradedChartQuotient K i).ker =
      Ideal.span {originalCoblePlaneChartSextic K i} := by
  rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 from by decide) i with rfl | rfl | rfl
  · exact planeChartA_kernel K
  · exact planeChartAxis_kernel K false
  · exact planeChartAxis_kernel K true

end EPIPaperISexticProj
