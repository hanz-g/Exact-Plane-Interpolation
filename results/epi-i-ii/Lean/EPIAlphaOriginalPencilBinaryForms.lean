import EPIActualPulledHomogeneousFormSection
import EPIPaperICobleStandardBinaryProjAtlas

/-! The exact two homogeneous forms of original Alpha Lemma 2.4:
[X²+2Y²:XY]. Their standard Proj basic opens cover the whole binary
projective line and their native pulled O(2) sections are literal
homogeneous-form sections. The coordinate choice on the actual old
normalization is a separate, retained chart comparison. -/
noncomputable section
namespace EPI.AlphaOriginalPencilBinaryForms
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Scheme.Modules HomogeneousLocalization
open EPI.ActualPulledHomogeneousFormSection EPI.ActualSignedProjPulledFrames EPI.ProjSignedHomogeneousShift
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
universe u
variable (K : Type u) [Field K]
abbrev pencilGrade := MvPolynomial.homogeneousSubmodule (Fin 2) K
private abbrev A := MvPolynomial (Fin 2) K
private abbrev x (i : Fin 2) : A K := MvPolynomial.X i
private abbrev G := pencilGrade K
private theorem hx (i : Fin 2) : x K i∈G K 1 := MvPolynomial.isHomogeneous_X K i

def alphaPencilNumerator : A K := (x K 0)^2+MvPolynomial.C (2:K)*(x K 1)^2
def alphaPencilDenominator : A K := x K 0*x K 1

theorem alpha_pencil_numerator_grade : alphaPencilNumerator K∈G K 2 := by
  have hs (i : Fin 2) : (x K i)^2∈G K 2 := by
    simpa only [Nat.nsmul_eq_mul,Nat.mul_one] using SetLike.pow_mem_graded 2 (hx K i)
  unfold alphaPencilNumerator
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.add_mem _ (hs 0) (Submodule.smul_mem _ _ (hs 1))

theorem alpha_pencil_denominator_grade : alphaPencilDenominator K∈G K 2 :=
  SetLike.mul_mem_graded (hx K 0) (hx K 1)

private theorem x_cube :
    (x K 0)^3=x K 0*alphaPencilNumerator K-MvPolynomial.C (2:K)*x K 1*alphaPencilDenominator K := by
  unfold alphaPencilNumerator alphaPencilDenominator
  ring

private theorem y_cube_twice :
    MvPolynomial.C (2:K)*(x K 1)^3=x K 1*alphaPencilNumerator K-x K 0*alphaPencilDenominator K := by
  unfold alphaPencilNumerator alphaPencilDenominator
  ring

variable [CharZero K]
theorem alpha_pencil_actual_binary_basicOpen_cover :
    Proj.basicOpen (G K) (alphaPencilNumerator K) ⊔
      Proj.basicOpen (G K) (alphaPencilDenominator K)=⊤ := by
  classical
  have hCov : (⨆ i : Fin 2,Proj.basicOpen (G K) (x K i))=⊤ :=
    Proj.iSup_basicOpen_eq_top (G K) (MvPolynomial.X : Fin 2→A K)
      (MvPolynomial.irrelevant_eq_span_X (Fin 2) K).le
  apply top_unique
  intro z _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hCov.ge (Opens.mem_top z))
  let I : Ideal (A K) := z.asHomogeneousIdeal.toIdeal
  let _ : I.IsPrime := z.isPrime
  have hI : I.IsPrime := inferInstance
  by_cases hN : alphaPencilNumerator K∈I
  · by_cases hD : alphaPencilDenominator K∈I
    · have hXpow : (x K 0)^3∈I := (x_cube K).symm ▸
        I.sub_mem (I.mul_mem_left (x K 0) hN)
          (I.mul_mem_left (MvPolynomial.C (2:K)*x K 1) hD)
      have hYpow : MvPolynomial.C (2:K)*(x K 1)^3∈I :=
        (y_cube_twice K).symm ▸ I.sub_mem (I.mul_mem_left (x K 1) hN) (I.mul_mem_left (x K 0) hD)
      have hU : IsUnit (MvPolynomial.C (2:K) : A K) :=
        (isUnit_iff_ne_zero.mpr (show (2:K)≠0 from two_ne_zero)).map MvPolynomial.C
      have hY : (x K 1)^3∈I :=
        (hI.mem_or_mem hYpow).resolve_left (fun h => hI.ne_top (I.eq_top_of_isUnit_mem h hU))
      have h0 : x K 0∈I := hI.mem_of_pow_mem 3 hXpow
      have h1 : x K 1∈I := hI.mem_of_pow_mem 3 hY
      fin_cases i
      · exact False.elim (hi h0)
      · exact False.elim (hi h1)
    · exact Or.inr hD
  · exact Or.inl hN

omit [CharZero K] in
theorem alpha_pencil_native_pulled_form_sections_chart_read
    {X : Scheme.{u}} (p : X⟶Proj (G K)) (i : Fin 2)
    (V : X.Opens) (hV : V≤p⁻¹ᵁ Proj.basicOpen (G K) (x K i)) :
    let L := (Scheme.Modules.pullback p).obj (Proj.twistingSheaf (G K) 2)
    let f := x K i
    let U := Proj.basicOpen (G K) f
    let m := nativeSignedModelFactorSection (G K) p 2 (hx K i) V hV
    L.presheaf.map V.leTop.op
      (actualPulledHomogeneousFormSection (G K) p (alpha_pencil_numerator_grade K)) =
      p.appLE U V hV (signedHomogeneousChartCoeff (G K) (alphaPencilNumerator K)
        (alpha_pencil_numerator_grade K) (hx K i) U le_rfl) • m ∧
    L.presheaf.map V.leTop.op
      (actualPulledHomogeneousFormSection (G K) p (alpha_pencil_denominator_grade K)) =
      p.appLE U V hV (signedHomogeneousChartCoeff (G K) (alphaPencilDenominator K)
        (alpha_pencil_denominator_grade K) (hx K i) U le_rfl) • m :=
  ⟨actual_pulled_homogeneous_form_section_chart_read (G K) p
      (alpha_pencil_numerator_grade K) (hx K i) V hV,
    actual_pulled_homogeneous_form_section_chart_read (G K) p
      (alpha_pencil_denominator_grade K) (hx K i) V hV⟩

end EPI.AlphaOriginalPencilBinaryForms
