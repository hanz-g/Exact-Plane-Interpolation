import EPIPaperISexticOriginalCobleOriginalGammaCanonicalConductorAChart

/-! The two actual binary coordinate opens of the original Γ can be
covered by its original A overlap and an axis patch in the corresponding
literal plane C/B chart which avoids all twenty normalized branches. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

def originalCobleGammaBranchPolynomialHomogeneous : Poly K :=
  ∏ i : ActualE0BranchIndex, (coordX K -
    MvPolynomial.C (originalCobleEulerAllBranchParameter K i) * coordZ K)

private abbrev S := Proj (grade K)
private abbrev D (f : Poly K) : (S K).Opens := Proj.basicOpen (grade K) f

omit [CharZero K] [IsAlgClosed K] in
theorem originalCobleGammaBinaryCover_A_overlap :
    D K (formA K) = D K (coordX K) ⊓ D K (coordZ K) := by
  change Proj.basicOpen (grade K) ((coordX K)^2 * (coordZ K)^4) =
    Proj.basicOpen (grade K) (coordX K) ⊓ Proj.basicOpen (grade K) (coordZ K)
  rw [Proj.basicOpen_mul,Proj.basicOpen_pow _ _ 2 (by decide),Proj.basicOpen_pow _ _ 4 (by decide)]

private theorem originalCobleGammaBranchPolynomialHomogeneous_notMem_X
    (I : Ideal (Poly K)) [I.IsPrime] (hX : coordX K ∈ I) (hZ : coordZ K ∉ I) :
    originalCobleGammaBranchPolynomialHomogeneous K ∉ I := by
  classical
  intro h
  change (∏ i : ActualE0BranchIndex, (coordX K -
    MvPolynomial.C (originalCobleEulerAllBranchParameter K i) * coordZ K)) ∈ I at h
  obtain ⟨i,_,hi⟩ := (Ideal.IsPrime.prod_mem_iff.mp h)
  let a := originalCobleEulerAllBranchParameter K i
  have ha : a ≠ 0 :=
    EPI.Roster.model.branch_nonzero (EPI.Roster.embed K) (EPI.Roster.embed_injective K) i
  have hU : IsUnit (MvPolynomial.C a : Poly K) := (isUnit_iff_ne_zero.mpr ha).map MvPolynomial.C
  have hSub : MvPolynomial.C a * coordZ K ∈ I := by
    have k := I.sub_mem hX hi
    have hr : coordX K - (coordX K - MvPolynomial.C a * coordZ K) =
        MvPolynomial.C a * coordZ K := by ring
    exact (congrArg (fun z : Poly K => z ∈ I) hr).mp k
  exact hZ ((I.unit_mul_mem_iff_mem hU).mp hSub)

private theorem originalCobleGammaBranchPolynomialHomogeneous_notMem_Z
    (I : Ideal (Poly K)) [I.IsPrime] (hX : coordX K ∉ I) (hZ : coordZ K ∈ I) :
    originalCobleGammaBranchPolynomialHomogeneous K ∉ I := by
  classical
  intro h
  change (∏ i : ActualE0BranchIndex, (coordX K -
    MvPolynomial.C (originalCobleEulerAllBranchParameter K i) * coordZ K)) ∈ I at h
  obtain ⟨i,_,hi⟩ := (Ideal.IsPrime.prod_mem_iff.mp h)
  let a := originalCobleEulerAllBranchParameter K i
  have k := I.add_mem hi (I.mul_mem_left (MvPolynomial.C a) hZ)
  have hr : coordX K - MvPolynomial.C a * coordZ K + MvPolynomial.C a * coordZ K = coordX K := by ring
  exact hX ((congrArg (fun z : Poly K => z ∈ I) hr).mp k)

theorem originalCobleGammaBinaryCover_finite_axis :
    D K (coordZ K) ≤ D K (formA K) ⊔
      (D K (formC K) ⊓ D K (originalCobleGammaBranchPolynomialHomogeneous K)) := by
  classical
  intro x hx
  let I : Ideal (Poly K) := x.asHomogeneousIdeal.toIdeal
  let _ : I.IsPrime := x.isPrime
  have hI : I.IsPrime := inferInstance
  have hZ : coordZ K ∉ I := hx
  by_cases hA : formA K ∈ I
  · have hZpow : (coordZ K)^4 ∉ I := fun hz => hZ (hI.mem_of_pow_mem 4 hz)
    have hXY : (coordX K)^2 * (coordZ K)^4 ∈ I := hA
    have hX : coordX K ∈ I := hI.mem_of_pow_mem 2 ((hI.mem_or_mem hXY).resolve_right hZpow)
    have hC : formC K ∉ I := by
      intro hc
      have hp : (coordZ K)^9 ∈ I :=
        (congrArg (fun z : Poly K => z ∈ I) (z_ninth K)).mpr
          (I.sub_mem (I.mul_mem_left ((coordZ K)^3) hc)
            (I.mul_mem_left (MvPolynomial.C (89 : K) * (coordX K)^3) hA))
      exact hZ (hI.mem_of_pow_mem 9 hp)
    have hP : originalCobleGammaBranchPolynomialHomogeneous K ∉ I :=
      originalCobleGammaBranchPolynomialHomogeneous_notMem_X K I hX hZ
    exact Or.inr ⟨hC,hP⟩
  · exact Or.inl hA

theorem originalCobleGammaBinaryCover_infinite_axis :
    D K (coordX K) ≤ D K (formA K) ⊔
      (D K (formB K) ⊓ D K (originalCobleGammaBranchPolynomialHomogeneous K)) := by
  classical
  intro x hx
  let I : Ideal (Poly K) := x.asHomogeneousIdeal.toIdeal
  let _ : I.IsPrime := x.isPrime
  have hI : I.IsPrime := inferInstance
  have hX : coordX K ∉ I := hx
  by_cases hA : formA K ∈ I
  · have hXpow : (coordX K)^2 ∉ I := fun hx' => hX (hI.mem_of_pow_mem 2 hx')
    have hXY : (coordX K)^2 * (coordZ K)^4 ∈ I := hA
    have hZ : coordZ K ∈ I := hI.mem_of_pow_mem 4 ((hI.mem_or_mem hXY).resolve_left hXpow)
    have hB : formB K ∉ I := by
      intro hb
      have hp : (coordX K)^7 ∈ I :=
        (congrArg (fun z : Poly K => z ∈ I) (x_seventh K)).mpr
          (I.sub_mem (I.mul_mem_left (coordX K) hb) (I.mul_mem_left (coordZ K) hA))
      exact hX (hI.mem_of_pow_mem 7 hp)
    have hP : originalCobleGammaBranchPolynomialHomogeneous K ∉ I :=
      originalCobleGammaBranchPolynomialHomogeneous_notMem_Z K I hX hZ
    exact Or.inr ⟨hB,hP⟩
  · exact Or.inl hA

end EPIPaperISexticProj.E0AlgebraicSpecialization
