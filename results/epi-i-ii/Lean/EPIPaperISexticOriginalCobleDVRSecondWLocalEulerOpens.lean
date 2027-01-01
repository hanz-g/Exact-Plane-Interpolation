import EPIPaperISexticOriginalCobleDVRSecondWLocalEulerProjection

noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
private theorem exact_local_euler_opens {K D : Type u} [CommRing K] [CommRing D] [Algebra K D]
    {X : Scheme.{u}} (E : X ⟶ standardBinaryProj D) (δ : D) :
    let S := MvPolynomial.homogeneousSubmodule (Fin 2) D
    let Z := MvPolynomial.homogeneousSubmodule (Fin 2) K
    let c := standardBinaryEulerChangeIso D δ
    let z := standardBinaryScalarProjection K D
    let X₀ : Fin 2 → MvPolynomial (Fin 2) D := MvPolynomial.X
    (E ≫ c.hom ≫ z) ⁻¹ᵁ Proj.basicOpen Z (MvPolynomial.X (0 : Fin 2)) =
      E ⁻¹ᵁ Proj.basicOpen S (X₀ 1) ∧
    (E ≫ c.hom ≫ z) ⁻¹ᵁ Proj.basicOpen Z (MvPolynomial.X (1 : Fin 2)) =
      E ⁻¹ᵁ Proj.basicOpen S (X₀ 0 + MvPolynomial.C δ*X₀ 1) := by
  let S := MvPolynomial.homogeneousSubmodule (Fin 2) D
  let Z := MvPolynomial.homogeneousSubmodule (Fin 2) K
  let H := standardBinaryEulerChangeIso D δ
  let z := standardBinaryScalarProjection K D
  let X₀ : Fin 2 → MvPolynomial (Fin 2) D := MvPolynomial.X
  obtain ⟨h₀,h₁⟩ := standardBinaryEulerChangeIso_preimage D δ
  have h (i : Fin 2) : (E ≫ H.hom ≫ z) ⁻¹ᵁ Proj.basicOpen Z (MvPolynomial.X i) =
      E ⁻¹ᵁ (H.hom ⁻¹ᵁ Proj.basicOpen S (X₀ i)) := by
    refine (Scheme.Hom.comp_preimage _ _ _).trans ?_
    apply congrArg (fun V : (Proj S).Opens => E ⁻¹ᵁ V)
    exact (Scheme.Hom.comp_preimage _ _ _).trans
      (congrArg (fun V : (Proj S).Opens => H.hom ⁻¹ᵁ V) (standardBinaryScalarProjection_preimage_coordinate K D i))
  exact ⟨(h 0).trans (congrArg (fun V : (Proj S).Opens => E ⁻¹ᵁ V) h₀),
    (h 1).trans (congrArg (fun V : (Proj S).Opens => E ⁻¹ᵁ V) h₁)⟩

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev I (U : (Y K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U
private abbrev D (U : (Y K v).affineOpens) := OriginalCobleDVRSecondCentreAffineRing K v U
private abbrev j := originalCobleDVRSecondCenterAffineChart K v
private abbrev p := originalCobleDVRSecondGlobalWToGamma K v

private abbrev B := MvPolynomial.homogeneousSubmodule (Fin 2) K
private abbrev G (U : (Y K v).affineOpens) := MvPolynomial.homogeneousSubmodule (Fin 2) (D K v U)

theorem originalCobleDVRSecondW_localEulerProjection_coordinate_preimages
    (U : (Y K v).affineOpens) (t s : actualReesIndex (I K v U))
    (R : OriginalCobleDVRSecondWOrderedBinaryReadback K v U t s) (δ : D K v U) :
    let w := originalCobleDVRSecondW_localEulerProjection K v U t s R δ
    let X : Fin 2 → MvPolynomial (Fin 2) (D K v U) := MvPolynomial.X
    w ⁻¹ᵁ Proj.basicOpen (B K) (MvPolynomial.X (0 : Fin 2)) =
      R.E.hom ⁻¹ᵁ Proj.basicOpen (G K v U) (X 1) ∧
    w ⁻¹ᵁ Proj.basicOpen (B K) (MvPolynomial.X (1 : Fin 2)) =
      R.E.hom ⁻¹ᵁ Proj.basicOpen (G K v U) (X 0 + MvPolynomial.C δ*X 1) := by
  let _ : Algebra K (D K v U) := (originalCobleDVRSecondCentreActualKRing K v U).toAlgebra
  exact exact_local_euler_opens R.E.hom δ

end EPIPaperISexticProj.E0AlgebraicSpecialization
