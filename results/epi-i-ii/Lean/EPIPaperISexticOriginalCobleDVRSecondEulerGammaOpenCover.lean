import EPIPaperISexticOriginalCobleDVRSecondPhysicalAxisChosen
import EPIPaperISexticOriginalCobleGammaConormalAChartRange

/-! The actual Γ cover by its genuine A chart and physical first-family
Euler axis pair neighborhoods. Every right index retains precisely the
pair and scaling units used to construct its actual local projection. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CobleSecondBlowupChart HomogeneousLocalization
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra originalCobleGammaConormalAChart_isOpenImmersion
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev G := OriginalCobleActualStrictTransform K
private abbrev a := originalCobleGammaConormalAChart K
private abbrev e := (originalCobleStrictTransformIsoSource K).hom

abbrev OriginalCobleDVRSecondEulerGammaCoverIndex :=
  Unit ⊕ (Σ b : Bool, OriginalCobleDVRSecondPhysicalAxisChosenData K v b)

def originalCobleDVRSecondEulerGammaCoverObj :
    OriginalCobleDVRSecondEulerGammaCoverIndex K v → Scheme.{u}
  | Sum.inl _ => Spec (CommRingCat.of (SrcA K))
  | Sum.inr T => Spec (CommRingCat.of (OriginalCobleDVRSecondCentreAffineRing K v T.2.r.U))

def originalCobleDVRSecondEulerGammaCoverArrow (i : OriginalCobleDVRSecondEulerGammaCoverIndex K v) :
    originalCobleDVRSecondEulerGammaCoverObj K v i ⟶ G K :=
  match i with
  | Sum.inl _ => a K
  | Sum.inr T => originalCobleDVRSecondCenterAffineChart K v T.2.r.U

theorem originalCobleDVRSecondEulerGammaCoverArrow_open
    (i : OriginalCobleDVRSecondEulerGammaCoverIndex K v) :
    IsOpenImmersion (originalCobleDVRSecondEulerGammaCoverArrow K v i) := by
  cases i with
  | inl u =>
    change IsOpenImmersion (a K)
    exact originalCobleGammaConormalAChart_isOpenImmersion K
  | inr T =>
    change IsOpenImmersion (originalCobleDVRSecondCenterAffineChart K v T.2.r.U)
    exact originalCobleDVRSecondCenterAffineChart_isOpenImmersion K v T.2.r.U

private theorem actual_binary_point_on_axis (x : G K) :
    ∃ b : Bool, x∈(e K) ⁻¹ᵁ Proj.basicOpen (grade K) (MvPolynomial.X (if b then 0 else 1 : Fin 2)) := by
  obtain ⟨i,y,hy⟩ := (standardBinaryCover K).openCover.exists_eq (e K x)
  change Fin 2 at i
  have hs : standardBinaryChartArrow K i y=e K x := (congrArg (fun f => f y)
    (standardBinaryCover_cover K i)).symm.trans hy
  have h : e K x∈(standardBinaryChartArrow K i).opensRange := Scheme.Hom.mem_opensRange.mpr ⟨y,hs⟩
  have hr : (standardBinaryChartArrow K i).opensRange=Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K) :=
    Proj.opensRange_awayι (grade K) (MvPolynomial.X i : Poly K) (standardBinaryVar_mem K i) (by decide : 0<1)
  have hx : x∈(e K) ⁻¹ᵁ Proj.basicOpen (grade K) (MvPolynomial.X i : Poly K) :=
    (Scheme.Hom.mem_preimage (e K)).mpr ((congrArg (fun V => e K x∈V) hr).mp h)
  fin_cases i
  · exact ⟨true,hx⟩
  · exact ⟨false,hx⟩

theorem originalCobleDVRSecondEulerGammaCoverArrow_covers (x : G K) :
    ∃ i : OriginalCobleDVRSecondEulerGammaCoverIndex K v,
      x∈Set.range (originalCobleDVRSecondEulerGammaCoverArrow K v i) := by
  by_cases hA : x∈(a K).opensRange
  · have hr : x∈Set.range (a K) := Scheme.Hom.mem_opensRange.mp hA
    exact ⟨Sum.inl (),hr⟩
  · have hn : x∉(e K) ⁻¹ᵁ Proj.basicOpen (grade K) (formA K) :=
      (congrArg (fun V => x∉V) (originalCobleGammaConormalAChart_range_binary K)).mp hA
    obtain ⟨b,hb⟩ := actual_binary_point_on_axis K x
    obtain ⟨T,ht⟩ := originalCobleDVRSecondPhysicalAxisChosenData_exists K v b x hb hn
    refine ⟨Sum.inr ⟨b,T⟩,?_⟩
    change x∈Set.range (originalCobleDVRSecondCenterAffineChart K v T.r.U)
    exact (congrArg (fun U : Set (G K) => x∈U)
      (originalCobleDVRSecondCenterAffineChart_range K v T.r.U)).mpr ht

def originalCobleDVRSecondEulerGammaOpenCover : (G K).OpenCover where
  I₀ := OriginalCobleDVRSecondEulerGammaCoverIndex K v
  X := originalCobleDVRSecondEulerGammaCoverObj K v
  f := originalCobleDVRSecondEulerGammaCoverArrow K v
  mem₀ := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨originalCobleDVRSecondEulerGammaCoverArrow_covers K v,
      originalCobleDVRSecondEulerGammaCoverArrow_open K v⟩

end EPIPaperISexticProj.E0AlgebraicSpecialization
