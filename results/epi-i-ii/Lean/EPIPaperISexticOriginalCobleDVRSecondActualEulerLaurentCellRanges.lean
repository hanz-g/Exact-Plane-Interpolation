import EPIPaperISexticOriginalCobleDVRSecondActualEulerLaurentCells
import EPIPaperICobleStandardBinaryLaurentMapRanges

/-! The literal actual Laurent maps cover exactly the whole adjacent
canonical cell intersection in the original global W. Not just
inclusions of some smaller dense charts are obtained. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart LaurentPolynomial TopologicalSpace
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
private abbrev v := originalCobleDVRActualEulerCechArc K
private abbrev W := OriginalCobleDVRSecondGlobalExceptionalOverGamma K (v K)
private abbrev py := originalCobleDVRSecondActualEulerBaseProjection K
private abbrev pz := originalCobleDVRSecondActualEulerProjection K
private abbrev c (i j : Fin 2) := originalCobleDVRSecondActualEulerPolynomialCell K i j
private abbrev U (i : Fin 2) := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) K)
  (MvPolynomial.X i : MvPolynomial (Fin 2) K)
private abbrev M {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)
private abbrev yRing := M (Polynomial.C : K[X]→+*(K[X])[X])
private abbrev zRing := M (Polynomial.mapRingHom (Polynomial.C : K→+*K[X]))

private theorem own_cell_y_top (i j : Fin 2) :
    (c K i j)⁻¹ᵁ ((py K)⁻¹ᵁ U K i)=⊤ := by
  apply top_unique
  intro t _
  have h : c K i j t∈(c K i j).opensRange := Scheme.Hom.mem_opensRange.mpr ⟨t,rfl⟩
  have h' : c K i j t∈((py K)⁻¹ᵁ U K i)⊓((pz K)⁻¹ᵁ U K j) :=
    (congrArg (fun V : (W K).Opens => c K i j t∈V)
      (originalCobleDVRSecondActualEulerPolynomialCell_range K i j)).mp h
  exact (Scheme.Hom.mem_preimage (c K i j)).mpr h'.1

private theorem own_cell_z_top (i j : Fin 2) :
    (c K i j)⁻¹ᵁ ((pz K)⁻¹ᵁ U K j)=⊤ := by
  apply top_unique
  intro t _
  have h : c K i j t∈(c K i j).opensRange := Scheme.Hom.mem_opensRange.mpr ⟨t,rfl⟩
  have h' : c K i j t∈((py K)⁻¹ᵁ U K i)⊓((pz K)⁻¹ᵁ U K j) :=
    (congrArg (fun V : (W K).Opens => c K i j t∈V)
      (originalCobleDVRSecondActualEulerPolynomialCell_range K i j)).mp h
  exact (Scheme.Hom.mem_preimage (c K i j)).mpr h'.2

private theorem opposite_cell_y_preimage (i j : Fin 2) :
    (c K i j)⁻¹ᵁ ((py K)⁻¹ᵁ U K i.rev)=
      (yRing K)⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
  calc
    _ = (c K i j≫py K)⁻¹ᵁ U K i.rev := (Scheme.Hom.comp_preimage _ _ _).symm
    _ = (yRing K≫standardBinaryPolynomialChartArrow K i)⁻¹ᵁ U K i.rev :=
      congrArg (·⁻¹ᵁ U K i.rev) (originalCobleDVRSecondActualEulerPolynomialCell_y K i j)
    _ = (yRing K)⁻¹ᵁ ((standardBinaryPolynomialChartArrow K i)⁻¹ᵁ U K i.rev) :=
      Scheme.Hom.comp_preimage _ _ _
    _ = _ := congrArg ((yRing K)⁻¹ᵁ ·) (standardBinaryPolynomialChartArrow_preimage_rev K i)

private theorem opposite_cell_z_preimage (i j : Fin 2) :
    (c K i j)⁻¹ᵁ ((pz K)⁻¹ᵁ U K j.rev)=
      (zRing K)⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
  calc
    _ = (c K i j≫pz K)⁻¹ᵁ U K j.rev := (Scheme.Hom.comp_preimage _ _ _).symm
    _ = (zRing K≫standardBinaryPolynomialChartArrow K j)⁻¹ᵁ U K j.rev :=
      congrArg (·⁻¹ᵁ U K j.rev) (originalCobleDVRSecondActualEulerPolynomialCell_z K i j)
    _ = (zRing K)⁻¹ᵁ ((standardBinaryPolynomialChartArrow K j)⁻¹ᵁ U K j.rev) :=
      Scheme.Hom.comp_preimage _ _ _
    _ = _ := congrArg ((zRing K)⁻¹ᵁ ·) (standardBinaryPolynomialChartArrow_preimage_rev K j)

theorem originalCobleDVRSecondActualEulerHorizontalLaurentArrow_range (i j : Fin 2) :
    (originalCobleDVRSecondActualEulerHorizontalLaurentArrow K i j).opensRange =
      (c K i j).opensRange⊓(c K i.rev j).opensRange := by
  let m := M (standardBinaryProductHorizontalLaurentMap K false)
  let p := c K i j
  let p' := c K i.rev j
  let _ : IsOpenImmersion m := standardBinaryProductHorizontalLaurentMap_open K
  have h : p⁻¹ᵁ p'.opensRange=(yRing K)⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
    calc
      _ = p⁻¹ᵁ (((py K)⁻¹ᵁ U K i.rev)⊓((pz K)⁻¹ᵁ U K j)) :=
        congrArg (p⁻¹ᵁ ·) (originalCobleDVRSecondActualEulerPolynomialCell_range K i.rev j)
      _ = (p⁻¹ᵁ ((py K)⁻¹ᵁ U K i.rev))⊓(p⁻¹ᵁ ((pz K)⁻¹ᵁ U K j)) :=
        Scheme.Hom.preimage_inf p
      _ = ((yRing K)⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]))⊓⊤ :=
        congrArg₂ (·⊓·) (opposite_cell_y_preimage K i j) (own_cell_z_top K i j)
      _ = _ := inf_top_eq _
  change (m≫p).opensRange=p.opensRange⊓p'.opensRange
  exact (Scheme.Hom.opensRange_comp m p).trans
    ((congrArg (p ''ᵁ ·) ((standardBinaryProductHorizontalLaurentMap_range K).trans h.symm)).trans
      (p.image_preimage_eq_opensRange_inf p'.opensRange))

theorem originalCobleDVRSecondActualEulerVerticalLaurentArrow_range (i j : Fin 2) :
    (originalCobleDVRSecondActualEulerVerticalLaurentArrow K i j).opensRange =
      (c K i j).opensRange⊓(c K i j.rev).opensRange := by
  let m := M (standardBinaryProductVerticalLaurentMap K false)
  let p := c K i j
  let p' := c K i j.rev
  let _ : IsOpenImmersion m := standardBinaryProductVerticalLaurentMap_open K
  have h : p⁻¹ᵁ p'.opensRange=(zRing K)⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X]) := by
    calc
      _ = p⁻¹ᵁ (((py K)⁻¹ᵁ U K i)⊓((pz K)⁻¹ᵁ U K j.rev)) :=
        congrArg (p⁻¹ᵁ ·) (originalCobleDVRSecondActualEulerPolynomialCell_range K i j.rev)
      _ = (p⁻¹ᵁ ((py K)⁻¹ᵁ U K i))⊓(p⁻¹ᵁ ((pz K)⁻¹ᵁ U K j.rev)) :=
        Scheme.Hom.preimage_inf p
      _ = ⊤⊓((zRing K)⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : K[X])) :=
        congrArg₂ (·⊓·) (own_cell_y_top K i j) (opposite_cell_z_preimage K i j)
      _ = _ := top_inf_eq _
  change (m≫p).opensRange=p.opensRange⊓p'.opensRange
  exact (Scheme.Hom.opensRange_comp m p).trans
    ((congrArg (p ''ᵁ ·) ((standardBinaryProductVerticalLaurentMap_range K).trans h.symm)).trans
      (p.image_preimage_eq_opensRange_inf p'.opensRange))

end EPIPaperISexticProj.E0AlgebraicSpecialization
