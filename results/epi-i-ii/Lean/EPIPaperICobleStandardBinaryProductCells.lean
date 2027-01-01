import EPIPaperICobleStandardBinaryPolynomialProduct

/-! Actual nested pullback of the two standard coordinate opens of
a binary product square. The domain is literally Spec(K[X][X]),
with the two different polynomial variable injections. -/
noncomputable section
namespace EPIPaperI.CobleSecondBlowupChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Polynomial
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [CommRing K]
variable {W : Scheme.{u}} (py pz : W ⟶ standardBinaryProj K)
variable (h : IsPullback py pz (standardBinaryProjection K) (standardBinaryProjection K))
private abbrev C (i : Fin 2) := standardBinaryPolynomialChartArrow K i
private abbrev Y (i : Fin 2) := pullback py (C K i)
private abbrev y₀ (i : Fin 2) := pullback.fst py (C K i)
private abbrev y₁ (i : Fin 2) := pullback.snd py (C K i)
private abbrev Z (i j : Fin 2) := pullback (y₀ K py i≫pz) (C K j)
private abbrev z₀ (i j : Fin 2) := pullback.fst (y₀ K py i≫pz) (C K j)
private abbrev z₁ (i j : Fin 2) := pullback.snd (y₀ K py i≫pz) (C K j)
private abbrev s := Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* K[X]))
private abbrev sy := Spec.map (CommRingCat.ofHom (Polynomial.C : K[X] →+* (K[X])[X]))
private abbrev sz := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Polynomial.C : K →+* K[X])))

include h in
theorem standardBinaryProductCell_nested_cartesian (i j : Fin 2) :
    IsPullback (z₀ K py pz i j≫y₁ K py i) (z₁ K py pz i j) (s K) (s K) := by
  have H₀ : IsPullback (y₀ K py i≫pz) (y₁ K py i)
      (standardBinaryProjection K) (C K i≫standardBinaryProjection K) :=
    (IsPullback.of_hasPullback py (C K i)).paste_horiz h.flip
  have H₁ : IsPullback (z₀ K py pz i j≫y₁ K py i) (z₁ K py pz i j)
      (C K i≫standardBinaryProjection K) (C K j≫standardBinaryProjection K) :=
    (IsPullback.of_hasPullback (y₀ K py i≫pz) (C K j)).paste_horiz H₀.flip
  exact (congrArg₂ (fun q r => IsPullback (z₀ K py pz i j≫y₁ K py i) (z₁ K py pz i j) q r)
    (standardBinaryPolynomialChartArrow_over K i) (standardBinaryPolynomialChartArrow_over K j)).mp H₁

def standardBinaryProductCellIso (i j : Fin 2) :
    Spec (CommRingCat.of ((K[X])[X])) ≅ Z K py pz i j :=
  (standardBinaryPolynomialProduct_cartesian K).isoPullback ≪≫
    (standardBinaryProductCell_nested_cartesian K py pz h i j).isoPullback.symm

def standardBinaryProductCellArrow (i j : Fin 2) :
    Spec (CommRingCat.of ((K[X])[X])) ⟶ W :=
  (standardBinaryProductCellIso K py pz h i j).hom≫z₀ K py pz i j≫y₀ K py i

instance standardBinaryProductCellArrow_open (i j : Fin 2) :
    IsOpenImmersion (standardBinaryProductCellArrow K py pz h i j) := by
  let _ : IsOpenImmersion (y₀ K py i) := inferInstance
  let _ : IsOpenImmersion (z₀ K py pz i j) := inferInstance
  let _ : IsOpenImmersion (z₀ K py pz i j≫y₀ K py i) := IsOpenImmersion.comp _ _
  change IsOpenImmersion ((standardBinaryProductCellIso K py pz h i j).hom≫z₀ K py pz i j≫y₀ K py i)
  exact IsOpenImmersion.comp _ _

private theorem standardBinaryProductCellIso_y (i j : Fin 2) :
    (standardBinaryProductCellIso K py pz h i j).hom≫z₀ K py pz i j≫y₁ K py i=sy K := by
  let E := (standardBinaryPolynomialProduct_cartesian K).isoPullback
  let F := (standardBinaryProductCell_nested_cartesian K py pz h i j).isoPullback
  have H : F.inv≫(z₀ K py pz i j≫y₁ K py i)=pullback.fst (s K) (s K) :=
    (standardBinaryProductCell_nested_cartesian K py pz h i j).isoPullback_inv_fst
  change (E.hom≫F.inv)≫z₀ K py pz i j≫y₁ K py i=_
  exact (Category.assoc _ _ _).trans ((congrArg (E.hom≫·) H).trans
    (standardBinaryPolynomialProduct_cartesian K).isoPullback_hom_fst)

private theorem standardBinaryProductCellIso_z (i j : Fin 2) :
    (standardBinaryProductCellIso K py pz h i j).hom≫z₁ K py pz i j=sz K := by
  let E := (standardBinaryPolynomialProduct_cartesian K).isoPullback
  let F := (standardBinaryProductCell_nested_cartesian K py pz h i j).isoPullback
  have H : F.inv≫z₁ K py pz i j=pullback.snd (s K) (s K) :=
    (standardBinaryProductCell_nested_cartesian K py pz h i j).isoPullback_inv_snd
  change (E.hom≫F.inv)≫z₁ K py pz i j=_
  exact (Category.assoc _ _ _).trans ((congrArg (E.hom≫·) H).trans
    (standardBinaryPolynomialProduct_cartesian K).isoPullback_hom_snd)

theorem standardBinaryProductCellArrow_y (i j : Fin 2) :
    standardBinaryProductCellArrow K py pz h i j≫py=sy K≫C K i := by
  let E := (standardBinaryProductCellIso K py pz h i j).hom
  change (E≫z₀ K py pz i j≫y₀ K py i)≫py=_
  calc
    _ = E≫z₀ K py pz i j≫(y₀ K py i≫py) := by simp only [Category.assoc]
    _ = E≫z₀ K py pz i j≫(y₁ K py i≫C K i) :=
      congrArg (fun f => E≫z₀ K py pz i j≫f) (pullback.condition (f := py) (g := C K i))
    _ = (E≫z₀ K py pz i j≫y₁ K py i)≫C K i := by simp only [Category.assoc]
    _ = _ := congrArg (·≫C K i) (standardBinaryProductCellIso_y K py pz h i j)

theorem standardBinaryProductCellArrow_z (i j : Fin 2) :
    standardBinaryProductCellArrow K py pz h i j≫pz=sz K≫C K j := by
  let E := (standardBinaryProductCellIso K py pz h i j).hom
  change (E≫z₀ K py pz i j≫y₀ K py i)≫pz=_
  calc
    _ = E≫(z₀ K py pz i j≫(y₀ K py i≫pz)) := by simp only [Category.assoc]
    _ = E≫z₁ K py pz i j≫C K j :=
      congrArg (E≫·) (pullback.condition (f := y₀ K py i≫pz) (g := C K j))
    _ = (E≫z₁ K py pz i j)≫C K j := (Category.assoc _ _ _).symm
    _ = _ := congrArg (·≫C K j) (standardBinaryProductCellIso_z K py pz h i j)

end EPIPaperI.CobleSecondBlowupChart
