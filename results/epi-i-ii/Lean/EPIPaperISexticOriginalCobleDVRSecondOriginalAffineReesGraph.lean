import EPIPaperISexticOriginalCobleDVRSecondCenterAffinePair
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Cover.Directed

/-! The real base graph for the second relative Rees construction.
The index category is all affine opens of the actual original glued
first scheme; the local Proj uses the same original schematic Γ
ideal. Affine restrictions give the canonical flat ring maps and
extend each power of this very ideal. No glued second scheme yet. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII Opposite
open scoped AlgebraicGeometry

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev first := originalCobleDVRFirstGlued K v
private abbrev centreIdeal := originalCobleDVRSecondCenter K v

abbrev originalCobleDVRSecondAffineOpenCover : (first K v).OpenCover :=
  (first K v).directedAffineCover

abbrev OriginalCobleDVRSecondNativeAffineRees (U : (first K v).affineOpens) : Scheme.{u} :=
  Proj (reesAlgebra.grade ((centreIdeal K v).ideal U))

abbrev originalCobleDVRSecondNativeAffineReesToOpen (U : (first K v).affineOpens) :
    OriginalCobleDVRSecondNativeAffineRees K v U ⟶ U.val.toScheme :=
  reesProjToBaseSpec ((centreIdeal K v).ideal U) ≫ U.property.isoSpec.inv

theorem originalCobleDVRSecondNativeAffineRees_over_first (U : (first K v).affineOpens) :
    originalCobleDVRSecondNativeAffineReesToOpen K v U ≫ U.val.ι =
      reesProjToBaseSpec ((centreIdeal K v).ideal U) ≫ U.property.fromSpec :=
  (Category.assoc _ _ _).trans
    (congrArg (fun f => reesProjToBaseSpec ((centreIdeal K v).ideal U) ≫ f) U.property.isoSpec_inv_ι)

abbrev originalCobleDVRSecondAffineRestriction {U V : (first K v).affineOpens} (h : V ≤ U) :
    Γ(first K v,U.val) ⟶ Γ(first K v,V.val) :=
  (first K v).presheaf.map (homOfLE h).op

/-- The ring restriction is over the same geometric inclusion in the
actual directed cover. -/
theorem originalCobleDVRSecondAffineRestriction_over_open {U V : (first K v).affineOpens}
    (h : V ≤ U) :
    Spec.map (originalCobleDVRSecondAffineRestriction K v h) ≫ U.property.isoSpec.inv =
      V.property.isoSpec.inv ≫ (first K v).homOfLE h := by
  let f := Spec.map (originalCobleDVRSecondAffineRestriction K v h)
  let j := (first K v).homOfLE h
  have h₀ : f ≫ U.property.fromSpec = V.property.fromSpec :=
    U.property.map_fromSpec V.property (homOfLE (show V.val ≤ U.val from h)).op
  have h₁ : (f ≫ U.property.isoSpec.inv) ≫ U.val.ι = f ≫ U.property.fromSpec :=
    (Category.assoc _ _ _).trans (congrArg (fun g => f ≫ g) U.property.isoSpec_inv_ι)
  have hj : j ≫ U.val.ι = V.val.ι := Scheme.homOfLE_ι (first K v) h
  have h₂ : (V.property.isoSpec.inv ≫ j) ≫ U.val.ι = V.property.fromSpec :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun g => V.property.isoSpec.inv ≫ g) hj).trans V.property.isoSpec_inv_ι)
  exact (cancel_mono U.val.ι).mp (h₁.trans (h₀.trans h₂.symm))

theorem originalCobleDVRSecondAffineRestriction_flat {U V : (first K v).affineOpens} (h : V ≤ U) :
    (originalCobleDVRSecondAffineRestriction K v h).hom.Flat :=
  (𝟙 (first K v) : first K v ⟶ first K v).flat_appLE U.property V.property h

/-- Exactly the powers forming the second graded Rees algebra transport
along the very ring map in the geometric square. -/
theorem originalCobleDVRSecondCentrePowers_restriction {U V : (first K v).affineOpens}
    (h : V ≤ U) (n : ℕ) :
    (((centreIdeal K v).ideal U) ^ n).map (originalCobleDVRSecondAffineRestriction K v h).hom =
      ((centreIdeal K v).ideal V) ^ n := by
  let φ := (originalCobleDVRSecondAffineRestriction K v h).hom
  let I := centreIdeal K v
  have h₁ : (I.ideal U ^ n).map φ = (I.ideal U).map φ ^ n := Ideal.map_pow φ (I.ideal U) n
  have h₂ : (I.ideal U).map φ = I.ideal V := I.map_ideal h
  exact h₁.trans (congrArg (fun L : Ideal Γ(first K v,V.val) => L ^ n) h₂)

end EPIPaperISexticProj.E0AlgebraicSpecialization
