import EPIPaperIScalarReadMaps

/-! The first vector is fixed, and the diagonal of the second transition is exactly that of the quotient line. -/
namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf LineBundleClass)
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {V W T D : X.Modules} {U O : X.Opens} {m : ℕ}
variable {M L P : InvertibleSheaf X}

open EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open EPI.Elliptic.Scalar (pair pair_change pair_smul pair_add map_pair)
variable {j : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}
variable {C A : Chart j q L.obj}


theorem Chart.first_fixed (f : A.domain ⟶ C.domain) :
    shrink V f (C.pair false) = A.pair false :=
  (first_unit (C:=C) f).trans A.good.includes

theorem Chart.false_zero (s : j ≫ q = 0) (C : Chart j q L.obj) :
    ((sectionsFunctor C.domain).map q) (C.pair false) = 0 := by
  rw [← C.good.includes]
  change (j ≫ q).app C.domain (unitFrame C.domain).section₀ = _
  rw [s]
  rfl

theorem Chart.upper_transition (s : j ≫ q = 0) {d b : Γ(X,A.domain)}
    {f : A.domain ⟶ C.domain}
    (r : shrink V f (C.pair true) = d • A.pair true + b • A.pair false) :
    C.upper.transition A.upper f d := by
  change M.obj.presheaf.map f.op C.upper.section₀ = d • A.upper.section₀
  rw [← C.upper_eq]
  refine (Hom.naturality_apply q f (C.pair true)).symm.trans ?_
  let H := ((sectionsFunctor A.domain).map q).hom
  change H (shrink V f (C.pair true)) = _
  rw [r,map_add,H.map_smul,H.map_smul,show H (A.pair false) = 0 from A.false_zero s,
    smul_zero,add_zero]
  exact congrArg (d • ·) A.upper_eq

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
