import TauCeti.AlgebraicGeometry.IdealSheaf.Locality

namespace BiranII.SecondCutMarkedVerticalIdealZero
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem marked_vertical_ideal_zero_along_same_parameter_cut_open
    {S F X : Scheme.{u}} (fCut : F ⟶ X) (U : X.Opens)
    (J : X.IdealSheafData) (j : S ⟶ F) (jU : S ⟶ U.toScheme)
    (hj : j ≫ fCut = jU ≫ U.ι)
    (hU : fCut.ker.comap U.ι = J.comap U.ι) :
    (J.comap fCut).comap j = ⊥ := by
  calc
    (J.comap fCut).comap j = J.comap (j ≫ fCut) :=
      (Scheme.IdealSheafData.comap_comp J j fCut).symm
    _ = J.comap (jU ≫ U.ι) := congrArg (J.comap ·) hj
    _ = (J.comap U.ι).comap jU := Scheme.IdealSheafData.comap_comp J jU U.ι
    _ = (fCut.ker.comap U.ι).comap jU :=
      congrArg (fun I : U.toScheme.IdealSheafData => I.comap jU) hU.symm
    _ = fCut.ker.comap (j ≫ fCut) :=
      (Scheme.IdealSheafData.comap_comp fCut.ker jU U.ι).symm.trans
        (congrArg (fCut.ker.comap ·) hj.symm)
    _ = ⊥ := (Scheme.IdealSheafData.comap_comp fCut.ker j fCut).trans
      ((congrArg (fun I : F.IdealSheafData => I.comap j) fCut.comap_ker_self).trans
        (Scheme.IdealSheafData.comap_bot j))

end
end BiranII.SecondCutMarkedVerticalIdealZero
