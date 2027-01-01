import EPIPaperISexticOriginalCoblePlaneSexticPowerFrame
import EPIActualNativeFrameCoefficient

/-! The literal native F^q module arrow on one true original plane chart.
The categorical manipulation uses opaque, variable-level frame data. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenModuleFrame EPI.ActualNativeFrameCoefficient
open scoped AlgebraicGeometry

namespace EPIPaperISexticProj
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K]

abbrev originalCobleSexticPowerFrameOpen (i : Fin 3) := Proj.basicOpen (planeGrade K) (planeY K i)

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
private abbrev T (n : ℤ) := Proj.twistingSheaf (planeGrade K) n
private abbrev U := originalCobleSexticPowerFrameOpen K

def originalCobleSexticPowerTwistFrame (n : ℤ) (i : Fin 3) :
    O (U K i).toScheme ≅ (T K n).restrict (U K i).ι :=
  Proj.twistingSheaf.epiThinChartIso (𝒜 := planeGrade K) n (planeY K i) (planeY_grade K i)

private abbrev basis (n : ℤ) (i : Fin 3) : Γ(T K n,U K i) :=
  Proj.twistingSheaf.epiThinChartGenerator n (planeY K i) (planeY_grade K i) (U K i) le_rfl

theorem originalCobleSexticPowerTwistFrame_hom (n : ℤ) (i : Fin 3) :
    (originalCobleSexticPowerTwistFrame K n i).hom = frameHom (T K n) (U K i) (basis K n i) :=
  rfl

private theorem frame_iso_hom_read {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    (V : X.Opens) (a : Γ(X,V)) (s : Γ(M,V)) (t : Γ(N,V))
    (e : O V.toScheme ≅ M.restrict V.ι) (f : O V.toScheme ≅ N.restrict V.ι)
    (he : e.hom = frameHom M V s) (hf : f.hom = frameHom N V t) (hg : g.app V s = a • t) :
    e.hom ≫ (restrictFunctor V.ι).map g =
      (O V.toScheme).globalSectionsSmul (V.topIso.inv a) ≫ f.hom := by
  let r := (restrictFunctor V.ι).map g
  let c := (O V.toScheme).globalSectionsSmul (V.topIso.inv a)
  exact (congrArg (fun h => h ≫ r) he).trans
    ((frameHom_comp_native_restrict_map g V s).trans
      ((congrArg (frameHom N V) hg).trans
        ((frameHom_scalar_coefficient N V t a).trans (congrArg (fun h => c ≫ h) hf.symm))))

theorem originalCoblePlaneSexticPowerMul_native_framed (q e : ℕ) (i : Fin 3) :
    (originalCobleSexticPowerTwistFrame K (e : ℤ) i).hom ≫
        (restrictFunctor (U K i).ι).map (originalCoblePlaneSexticPowerMul K q (e : ℤ)) =
      (O (U K i).toScheme).globalSectionsSmul
          ((U K i).topIso.inv (originalCoblePlaneSexticPowerChartCoefficient K q i)) ≫
        (originalCobleSexticPowerTwistFrame K ((e : ℤ) + ((6*q : ℕ) : ℤ)) i).hom :=
  frame_iso_hom_read (originalCoblePlaneSexticPowerMul K q (e : ℤ)) (U K i)
    (originalCoblePlaneSexticPowerChartCoefficient K q i) _ _ _ _
    (originalCobleSexticPowerTwistFrame_hom K (e : ℤ) i)
    (originalCobleSexticPowerTwistFrame_hom K ((e : ℤ) + ((6*q : ℕ) : ℤ)) i)
    (originalCoblePlaneSexticPowerMul_on_standard_frame K q e i)

end EPIPaperISexticProj
