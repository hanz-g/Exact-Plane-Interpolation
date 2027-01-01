import EPIPaperISexticOriginalCoblePlaneSexticIdealSheafCharts

/-! Move the actual ideal comparison from its Spec presentation to the
actual standard open, using the true basicOpenIsoSpec and the true
awayToSection coefficient. Every affine subopen therefore sees the
restriction of that same coefficient as its principal generator. -/
noncomputable section
namespace EPIPaperISexticProj

open HomogeneousLocalization AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev originalCobleSexticBasicOpen (i : Fin 3) : (Proj (planeGrade K)).Opens :=
  Proj.basicOpen (planeGrade K) (planeY K i)

abbrev OriginalCobleSexticBasicOpenScheme (i : Fin 3) :=
  Scheme.Opens.toScheme (X := Proj (planeGrade K)) (originalCobleSexticBasicOpen K i)

def originalCobleSexticBasicOpenEquation (i : Fin 3) :
    Γ(OriginalCobleSexticBasicOpenScheme K i, ⊤) :=
  (originalCobleSexticBasicOpen K i).topIso.inv
    (Proj.awayToSection (planeGrade K) (planeY K i) (originalCoblePlaneChartSextic K i))

private theorem explicit_singleton_image {A B : Type u} (r : A → B) (x : A) :
    Set.image r (Set.singleton x) = Set.singleton (r x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z = x at hz
    subst z
    rfl
  · intro hy
    change y = r x at hy
    exact ⟨x,rfl,hy.symm⟩

omit [CharZero K] in
private theorem basicOpenIsoSpec_read_F (i : Fin 3) :
    (Proj.basicOpenIsoSpec (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one).hom.appTop
      (originalCoblePlaneChartSexticGlobal K i) =
      originalCobleSexticBasicOpenEquation K i := by
  let U := originalCobleSexticBasicOpen K i
  let R := CommRingCat.of (PlaneChart K i)
  let z := originalCoblePlaneChartSextic K i
  let g := (Scheme.ΓSpecIso R).inv
  let c := Proj.awayToSection (planeGrade K) (planeY K i)
  let e := Proj.basicOpenIsoSpec (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one
  have hApp : e.hom.appTop = (Scheme.ΓSpecIso R).hom ≫ c ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top (planeGrade K) (planeY K i)
  have hInv : (Scheme.ΓSpecIso R).hom (g z) = z :=
    (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.apply_symm_apply z
  calc
    _ = ((Scheme.ΓSpecIso R).hom ≫ c ≫ U.topIso.inv) (g z) :=
      congrArg (fun k : Γ(Spec R, ⊤) ⟶ Γ(U.toScheme, ⊤) => k (g z)) hApp
    _ = U.topIso.inv (c ((Scheme.ΓSpecIso R).hom (g z))) := rfl
    _ = _ := congrArg (fun b : PlaneChart K i => U.topIso.inv (c b)) hInv

theorem originalCobleSexticIdealOnBasicOpen (i : Fin 3) :
    (literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleSexticBasicOpen K i).ι =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.singleton (originalCobleSexticBasicOpenEquation K i))) := by
  let U := originalCobleSexticBasicOpen K i
  let J := (literalSexticOriginalQuotientToPlane K).ker
  let e := Proj.basicOpenIsoSpec (planeGrade K) (planeY K i) (planeY_grade K i) Nat.zero_lt_one
  let j := originalCoblePlaneChartSpecInclusion K i
  have hJ : e.hom ≫ j = U.ι := by
    change e.hom ≫ e.inv ≫ U.ι = U.ι
    rw [Iso.hom_inv_id_assoc]
  calc
    J.comap U.ι = J.comap (e.hom ≫ j) := congrArg J.comap hJ.symm
    _ = (J.comap j).comap e.hom := Scheme.IdealSheafData.comap_comp J e.hom j
    _ = (Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.singleton (originalCoblePlaneChartSexticGlobal K i)))).comap e.hom :=
      congrArg (fun L => L.comap e.hom) (originalCoblePlaneSexticIdealOnSpecChart K i)
    _ = _ := by
      rw [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span]
      let r := e.hom.appTop.hom
      let z := originalCoblePlaneChartSexticGlobal K i
      have hImage := explicit_singleton_image (fun x => r x) z
      have b : Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.image (fun x => r x) (Set.singleton z))) =
          Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.singleton (r z))) :=
        congrArg (fun S : Set Γ(U.toScheme, ⊤) =>
          Scheme.IdealSheafData.ofIdealTop (Ideal.span S)) hImage
      exact b.trans (congrArg (fun x : Γ(U.toScheme, ⊤) =>
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.singleton x)))
        (basicOpenIsoSpec_read_F K i))

theorem originalCobleSexticIdealOnBasicOpen_affine (i : Fin 3)
    (V : (OriginalCobleSexticBasicOpenScheme K i).affineOpens) :
    ((literalSexticOriginalQuotientToPlane K).ker.comap (originalCobleSexticBasicOpen K i).ι).ideal V =
      Ideal.span (Set.singleton (((OriginalCobleSexticBasicOpenScheme K i).presheaf.map
        (homOfLE (show V.val ≤ ⊤ from le_top)).op).hom (originalCobleSexticBasicOpenEquation K i))) := by
  rw [originalCobleSexticIdealOnBasicOpen K i, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span]
  let U := OriginalCobleSexticBasicOpenScheme K i
  let r := (U.presheaf.map (homOfLE (show V.val ≤ ⊤ from le_top)).op).hom
  let z := originalCobleSexticBasicOpenEquation K i
  exact congrArg (fun S : Set Γ(U,V.val) => Ideal.span S)
    (explicit_singleton_image (fun x => r x) z)

end EPIPaperISexticProj
