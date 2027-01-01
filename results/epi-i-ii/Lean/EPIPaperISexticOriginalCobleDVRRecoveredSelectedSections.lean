import EPIPaperISexticOriginalCobleDVRRecoveredChartOverCoeff

/-! Sections on the original selected open. The equivalence is the pullback along the actual
Proj chart map into the same original first glued family, not a comparison to a chosen affine
model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "R" => PowerSeries K
local notation "J" => center (originalCobleDVRMarkedArc K v)
local notation "T" => reesAlgebra J
local notation "G" => reesAlgebra.grade J
local notation "Y" => originalCobleDVRFirstGlued K v
local notation "p" => originalCobleDVRFirstCoefficientProjection K v
local notation "j" => originalCobleDVRFirstLeft K v
local notation "B" d:arg => HomogeneousLocalization.Away G d
local notation "f" d:arg hd:arg => recoveredCobleDVRNativeSelectedChart K v d hd

theorem recoveredCobleDVRFirstLeft_openImmersion : IsOpenImmersion j :=
  MorphismProperty.of_isPullback (originalCobleDVRFirstLeft_cartesian K v)
    (originalCobleDVRPlaneParameterization_isOpenImmersion K)

attribute [local instance] recoveredCobleDVRFirstLeft_openImmersion

theorem recoveredCobleDVRNativeSelectedChart_openImmersion (d : T) (hd : d ∈ G 1) :
    IsOpenImmersion (f d hd) := by
  change IsOpenImmersion (Proj.awayι G d hd Nat.zero_lt_one ≫ j)
  exact IsOpenImmersion.comp _ _

attribute [local instance] recoveredCobleDVRNativeSelectedChart_openImmersion

theorem recoveredCobleDVRNativeSelectedChart_top_image (d : T) (hd : d ∈ G 1) :
    (f d hd) ''ᵁ (⊤ : (Spec (CommRingCat.of (B d))).Opens) =
      j ''ᵁ Proj.basicOpen G d := by
  calc
    _ = (f d hd).opensRange := Scheme.Hom.image_top_eq_opensRange _
    _ = j ''ᵁ (Proj.awayι G d hd Nat.zero_lt_one).opensRange :=
      Scheme.Hom.opensRange_comp (Proj.awayι G d hd Nat.zero_lt_one) j
    _ = _ := congrArg (fun V : (Proj G).Opens => j ''ᵁ V)
      (Proj.opensRange_awayι G d hd Nat.zero_lt_one)

theorem recoveredCobleDVRNativeSelectedChart_top_le (d : T) (hd : d ∈ G 1)
    (U : (Y).affineOpens) (hU : U.val = j ''ᵁ Proj.basicOpen G d) :
    ⊤ ≤ (f d hd) ⁻¹ᵁ U.val := by
  have hV := hU.trans (recoveredCobleDVRNativeSelectedChart_top_image K v d hd).symm
  rw [hV]
  exact (Scheme.Hom.preimage_image_eq (f d hd) ⊤).ge

private theorem recoveredAppLETopIsIso {X S : Scheme.{u}} (a : X ⟶ S) [IsOpenImmersion a]
    (V : S.Opens) (hV : V = a ''ᵁ (⊤ : X.Opens)) (h : ⊤ ≤ a ⁻¹ᵁ V) :
    IsIso (a.appLE V ⊤ h) := by
  subst V
  have he : (a.appIso (⊤ : X.Opens)).hom = a.appLE (a ''ᵁ ⊤) ⊤ h :=
    a.appIso_hom' ⊤
  exact Eq.mp (congrArg (fun k : Γ(S,a ''ᵁ (⊤ : X.Opens)) ⟶ Γ(X,⊤) => IsIso k) he)
    (a.appIso (⊤ : X.Opens)).isIso_hom

/-- Sections on the exact affine open picked as the image of the chart. -/
def recoveredCobleDVRNativeSelectedSectionsEquiv (d : T) (hd : d ∈ G 1)
    (U : (Y).affineOpens) (hU : U.val = j ''ᵁ Proj.basicOpen G d) :
    Γ(Y,U.val) ≃+* B d := by
  let h := recoveredCobleDVRNativeSelectedChart_top_le K v d hd U hU
  let a := (f d hd).appLE U.val ⊤ h
  let _ : IsIso a := recoveredAppLETopIsIso (f d hd) U.val
    (hU.trans (recoveredCobleDVRNativeSelectedChart_top_image K v d hd).symm) h
  exact (asIso a ≪≫ Scheme.ΓSpecIso (CommRingCat.of (B d))).commRingCatIsoToRingEquiv

/-- Ring coefficients on the same U are obtained from the actual structural
map of the first glued family and the standard Spec sections isomorphism. -/
def recoveredCobleDVRFirstSectionCoeff (U : (Y).affineOpens) : R →+* Γ(Y,U.val) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (p).appLE ⊤ U.val le_top).hom

theorem recoveredCobleDVRNativeSelectedSections_apply (d : T) (hd : d ∈ G 1)
    (U : (Y).affineOpens) (hU : U.val = j ''ᵁ Proj.basicOpen G d) (x : Γ(Y,U.val)) :
    recoveredCobleDVRNativeSelectedSectionsEquiv K v d hd U hU x =
      ((f d hd).appLE U.val ⊤
        (recoveredCobleDVRNativeSelectedChart_top_le K v d hd U hU) ≫
          (Scheme.ΓSpecIso (CommRingCat.of (B d))).hom).hom x := rfl

theorem recoveredCobleDVRNativeSelectedSections_coeff (d : T) (hd : d ∈ G 1)
    (U : (Y).affineOpens) (hU : U.val = j ''ᵁ Proj.basicOpen G d) (r : R) :
    recoveredCobleDVRNativeSelectedSectionsEquiv K v d hd U hU
      (recoveredCobleDVRFirstSectionCoeff K v U r) =
        recoveredCobleDVRNativeSelectedChartCoeff K v d r := by
  let e := Scheme.ΓSpecIso (CommRingCat.of R)
  let eB := Scheme.ΓSpecIso (CommRingCat.of (B d))
  have hpre : U.val ≤ (p) ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of R)).Opens) :=
    (show U.val ≤ (⊤ : (Y).Opens) from le_top).trans (p).preimage_top.symm.le
  let a := (p).appLE ⊤ U.val hpre
  let b := (f d hd).appLE U.val ⊤
    (recoveredCobleDVRNativeSelectedChart_top_le K v d hd U hU)
  let k := CommRingCat.ofHom (recoveredCobleDVRNativeSelectedChartCoeff K v d)
  have hab : a ≫ b = ((f d hd) ≫ p).appTop :=
    (Scheme.Hom.appLE_comp_appLE (f d hd) (p) ⊤ U.val ⊤ hpre
      (recoveredCobleDVRNativeSelectedChart_top_le K v d hd U hU)).trans
      (((f d hd) ≫ p).appLE_eq_app)
  have hMap : (e.inv ≫ a) ≫ (b ≫ eB.hom) = k := by
    calc
      _ = e.inv ≫ (a ≫ b) ≫ eB.hom := by simp only [Category.assoc]
      _ = e.inv ≫ (Spec.map k).appTop ≫ eB.hom := by
        rw [hab, recoveredCobleDVRNativeSelectedChart_over_coeff K v d hd]
      _ = _ := by rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [recoveredCobleDVRNativeSelectedSections_apply]
  exact congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of (B d) => g.hom r) hMap

end EPIPaperISexticProj.E0AlgebraicSpecialization
