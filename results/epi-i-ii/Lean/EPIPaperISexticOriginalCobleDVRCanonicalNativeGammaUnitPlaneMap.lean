import EPIPaperISexticOriginalCobleDVRCanonicalEulerUnitCutSectionsArrow

/-! The actual canonical Gamma_A unit cut projects to the original
relative plane via the original native beta, localization and the
specified affine sections isomorphism. This is equality of morphisms,
not only containment in X0. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIOneMarkedRees HomogeneousLocalization BiranII
open EPIPaperI.CriticalActualRelativeTenMarkCenter (center Plane)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev J := center (originalCobleDVRMarkedArc K v)
private abbrev d (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator K v t 1
private abbrev hd (t : actualReesIndex (J K v)) := originalCobleDVRSelectedReesDenominator_degree K v t 1
private abbrev B (t : actualReesIndex (J K v)) := Away (reesAlgebra.grade (J K v)) (d K v t)
private abbrev β (t : actualReesIndex (J K v)) := originalCobleDVRReesAwayCoeff K v (d K v t)
private abbrev Y := originalCobleDVRFirstGlued K v
private abbrev U (t : actualReesIndex (J K v)) (f : B K v t) :=
  originalCobleDVRCanonicalNativeGammaUnitAffineOpen K v t f
private abbrev E (t : actualReesIndex (J K v)) (f : B K v t) :=
  originalCobleDVRCanonicalNativeGammaUnitSections K v t f

def originalCobleDVRCanonicalNativeGammaUnitPlaneCoeff
    (t : actualReesIndex (J K v)) (f : B K v t) : Plane K →+* Γ(Y K v,(U K v t f).val) :=
  ((E K v t f).hom.hom).comp ((algebraMap (B K v t) (Localization.Away f)).comp (β K v t))

private theorem canonical_native_true_plane (t : actualReesIndex (J K v)) :
    recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t) ≫
      originalCobleDVRFirstProjection K v =
    Spec.map (CommRingCat.ofHom (β K v t)) ≫ originalCobleDVRPlaneParameterization K := by
  let G := reesAlgebra.grade (J K v)
  let a := Proj.awayι G (d K v t) (hd K v t) Nat.zero_lt_one
  let j := originalCobleDVRFirstLeft K v
  let π := originalCobleDVRFirstProjection K v
  let b := originalCobleDVRLeftProjection K v
  let z := originalCobleDVRPlaneParameterization K
  have h0 : (reesAlgebra.gradeZeroEquiv (J K v)).toRingHom = algebraMap (Plane K) (G 0) :=
    RingHom.ext (reesAlgebra.gradeZeroEquiv_apply (J K v))
  have hB : b = Proj.toSpecCoeff (R := Plane K) G := by
    change Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (reesAlgebra.gradeZeroEquiv (J K v)).toRingHom) =
      Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap (Plane K) (G 0)))
    rw [h0]
  have hA : a ≫ b = Spec.map (CommRingCat.ofHom (β K v t)) :=
    (congrArg (fun k => a ≫ k) hB).trans (Proj.awayι_toSpecCoeff G (hd K v t) Nat.zero_lt_one)
  change (a ≫ j) ≫ π = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => a ≫ f) (originalCobleDVRFirstLeft_cartesian K v).w.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ z) hA)))

theorem originalCobleDVRCanonicalNativeGammaUnitOpen_over_plane
    (t : actualReesIndex (J K v)) (f : B K v t) :
    (U K v t f).property.fromSpec ≫ originalCobleDVRFirstProjection K v =
      Spec.map (CommRingCat.ofHom (originalCobleDVRCanonicalNativeGammaUnitPlaneCoeff K v t f)) ≫
        originalCobleDVRPlaneParameterization K := by
  let U₀ := U K v t f
  let E₀ := E K v t f
  let l := CommRingCat.ofHom (algebraMap (B K v t) (Localization.Away f))
  let b := CommRingCat.ofHom (β K v t)
  let a := recoveredCobleDVRNativeSelectedChart K v (d K v t) (hd K v t)
  let k := originalCobleDVRCanonicalNativeGammaUnitOpenArrow K v t f
  let π := originalCobleDVRFirstProjection K v
  let p := originalCobleDVRPlaneParameterization K
  have hk : k ≫ π = Spec.map (b ≫ l) ≫ p :=
    (Category.assoc (Spec.map l) a π).trans
      ((congrArg (fun z => Spec.map l ≫ z) (canonical_native_true_plane K v t)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫ p) (Spec.map_comp b l).symm)))
  have hE : Spec.map E₀.inv ≫ U₀.property.fromSpec = k :=
    originalCobleDVRCanonicalNativeGammaUnitSections_over_first K v t f
  have hid : Spec.map E₀.hom ≫ Spec.map E₀.inv = 𝟙 (Spec Γ(Y K v,U₀.val)) :=
    (Spec.map_comp E₀.inv E₀.hom).symm.trans
      ((congrArg Spec.map E₀.inv_hom_id).trans (Spec.map_id _))
  have hu : Spec.map E₀.hom ≫ k = U₀.property.fromSpec :=
    (congrArg (fun z => Spec.map E₀.hom ≫ z) hE.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ U₀.property.fromSpec) hid).trans
        (Category.id_comp _)))
  change U₀.property.fromSpec ≫ π = Spec.map (b ≫ l ≫ E₀.hom) ≫ p
  calc
    _ = (Spec.map E₀.hom ≫ k) ≫ π := congrArg (fun z => z ≫ π) hu.symm
    _ = Spec.map E₀.hom ≫ (k ≫ π) := Category.assoc _ _ _
    _ = Spec.map E₀.hom ≫ Spec.map (b ≫ l) ≫ p := congrArg (fun z => Spec.map E₀.hom ≫ z) hk
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (fun z => z ≫ p)
        ((Spec.map_comp (b ≫ l) E₀.hom).symm.trans (congrArg Spec.map (Category.assoc _ _ _))))

end EPIPaperISexticProj.E0AlgebraicSpecialization
