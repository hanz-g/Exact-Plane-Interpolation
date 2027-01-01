import EPIPaperICobleDVRNativeProjRegularCoefficient
import EPIPaperISexticOriginalCobleDVRWholeOldFibre

/-! The *same* coefficient parameter is regular on all opens of each
true arm of the actual original first family. Left is native Rees Proj
over the original marked DVR coordinate ring; right is the original
projective plane's centre-free identity arm. -/
noncomputable section

namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory BiranII
open EPIPaperI.CobleSecondBlowupChart
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

theorem regular_ringEquiv_image {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) {a : A} (ha : IsRegular a) : IsRegular (e a) := by
  apply (Commute.isRegular_iff (fun b => mul_comm (e a) b)).mpr
  intro b c h
  apply e.symm.injective
  apply ha.left
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm h

private theorem openImmersion_parameter_regular {R : Type u} [CommRing R]
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (p : Y ⟶ Spec (CommRingCat.of R)) (r : R)
    (hr : ∀ V : Y.Opens, IsRegular
      (p.appLE ⊤ V le_top ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)))
    (U : X.Opens) :
    IsRegular ((j ≫ p).appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) := by
  let V := j ''ᵁ U
  let E := j.appIso U
  let a := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r
  have hJ : E.hom = j.appLE V U (Scheme.Hom.preimage_image_eq j U).ge :=
    j.appIso_hom' U
  have he : p.appLE ⊤ V le_top ≫ E.hom = (j ≫ p).appLE ⊤ U le_top :=
    (congrArg (fun f => p.appLE ⊤ V le_top ≫ f) hJ).trans
      (Scheme.Hom.appLE_comp_appLE j p ⊤ V U le_top (Scheme.Hom.preimage_image_eq j U).ge)
  have hx : E.hom (p.appLE ⊤ V le_top a) = (j ≫ p).appLE ⊤ U le_top a :=
    ConcreteCategory.congr_hom he a
  exact hx ▸ regular_ringEquiv_image E.commRingCatIsoToRingEquiv (hr V)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
local notation "Dvr" => PowerSeries K
local notation "T" => Spec (CommRingCat.of (PowerSeries K))
local notation "G" => originalCobleDVRPlaneGrading K
private abbrev actualFirstCoeffProjection :
    originalCobleDVRFirstGlued K v ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
  originalCobleDVRFirstCoefficientProjection K v

private abbrev actualPlaneCoeffProjection :
    originalCobleDVRPlane K ⟶ Spec (CommRingCat.of (PowerSeries K)) :=
  Proj.toSpecCoeff (R := PowerSeries K) G

private abbrev actualParameterSection : Γ(Spec (CommRingCat.of (PowerSeries K)), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries K))).inv (PowerSeries.X : PowerSeries K)

private theorem native_left_over_ground_coefficients :
    originalCobleDVRFirstLeft K v ≫ (actualFirstCoeffProjection K v) =
      originalCobleDVRLeftProjection K v ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : Dvr →+* Plane K)) := by
  let j := originalCobleDVRFirstLeft K v
  let b := originalCobleDVRFirstProjection K v
  let q := originalCobleDVRLeftProjection K v
  have h : j ≫ b = q ≫ originalCobleDVRPlaneParameterization K :=
    (originalCobleDVRFirstLeft_cartesian K v).w.symm
  change j ≫ (b ≫ (actualPlaneCoeffProjection K)) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ (actualPlaneCoeffProjection K)) h).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun t => q ≫ t) (originalCobleDVRPlaneParameterization_over_base K))))

private theorem native_right_over_ground_coefficients :
    originalCobleDVRFirstRight K v ≫ (actualFirstCoeffProjection K v) =
      Scheme.Opens.ι (X := originalCobleDVRPlane K) (originalCobleDVROffCenter K v) ≫ (actualPlaneCoeffProjection K) := by
  let j := originalCobleDVRFirstRight K v
  let b := originalCobleDVRFirstProjection K v
  let i := Scheme.Opens.ι (X := originalCobleDVRPlane K) (originalCobleDVROffCenter K v)
  have h : j ≫ b = i :=
    (originalCobleDVRFirstRight_cartesian K v).w.symm.trans (Category.id_comp i)
  change j ≫ (b ≫ (actualPlaneCoeffProjection K)) = _
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ (actualPlaneCoeffProjection K)) h)

/-- On every open of the genuine left Rees arm, the first morphism's
actual base parameter acts regularly. -/
theorem originalCobleDVRFirstLeft_tau_regular
    (U : (originalCobleDVRNativeLeftArm K v).Opens) :
    IsRegular ((originalCobleDVRFirstLeft K v ≫ (actualFirstCoeffProjection K v)).appLE ⊤ U le_top (actualParameterSection K)) := by
  let I := center (originalCobleDVRMarkedArc K v)
  let q := originalCobleDVRLeftProjection K v
  let φ : CommRingCat.of Dvr ⟶ CommRingCat.of (Plane K) :=
    CommRingCat.ofHom (MvPolynomial.C : Dvr →+* Plane K)
  let τ := (MvPolynomial.C : Dvr →+* Plane K) PowerSeries.X
  have hq : q = Proj.toSpecCoeff (R := Plane K) (reesAlgebra.grade I) := by
    have h₁ : (reesAlgebra.gradeZeroEquiv I).toRingHom =
        algebraMap (Plane K) (reesAlgebra.grade I 0) :=
      RingHom.ext (reesAlgebra.gradeZeroEquiv_apply I)
    exact congrArg (fun f : Plane K →+* reesAlgebra.grade I 0 =>
      Proj.toSpecZero (reesAlgebra.grade I) ≫ Spec.map (CommRingCat.ofHom f)) h₁
  have htau : τ ≠ 0 := by
    intro hz
    exact PowerSeries.X_ne_zero ((MvPolynomial.C_injective (Fin 2) Dvr)
      (hz.trans (map_zero (MvPolynomial.C : Dvr →+* Plane K)).symm))
  have ht : algebraMap (Plane K) (reesAlgebra I) τ ≠ 0 := by
    have hi : Function.Injective (algebraMap (Plane K) (reesAlgebra I)) := by
      intro b₁ b₂ h
      exact Polynomial.C_injective (congrArg (fun z : reesAlgebra I => z.val) h)
    exact fun h => htau (hi (h.trans (map_zero _).symm))
  have hφ : (Spec.map φ).appTop (actualParameterSection K) =
      (Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv τ :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) PowerSeries.X).symm
  have hr : IsRegular (q.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv τ)) :=
    (congrArg (fun f : originalCobleDVRNativeLeftArm K v ⟶ Spec (CommRingCat.of (Plane K)) =>
      IsRegular (f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv τ))) hq).mpr
      (nativeProjCoefficientSection_isRegular (reesAlgebra.grade I) U τ ht)
  have e : (q ≫ Spec.map φ).appLE ⊤ U le_top = (Spec.map φ).appTop ≫ q.appLE ⊤ U le_top :=
    Scheme.Hom.comp_appLE q (Spec.map φ) ⊤ U le_top
  have e' : (originalCobleDVRFirstLeft K v ≫ (actualFirstCoeffProjection K v)).appLE ⊤ U le_top (actualParameterSection K) =
      q.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv τ) :=
    (congrArg (fun f : originalCobleDVRNativeLeftArm K v ⟶ T => f.appLE ⊤ U le_top (actualParameterSection K))
      (native_left_over_ground_coefficients K v)).trans
      ((ConcreteCategory.congr_hom e (actualParameterSection K)).trans (congrArg (q.appLE ⊤ U le_top) hφ))
  exact e'.symm ▸ hr

/-- On every open of the genuine right identity arm, the same first
morphism's base parameter acts regularly. -/
theorem originalCobleDVRFirstRight_tau_regular
    (U : (Scheme.Opens.toScheme (X := originalCobleDVRPlane K)
      (originalCobleDVROffCenter K v)).Opens) :
    IsRegular ((originalCobleDVRFirstRight K v ≫ (actualFirstCoeffProjection K v)).appLE ⊤ U le_top (actualParameterSection K)) := by
  let V := originalCobleDVROffCenter K v
  let j := Scheme.Opens.ι (X := originalCobleDVRPlane K) V
  have hc : algebraMap Dvr (MvPolynomial (Fin 3) Dvr) (PowerSeries.X : Dvr) ≠ 0 := by
    intro hz
    exact PowerSeries.X_ne_zero ((MvPolynomial.C_injective (Fin 3) Dvr)
      (hz.trans (map_zero (MvPolynomial.C : Dvr →+* MvPolynomial (Fin 3) Dvr)).symm))
  have h (W : (originalCobleDVRPlane K).Opens) :
      IsRegular ((actualPlaneCoeffProjection K).appLE ⊤ W le_top (actualParameterSection K)) :=
    nativeProjCoefficientSection_isRegular G W PowerSeries.X hc
  exact (congrArg (fun f : V.toScheme ⟶ T => IsRegular (f.appLE ⊤ U le_top (actualParameterSection K)))
    (native_right_over_ground_coefficients K v)).mpr
      (openImmersion_parameter_regular j (actualPlaneCoeffProjection K) PowerSeries.X h U)

end EPIPaperISexticProj.E0AlgebraicSpecialization
