import EPIPaperISexticOriginalCobleDVRProjectiveCenter
import EPIPaperISexticOriginalCobleDVRPlaneChartIso
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! The exact relative projective center on the native X₀ arm, read
in the actual Coble marked DVR polynomial ring. This is not a
substitution of the generic critical-band projective model. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane mark center)
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
  (v : Fin 10 → K × K)

private theorem nativeRelativeGraph_restrict
    (i : Fin 10) (W : (Spec (CommRingCat.of (Plane K))).affineOpens)
    [IsOpenImmersion (originalCobleDVRPlaneParameterization K)] :
    let a := originalCobleDVRPlaneParameterization K
    (originalCobleDVRMarkGraph K v i).ker.ideal W =
      ((originalCobleDVRProjectiveMark K v i).ker.ideal
        ⟨a ''ᵁ W, W.property.image_of_isOpenImmersion a⟩).comap
        (a.appIso W).inv.hom := by
  let a := originalCobleDVRPlaneParameterization K
  let g := originalCobleDVRMarkGraph K v i
  let m := originalCobleDVRProjectiveMark K v i
  let _ : IsClosedImmersion m := originalCobleDVRProjectiveMark_isClosedImmersion K v i
  let _ : QuasiCompact m := inferInstanceAs (QuasiCompact m)
  have h : IsPullback g (𝟙 (Spec (CommRingCat.of (PowerSeries K)))) a m :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp m).symm⟩
  exact Scheme.ker_ideal_of_isPullback_of_isOpenImmersion m g (𝟙 _) a h W

private theorem nativeRelativeGraph_kernel_atTop (i : Fin 10) :
    ((originalCobleDVRMarkGraph K v i).ker.ideal
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (Plane K)))⟩).comap
        (Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv.hom =
      mark (originalCobleDVRMarkedArc K v) i := by
  let A : CommRingCat := CommRingCat.of (Plane K)
  let e : Plane K →+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv.hom
  let f := originalCobleDVRGraphEval K v i
  let d := CommRingCat.ofHom f
  have h : (originalCobleDVRMarkGraph K v i).ker.ideal ⟨⊤, isAffineOpen_top (Spec A)⟩ =
      (RingHom.ker f).map e := Scheme.Hom.ker_Spec_map_ideal_top d
  have he : Function.Bijective e :=
    ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv
  calc
    _ = ((RingHom.ker f).map e).comap e := congrArg (Ideal.comap e) h
    _ = RingHom.ker f := Ideal.comap_map_of_bijective e he
    _ = _ := originalCobleDVRGraphEval_ker K v i

theorem originalCobleDVRProjectiveCenter_X₀_ring :
    (((originalCobleDVRProjectiveCenter K v).comap
      (originalCobleDVRPlaneParameterization K)).ideal
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (Plane K)))⟩).comap
        (Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv.hom =
      center (originalCobleDVRMarkedArc K v) := by
  let A : CommRingCat := CommRingCat.of (Plane K)
  let B : Scheme := Spec A
  let e : Plane K →+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv.hom
  let a := originalCobleDVRPlaneParameterization K
  let W : B.affineOpens := ⟨⊤, isAffineOpen_top B⟩
  let I : Fin 10 → (originalCobleDVRPlane K).IdealSheafData :=
    fun i => (originalCobleDVRProjectiveMark K v i).ker
  let _ : IsOpenImmersion a := originalCobleDVRPlaneParameterization_isOpenImmersion K
  have h : ((iInf I).comap a).ideal W =
      ⨅ i, (originalCobleDVRMarkGraph K v i).ker.ideal W := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (iInf I) a W,
      Scheme.IdealSheafData.ideal_iInf I, iInf_apply, Ideal.comap_iInf]
    exact congrArg (fun F : Fin 10 → Ideal Γ(B, ⊤) => iInf F)
      (funext fun i => (nativeRelativeGraph_restrict K v i W).symm)
  change (((iInf I).comap a).ideal W).comap e =
    ⨅ i, mark (originalCobleDVRMarkedArc K v) i
  rw [h, Ideal.comap_iInf]
  exact congrArg (fun F : Fin 10 → Ideal (Plane K) => iInf F)
    (funext (nativeRelativeGraph_kernel_atTop K v))

theorem originalCobleDVRProjectiveCenter_X₀_sheaf :
    (originalCobleDVRProjectiveCenter K v).comap (originalCobleDVRPlaneParameterization K) =
      Scheme.IdealSheafData.ofIdealTop
        ((center (originalCobleDVRMarkedArc K v)).map
          (Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv.hom) := by
  let A : CommRingCat := CommRingCat.of (Plane K)
  let B : Scheme := Spec A
  let e : Plane K →+* Γ(Spec A, ⊤) := (Scheme.ΓSpecIso A).inv.hom
  let J : Ideal (Plane K) := center (originalCobleDVRMarkedArc K v)
  let W : B.affineOpens := ⟨⊤, isAffineOpen_top B⟩
  let I := (originalCobleDVRProjectiveCenter K v).comap (originalCobleDVRPlaneParameterization K)
  have he : Function.Surjective e :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).2
  have h : I.ideal W = J.map e :=
    (Ideal.map_comap_of_surjective e he (I.ideal W)).symm.trans
      (congrArg (Ideal.map e) (originalCobleDVRProjectiveCenter_X₀_ring K v))
  apply Scheme.IdealSheafData.ext_of_isAffine
  exact h.trans ((Scheme.IdealSheafData.equivOfIsAffine (X := B)).apply_symm_apply (J.map e)).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
