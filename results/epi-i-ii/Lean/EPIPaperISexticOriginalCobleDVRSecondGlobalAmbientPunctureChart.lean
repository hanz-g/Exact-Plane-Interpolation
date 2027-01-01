import EPIPaperISexticOriginalCobleDVRSecondGlobalOriginalOldClosure
import EPIPaperISexticOriginalCobleDVRSecondGlobalCentralNativeComponents

/-! The complement of the one actual global exceptional scheme W
restricts to D(the actual degree-one coefficient) in each genuine
native affine chart. This is the open used in the schematic closure
of the old component, not an independent chosen puncture. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory TopologicalSpace BiranII
open EPIPaperI.CobleSecondBlowupChart
open scoped AlgebraicGeometry
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

private abbrev F := originalCobleDVRFirstGlued K v
private abbrev J (U : (F K v).affineOpens) := (originalCobleDVRSecondCenter K v).ideal U

theorem originalCobleDVRSecondAmbientWithoutW_preimage_degreeOne
    (U : (F K v).affineOpens) (t : actualReesIndex (J K v U)) :
    let B := CommRingCat.of (actualReesChart (J K v U) t)
    let b := algebraMap Γ(F K v,U.val) B t.val
    (originalCobleDVRSecondGlobalDegreeOneArrow K v U t) ⁻¹ᵁ
      (originalCobleDVRSecondAmbientWithoutW K v) = PrimeSpectrum.basicOpen b := by
  let B := CommRingCat.of (actualReesChart (J K v U) t)
  let X := Spec B
  let Y := OriginalCobleDVRSecondGlobalRees K v
  let b : B := algebraMap Γ(F K v,U.val) B t.val
  let f : X ⟶ Y := originalCobleDVRSecondGlobalDegreeOneArrow K v U t
  let D : Y.IdealSheafData := (originalCobleDVRSecondGlobalWToSecond K v).ker
  let e : B →+* Γ(X,⊤) := (Scheme.ΓSpecIso B).inv.hom
  let H : Ideal B := Ideal.span (Set.singleton b)
  have hW : D.comap f = Scheme.IdealSheafData.ofIdealTop (H.map e) :=
    originalCobleDVRSecondGlobalW_ideal_on_degreeOne K v U t
  have hZ : (f ⁻¹' (D.support : Set Y)) = PrimeSpectrum.zeroLocus (H : Set B) := by
    have hPre : ((D.comap f).support : Set X) = f ⁻¹' (D.support : Set Y) :=
      congrArg (fun C : Closeds X => (C : Set X)) (Scheme.IdealSheafData.support_comap D f)
    have hLocal : ((D.comap f).support : Set X) = X.zeroLocus (U := ⊤) (H.map e : Ideal Γ(X,⊤)) :=
      (congrArg (fun E : X.IdealSheafData => (E.support : Set X)) hW).trans
        (Scheme.IdealSheafData.coe_support_ofIdealTop (H.map e))
    have hMap : Ideal.comap e (H.map e) = H :=
      Ideal.comap_map_of_bijective e (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv)
    have hPreimage : e ⁻¹' (H.map e : Set Γ(X,⊤)) = (H : Set B) :=
      congrArg (fun L : Ideal B => (L : Set B)) hMap
    exact hPre.symm.trans (hLocal.trans
      ((AlgebraicGeometry.Spec_zeroLocus (R := B) (H.map e : Ideal Γ(X,⊤))).trans
        (congrArg PrimeSpectrum.zeroLocus hPreimage)))
  apply TopologicalSpace.Opens.ext
  change (f ⁻¹' (D.support : Set Y))ᶜ = (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B))
  exact (congrArg (fun U : Set (PrimeSpectrum B) => Uᶜ)
    (hZ.trans (PrimeSpectrum.zeroLocus_span (Set.singleton b)))).trans
      (PrimeSpectrum.basicOpen_eq_zeroLocus_compl b).symm

end EPIPaperISexticProj.E0AlgebraicSpecialization
