import EPIPaperISexticOriginalCobleDVRGenericMarkedLocalReesCharts
import EPIPaperISexticOriginalCobleDVRFirstGenericBlowupCover
import BiranIIOriginalFirstNativeExceptionalIdealSheaf

/-! Exact ideal-sheaf readback on each actual selected generic affine
and its actual native Rees chart. All powers are image ideals of the
literal original marked center; the off-centre arm is unit. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.IdealSheafData
open EPIPaperI.CriticalActualRelativeTenMarkCenter (Plane center)
open BiranII.OriginalFirstNativeExceptionalIdealSheaf
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)
private abbrev G := OriginalCobleDVRFirstGenericBlowup K v
private abbrev P := OriginalCobleDVRGenericPlane K
private abbrev A := MvPolynomial (Fin 2) (FractionRing (PowerSeries K))
private abbrev J := originalCobleDVRGenericMarkedCenter K v
private abbrev C := originalCobleDVRGenericProjectiveCenter K v
private abbrev H := originalCobleDVRFirstGenericExceptionalIdeal K v
private abbrev B (i : Fin 10) := OriginalCobleDVRGenericMarkedLocalRing K v i
private abbrev I (i : Fin 10) := originalCobleDVRGenericMarkedLocalCentre K v i
private abbrev e (i : Fin 10) := (Scheme.ΓSpecIso (CommRingCat.of (B K v i))).inv.hom
private abbrev a := originalCobleDVRGenericPlaneParameterization K
private abbrev u (i : Fin 10) := originalCobleDVRGenericMarkedLocalBaseArrow K v i
private abbrev l (i : Fin 10) := originalCobleDVRGenericMarkedLocalReesArrow K v i
private abbrev p := originalCobleDVRFirstGenericBlowupToPlane K v
private abbrev V := originalCobleDVRFirstGenericCentreComplement K v
private abbrev off := originalCobleDVRFirstGenericBlowupRight K v

theorem originalCobleDVRGenericProjectiveCenter_Xzero_sheaf :
    (C K v).comap (a K) =
      ofIdealTop ((J K v).map (Scheme.ΓSpecIso (CommRingCat.of (A K))).inv.hom) := by
  let I := originalCobleDVRProjectiveCenter K v
  let b := originalCobleDVRPlaneParameterization K
  let c := originalCobleDVRGenericPlaneToDVR K
  let J₀ := center (originalCobleDVRMarkedArc K v)
  let f := CommRingCat.ofHom (originalCobleDVRGenericAffineCoefficient K)
  let r := (Scheme.ΓSpecIso (CommRingCat.of (Plane K))).inv.hom
  let r' := (Scheme.ΓSpecIso (CommRingCat.of (A K))).inv.hom
  calc
    (C K v).comap (a K) = (I.comap c).comap (a K) :=
      congrArg (fun D => D.comap (a K)) (originalCobleDVRGenericProjectiveCenter_exact K v).symm
    _ = I.comap (a K≫c) := (comap_comp I (a K) c).symm
    _ = I.comap (Spec.map f≫b) :=
      congrArg (fun h => I.comap h) (originalCobleDVRGenericPlaneParameterization_over_DVR K)
    _ = (I.comap b).comap (Spec.map f) := comap_comp I (Spec.map f) b
    _ = (ofIdealTop (J₀.map r)).comap (Spec.map f) :=
      congrArg (fun D => D.comap (Spec.map f)) (originalCobleDVRProjectiveCenter_X₀_sheaf K v)
    _ = ofIdealTop ((J₀.map f.hom).map r') := comap_ofIdealTop_map_ΓSpecIso_inv f J₀
    _ = _ := congrArg (fun D : Ideal (A K) => ofIdealTop (D.map r'))
      (originalCobleDVRGenericMarkedCenter_eq K v)

theorem originalCobleDVRGenericMarkedLocalBaseIdeal (i : Fin 10) :
    (C K v).comap (u K v i)=ofIdealTop ((I K v i).map (e K v i)) := by
  let f := CommRingCat.ofHom (algebraMap (A K) (B K v i))
  let a₀ := a K
  let E := (Scheme.ΓSpecIso (CommRingCat.of (A K))).inv.hom
  change (C K v).comap (Spec.map f≫a₀)=_
  exact (comap_comp (C K v) (Spec.map f) a₀).trans
    ((congrArg (fun D => D.comap (Spec.map f)) (originalCobleDVRGenericProjectiveCenter_Xzero_sheaf K v)).trans
      (comap_ofIdealTop_map_ΓSpecIso_inv f (J K v)))

theorem originalCobleDVRGenericMarkedLocalBaseIdeal_pow (i : Fin 10) (n : ℕ) :
    ((C K v)^n).comap (u K v i)=ofIdealTop (((I K v i)^n).map (e K v i)) := by
  let S := (I K v i).map (e K v i)
  exact (comap_pow (C K v) (u K v i) n).trans
    ((congrArg (fun D : (Spec (CommRingCat.of (B K v i))).IdealSheafData => D^n)
      (originalCobleDVRGenericMarkedLocalBaseIdeal K v i)).trans
      ((ofIdealTop_pow S n).symm.trans (congrArg (fun Q : Ideal Γ(Spec (CommRingCat.of (B K v i)),⊤) => ofIdealTop Q)
        (Ideal.map_pow (e K v i) (I K v i) n).symm)))

theorem originalCobleDVRGenericMarkedLocalReesIdeal (i : Fin 10) :
    (H K v).comap (l K v i)=firstNativeExceptionalIdealSheaf (I K v i) := by
  let d := Proj.toSpecCoeff (R := B K v i) (reesAlgebra.grade (I K v i))
  change ((C K v).comap (p K v)).comap (l K v i)=_
  calc
    _ = (C K v).comap (l K v i≫p K v) := (comap_comp (C K v) (l K v i) (p K v)).symm
    _ = (C K v).comap (d≫u K v i) :=
      congrArg (fun f => (C K v).comap f) (originalCobleDVRGenericMarkedLocalRees_cartesian K v i).w.symm
    _ = ((C K v).comap (u K v i)).comap d := comap_comp (C K v) d (u K v i)
    _ = (ofIdealTop ((I K v i).map (e K v i))).comap d :=
      congrArg (fun D => D.comap d) (originalCobleDVRGenericMarkedLocalBaseIdeal K v i)
    _ = firstNativeExceptionalIdealSheaf (I K v i) := by
      unfold firstNativeExceptionalIdealSheaf
      rw [Scheme.Hom.ker_Spec_map,CommRingCat.hom_ofHom,Ideal.mk_ker]

theorem originalCobleDVRGenericMarkedLocalReesIdeal_pow (i : Fin 10) (n : ℕ) :
    ((H K v)^n).comap (l K v i)=firstNativeExceptionalIdealSheaf (I K v i)^n :=
  (comap_pow (H K v) (l K v i) n).trans
    (congrArg (fun D : (Proj (reesAlgebra.grade (I K v i))).IdealSheafData => D^n)
      (originalCobleDVRGenericMarkedLocalReesIdeal K v i))

theorem originalCobleDVRGenericBaseOffCentreIdeal (n : ℕ) :
    ((C K v)^n).comap (V K v).ι = ⊤ := by
  have h : (C K v).comap (V K v).ι = ⊤ := by
    apply (comap_eq_top_iff (C K v) (V K v).ι).mpr
    rw [← originalCobleDVRFirstGenericCentreComplement_eq K v]
    apply top_unique
    intro x _
    exact (Scheme.Hom.mem_preimage (V K v).ι).mpr x.property
  exact (comap_pow (C K v) (V K v).ι n).trans
    ((congrArg (fun D => D^n) h).trans (by rw [← one_eq_top,one_pow]))

theorem originalCobleDVRGenericReesOffCentreIdeal (n : ℕ) :
    ((H K v)^n).comap (off K v)=⊤ := by
  change (((C K v).comap (p K v))^n).comap (off K v)=⊤
  rw [← comap_pow (C K v) (p K v) n, ← comap_comp,
    originalCobleDVRFirstGenericBlowupRight_toPlane K v]
  exact originalCobleDVRGenericBaseOffCentreIdeal K v n

end EPIPaperISexticProj.E0AlgebraicSpecialization
