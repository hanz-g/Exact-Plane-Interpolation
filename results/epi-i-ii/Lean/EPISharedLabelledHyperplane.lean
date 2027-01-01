import BiranIINativeProjectiveHyperplaneAffineCoeffFlexible
import EPINativeClosedSubschemeTransport
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import BiranIIAffineSubopenPrincipalRegular
import BiranIISchemeModuleAffineCover
import EPISharedRegularPrincipalFrame
import BiranIIRegularPrincipalIdealOpenCover

/-! A coordinate hyperplane has ideal O(-1).  The chart calculation and the
lift are independent of the universe of the labels, so this applies both to
an arbitrary label set and to the marked plane with labels Option (Fin 2). -/
namespace EPI.Shared.LabelledHyperplane
open CategoryTheory AlgebraicGeometry HomogeneousLocalization TopologicalSpace Opposite
open BiranII.NativeProjectiveHyperplaneMultiplyFlexible BiranII.NativeProjectiveHyperplaneAffineCoeffFlexible
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneIdeal
open BiranII.ProjectiveLabelledHyperplaneAway BiranII.ProjectiveLabelledHyperplaneAwayKernel
open EPI.ActualNativeRegularIdealPullback
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u v
section
variable {σ : Type v} {k : Type (max u v)} [CommRing k]
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "P" => (Proj G)
local notation "B" b:arg => (Away G (MvPolynomial.X b))

theorem actual_native_hyperplane_ideal_affine_top (a b : σ) :
    let j := Proj.awayι G (MvPolynomial.X b)
      (BiranII.ProjectiveLabelledHyperplaneAway.mem_coord (k := k) b) Nat.one_pos
    let W : (Spec (CommRingCat.of (B b))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let c := (Scheme.ΓSpecIso (CommRingCat.of (B b))).inv
      (TauCeti.MvPolynomial.awayXRatio (R := k) b a)
    (((projectiveLabelledHyperplane (k := k) a).ker).comap j).ideal W =
      Ideal.span ({c} : Set Γ(Spec (CommRingCat.of (B b)),⊤)) := by
  classical
  dsimp only
  by_cases h : b = a
  · subst b
    have hD := projective_labelled_hyperplane_ideal_on_deleted_chart (k := k) a
    rw [hD,Scheme.IdealSheafData.ideal_top,Pi.top_apply]
    rw [TauCeti.MvPolynomial.awayXRatio_self,map_one,Ideal.span_singleton_one]
  · let b' : {t : σ // t ≠ a} := ⟨b,h⟩
    let C := CommRingCat.of (B b)
    let f : C ⟶ CommRingCat.of (Away
      (MvPolynomial.homogeneousSubmodule {t : σ // t ≠ a} k) (MvPolynomial.X b')) :=
      CommRingCat.ofHom (projectiveLabelledHyperplaneAway (k := k) a b')
    have hK := projective_labelled_hyperplane_ideal_on_surviving_chart (k := k) a b'
    let W : (Spec C).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    have hTop (L : Ideal Γ(Spec C,⊤)) :
        (Scheme.IdealSheafData.ofIdealTop L).ideal W = L :=
      (Scheme.IdealSheafData.equivOfIsAffine (X := Spec C)).apply_symm_apply L
    have hF : RingHom.ker f.hom =
        Ideal.span ({TauCeti.MvPolynomial.awayXRatio (R := k) b a} : Set (B b)) :=
      (projective_labelled_hyperplane_away_kernel (k := k) a b').2
    rw [hK,Scheme.ker_of_isAffine,hTop,EPI.NativeClosedSubschemeTransport.spec_top_kernel_comap,hF]
    let e := (Scheme.ΓSpecIso C).commRingCatIsoToRingEquiv
    change (Ideal.span ({TauCeti.MvPolynomial.awayXRatio (R := k) b a} : Set (B b))).comap e.toRingHom = _
    calc
      _ = (Ideal.span ({TauCeti.MvPolynomial.awayXRatio (R := k) b a} : Set (B b))).map
          e.symm.toRingHom := (Ideal.map_symm e).symm
      _ = _ := by (rw [Ideal.map_span,Set.image_singleton]; rfl)

end

variable {σ : Type v} {k : Type (max u v)} [Field k]
local notation "G" => (MvPolynomial.homogeneousSubmodule σ k)
local notation "P" => (Proj G)
local notation "B" b:arg => (Away G (MvPolynomial.X b))

abbrev nativeHyperplaneIdeal (a : σ) : (Proj G).IdealSheafData :=
  (projectiveLabelledHyperplane (k := k) a).ker

theorem actual_native_hyperplane_affine_principal (a b : σ) :
    (nativeHyperplaneIdeal (k := k) a).ideal (nativeHyperplaneAffine (k := k) b) =
      Ideal.span ({nativeHyperplaneAffineCoeff (k := k) a b} :
        Set Γ(P,(nativeHyperplaneAffine (k := k) b).val)) := by
  let j := nativeHyperplaneChart (k := k) b
  let U := nativeHyperplaneAffine (k := k) b
  let I := nativeHyperplaneIdeal (k := k) a
  let W : (Spec (CommRingCat.of (B b))).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let c := nativeHyperplaneAffineCoeff (k := k) a b
  let e := (j.appIso ⊤).commRingCatIsoToRingEquiv
  have hc : e c = (Scheme.ΓSpecIso (CommRingCat.of (B b))).inv
      (TauCeti.MvPolynomial.awayXRatio (R := k) b a) :=
    actual_native_hyperplane_affine_coeff_appIso (k := k) a b
  have h := actual_native_hyperplane_ideal_affine_top (k := k) a b
  change (I.comap j).ideal W = _ at h
  rw [← hc] at h
  have hmap : (I.ideal U).comap e.symm.toRingHom =
      Ideal.span ({e c} : Set Γ(Spec (CommRingCat.of (B b)),⊤)) :=
    (I.ideal_comap_of_isOpenImmersion j W).symm.trans h
  have hcancel := Ideal.map_comap_of_surjective e.symm.toRingHom e.symm.surjective (I.ideal U)
  rw [hmap,Ideal.map_span,Set.image_singleton,RingEquiv.coe_toRingHom,RingEquiv.symm_apply_apply] at hcancel
  exact hcancel.symm

theorem actual_native_hyperplane_affine_regular_frame (a b : σ) :
    (nativeHyperplaneIdeal (k := k) a).ideal (nativeHyperplaneAffine (k := k) b) =
      Ideal.span ({nativeHyperplaneAffineCoeff (k := k) a b} :
        Set Γ(P,(nativeHyperplaneAffine (k := k) b).val)) ∧
    IsSMulRegular Γ(P,(nativeHyperplaneAffine (k := k) b).val)
      (nativeHyperplaneAffineCoeff (k := k) a b) :=
  ⟨actual_native_hyperplane_affine_principal (k := k) a b,
    actual_native_hyperplane_affine_coeff_regular (k := k) a b⟩

theorem actual_native_hyperplane_affine_cover :
    (⨆ b : σ, (nativeHyperplaneAffine (k := k) b).val) = ⊤ := by
  calc
    _ = ⨆ b : σ, Proj.basicOpen G (MvPolynomial.X b) :=
      congrArg (fun f : σ → (Proj G).Opens => ⨆ b, f b)
        (funext (actual_native_hyperplane_affine_eq (k := k)))
    _ = ⊤ := Proj.iSup_basicOpen_eq_top G MvPolynomial.X
      (MvPolynomial.irrelevant_eq_span_X σ k).le

theorem actual_native_hyperplane_structure_frame_on_subopen (a b : σ) (V : (Proj G).Opens)
    (hV : V ≤ (nativeHyperplaneAffine (k := k) b).val) :
    Scheme.Modules.Hom.app (nativeProjectiveHyperplaneToStructure (k := k) a) V
      (Proj.twistingSheaf.epiThinChartGenerator (-1) (MvPolynomial.X b)
        (MvPolynomial.X_mem_homogeneousSubmodule b) V
        (hV.trans (actual_native_hyperplane_affine_eq (k := k) b).le)) =
      (Proj G).presheaf.map (homOfLE hV).op (nativeHyperplaneAffineCoeff (k := k) a b) := by
  have h := actual_native_projective_hyperplane_structure_subopen (k := k) a b V
    (hV.trans (actual_native_hyperplane_affine_eq (k := k) b).le)
  refine h.trans ?_
  delta nativeHyperplaneAffineCoeff
  simp only [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem lands_in_on_subopen (a b : σ) (V : (Proj G).Opens)
    (hV : V ≤ (nativeHyperplaneAffine (k := k) b).val)
    (s : Γ(Proj.twistingSheaf G (-1),V)) :
    Scheme.Modules.Hom.app (nativeProjectiveHyperplaneToStructure (k := k) a) V s ∈
      (nativeHyperplaneIdeal (k := k) a).sections V := by
  let I := nativeHyperplaneIdeal (k := k) a
  let U := nativeHyperplaneAffine (k := k) b
  let g := nativeProjectiveHyperplaneToStructure (k := k) a
  let c := nativeHyperplaneAffineCoeff (k := k) a b
  let r := (Proj G).presheaf.map (homOfLE hV).op c
  have hc : c ∈ I.sections U.val := by
    rw [I.sections_eq_ideal U,actual_native_hyperplane_affine_principal]
    exact Ideal.subset_span (Set.mem_singleton c)
  have hr : r ∈ I.sections V := I.map_mem_sections (homOfLE hV) hc
  let hB := hV.trans (actual_native_hyperplane_affine_eq (k := k) b).le
  let e := Proj.twistingSheaf.epiThinChartSectionsLinearEquiv (-1) (MvPolynomial.X b)
    (MvPolynomial.X_mem_homogeneousSubmodule b) V hB
  let z := Proj.twistingSheaf.epiThinChartGenerator (-1) (MvPolynomial.X b)
    (MvPolynomial.X_mem_homogeneousSubmodule b) V hB
  obtain ⟨q,hq⟩ := e.surjective s
  change q • z = s at hq
  have hv : Scheme.Modules.Hom.app g V s = q * r :=
    (congrArg (Scheme.Modules.Hom.app g V) hq.symm).trans ((Scheme.Modules.Hom.app_smul g q z).trans
      (congrArg (q * ·) (actual_native_hyperplane_structure_frame_on_subopen (k := k) a b V hV)))
  exact hv.symm ▸ Ideal.mul_mem_left (I.sections V) q hr

theorem actual_native_hyperplane_multiplication_lands_in_ideal (a : σ) (U : (Proj G).Opens)
    (s : Γ(Proj.twistingSheaf G (-1),U)) :
    Scheme.Modules.Hom.app (nativeProjectiveHyperplaneToStructure (k := k) a) U s ∈
      (nativeHyperplaneIdeal (k := k) a).sections U := by
  let I := nativeHyperplaneIdeal (k := k) a
  let g := nativeProjectiveHyperplaneToStructure (k := k) a
  let V := fun b : σ => (nativeHyperplaneAffine (k := k) b).val
  have hcover : (⨆ b, V b) = ⊤ := actual_native_hyperplane_affine_cover (k := k)
  apply I.mem_sections_of_forall_exists
  intro x hx
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x))
  let j : U ⊓ V b ⟶ U := homOfLE inf_le_left
  refine ⟨_,j,⟨hx,hb⟩,?_⟩
  have hj := ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf g).naturality j.op) s
  change Scheme.Modules.Hom.app g (U ⊓ V b) ((Proj.twistingSheaf G (-1)).presheaf.map j.op s) =
    (Proj G).presheaf.map j.op (Scheme.Modules.Hom.app g U s) at hj
  rw [← hj]
  exact lands_in_on_subopen a b (U ⊓ V b) inf_le_right _

def nativeProjectiveHyperplaneIdealLift (a : σ) :
    Proj.twistingSheaf G (-1) ⟶ (nativeHyperplaneIdeal (k := k) a).sheaf :=
  (nativeHyperplaneIdeal a).sheafLift (nativeProjectiveHyperplaneToStructure a)
    (actual_native_hyperplane_multiplication_lands_in_ideal a)

theorem actual_native_hyperplane_ideal_lift_over_structure (a : σ) :
    nativeProjectiveHyperplaneIdealLift (k := k) a ≫ (nativeHyperplaneIdeal (k := k) a).sheafι =
      nativeProjectiveHyperplaneToStructure (k := k) a :=
  (nativeHyperplaneIdeal a).sheafLift_ι _ _

theorem actual_native_hyperplane_ideal_lift_app_isIso (a b : σ) (V : (Proj G).affineOpens)
    (hV : V.val ≤ (nativeHyperplaneAffine (k := k) b).val) :
    IsIso ((nativeProjectiveHyperplaneIdealLift (k := k) a).app V.val) := by
  let U := nativeHyperplaneAffine (k := k) b
  let I := nativeHyperplaneIdeal (k := k) a
  let M : (Proj G).Modules := Proj.twistingSheaf G (-1)
  let O : (Proj G).Modules := SheafOfModules.unit (Proj G).ringCatSheaf
  let φ : M ⟶ I.sheaf := nativeProjectiveHyperplaneIdealLift (k := k) a
  let g : M ⟶ O := nativeProjectiveHyperplaneToStructure (k := k) a
  let c := nativeHyperplaneAffineCoeff (k := k) a b
  let d := (Proj G).presheaf.map (homOfLE hV).op c
  have hU := actual_native_hyperplane_affine_regular_frame (k := k) a b
  have hbits := BiranII.AffineSubopenPrincipalRegular.affine_subopen_principal_regular
    I (show V ≤ U from hV) c hU.1 hU.2
  let hB := hV.trans (actual_native_hyperplane_affine_eq (k := k) b).le
  let e : Γ(P,V.val) ≃ₗ[Γ(P,V.val)] Γ(M,V.val) :=
    Proj.twistingSheaf.epiThinChartSectionsLinearEquiv (-1) (MvPolynomial.X b)
      (MvPolynomial.X_mem_homogeneousSubmodule b) V.val hB
  let z : Γ(M,V.val) := Proj.twistingSheaf.epiThinChartGenerator (-1) (MvPolynomial.X b)
    (MvPolynomial.X_mem_homogeneousSubmodule b) V.val hB
  have hφ : φ ≫ I.sheafι = g := actual_native_hyperplane_ideal_lift_over_structure a
  have he (q : Γ(P,V.val)) : I.sheafι.app V.val (φ.app V.val (e q)) = q * d := by
    have hn := ConcreteCategory.congr_hom
      (congrArg (fun (h : M ⟶ O) => h.app V.val) hφ) (e q)
    change I.sheafι.app V.val (φ.app V.val (e q)) = g.app V.val (e q) at hn
    refine hn.trans ?_
    change g.app V.val (q • z) = q * d
    exact (Scheme.Modules.Hom.app_smul g q z).trans (congrArg (q * ·)
      (actual_native_hyperplane_structure_frame_on_subopen (k := k) a b V.val hV))
  exact EPI.Shared.iso_app_of_regular_principal_frame I V φ e d hbits.1 hbits.2 he

theorem actual_native_hyperplane_ideal_lift_isIso (a : σ) :
    IsIso (nativeProjectiveHyperplaneIdealLift (k := k) a) :=
  BiranII.SchemeModuleAffineCover.isIso_of_affine_refinements
    (nativeProjectiveHyperplaneIdealLift (k := k) a)
    (fun b => (nativeHyperplaneAffine (k := k) b).val)
    (actual_native_hyperplane_affine_cover (k := k) (σ := σ))
    (actual_native_hyperplane_ideal_lift_app_isIso (k := k) a)

def nativeProjectiveHyperplaneIdealIso (a : σ) :
    Proj.twistingSheaf G (-1) ≅ (nativeHyperplaneIdeal (k := k) a).sheaf := by
  let _ := actual_native_hyperplane_ideal_lift_isIso (k := k) a
  exact asIso (nativeProjectiveHyperplaneIdealLift (k := k) a)

theorem actual_native_hyperplane_ideal_iso_over_structure (a : σ) :
    (nativeProjectiveHyperplaneIdealIso (k := k) a).hom ≫ (nativeHyperplaneIdeal (k := k) a).sheafι =
      nativeProjectiveHyperplaneToStructure (k := k) a :=
  actual_native_hyperplane_ideal_lift_over_structure (k := k) a

theorem actual_native_hyperplane_regular_atlas (a : σ) :
    RegularPrincipalAroundEveryPoint (nativeHyperplaneIdeal (k := k) a) := by
  intro x
  have hCov : (⨆ b : σ, (nativeHyperplaneAffine (k := k) b).val) = ⊤ := by
    calc
      _ = ⨆ b : σ, Proj.basicOpen G (MvPolynomial.X b) :=
        congrArg (fun f : σ → (Proj G).Opens => ⨆ b, f b)
          (funext (actual_native_hyperplane_affine_eq (k := k)))
      _ = ⊤ := Proj.iSup_basicOpen_eq_top G MvPolynomial.X
        (MvPolynomial.irrelevant_eq_span_X σ k).le
  obtain ⟨b,hb⟩ := Opens.mem_iSup.mp (hCov.ge (Set.mem_univ x))
  let U := nativeHyperplaneAffine (k := k) b
  let c := nativeHyperplaneAffineCoeff (k := k) a b
  have h := actual_native_hyperplane_affine_regular_frame (k := k) a b
  refine ⟨U,hb,c,?_,h.1⟩
  exact (Commute.isRegular_iff (fun r => mul_comm c r)).mpr h.2

end
end EPI.Shared.LabelledHyperplane
