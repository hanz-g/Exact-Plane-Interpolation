import BiranIIOriginalFirstPrebaseStrictMarkedPiece
import BiranIIFirstStrictNativeReesProjection

/-! The genuine original S0 marked chart is open Cartesian over the
same original surface affine map v_i, with Bl_(ker ρ_i)(Spec A_i)
as the actual native Rees chart. This is not another base or mark. -/
namespace BiranII.OriginalFirstPrebaseStrictNativeChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalSurfaceAffineZeroMark BiranII.OriginalSurfaceAffineParameterOpen
open BiranII.OriginalFiniteSurfaceCenterOnOwnChart
open BiranII.OriginalFirstCenterChartRees BiranII.OriginalFirstCenterAffineRange
open BiranII.OriginalAbsoluteFirstCenterCover BiranII.OriginalFirstCenterRelativeIndex
open BiranII.OriginalFirstCenterRelativeMixedSquare BiranII.OriginalFirstCenterRelativeGlued
open BiranII.OriginalFirstGluedRelativeGraphSection BiranII.OriginalFirstGluedStandardReesChart
open BiranII.OriginalPointedCoordinateGraph reesAlgebra
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u w

variable {k : Type u} [Field k] {Y : Scheme.{u}}
variable (π : Y ⟶ Spec (CommRingCat.of k))
variable {ι : Type w} [Finite ι]
variable (p : ι → (Spec (CommRingCat.of k) ⟶ Y))
variable (hbase : ∀ i, p i ≫ π = 𝟙 (Spec (CommRingCat.of k)))
variable (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
variable (v : ∀ i, Spec (CommRingCat.of (A i)) ⟶ Y) [∀ i, IsOpenImmersion (v i)]
variable (hv : ∀ i, v i ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
variable (I : (pullback π (originalParameterProjection k)).IdealSheafData)

local notation "Xb" => (pullback π (originalParameterProjection k))
local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))
local notation "jb" i:arg => (originalSurfaceAffineParameterMap (v := v i) (π := π) (hv := hv i))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection



open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian




open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstPrebaseCutOffMarksOpen
open BiranII.OriginalFirstPrebaseActualOffPivotImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseStrictSurfaceOnTau
open BiranII.OriginalFirstPrebaseThreeChartCover
open BiranII.FirstStrictNativeReesRetraction BiranII.FirstStrictNativeReesMarkedPiece
open BiranII.FirstStrictNativeReesProjInclusion HomogeneousLocalization

local notation "Ipre" => (originalFirstPrebaseStrictSurfaceImageIdeal
  (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseStrictMarkedPiece BiranII.FirstStrictNativeReesProjection
open BiranII.OriginalFirstCenterRelativeBase BiranII.OriginalFirstCenterRelativeSourceDiagram

private theorem coeff_eqToIso {B : Type u} [CommRing B] {J K : Ideal B} (h : J = K) :
    (eqToIso (congrArg (fun I : Ideal B => Proj (grade I)) h)).hom ≫
      Proj.toSpecCoeff (R := B) (grade K) = Proj.toSpecCoeff (R := B) (grade J) := by
  subst K
  exact Category.id_comp _

private theorem constant_specialization_identity (B : Type u) [CommRing B] :
    Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff : Polynomial B →+* B)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) =
      𝟙 (Spec (CommRingCat.of B)) := by
  have h : (Polynomial.constantCoeff : Polynomial B →+* B).comp Polynomial.C = RingHom.id B :=
    RingHom.ext (fun x => by change (Polynomial.C x).coeff 0 = x; exact Polynomial.coeff_C_zero)
  have e : CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B) ≫
      CommRingCat.ofHom (Polynomial.constantCoeff : Polynomial B →+* B) =
      𝟙 (CommRingCat.of B) := CommRingCat.hom_ext h
  rw [← Spec.map_comp,e,Spec.map_id]

private theorem opensRange_eq_of_hom_eq {X Y : Scheme.{u}} (a b : X ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] (h : a = b) : a.opensRange = b.opensRange :=
  TopologicalSpace.Opens.ext ((Scheme.Hom.coe_opensRange a).trans
    ((congrArg (fun f : X ⟶ Y => Set.range f) h).trans (Scheme.Hom.coe_opensRange b).symm))

theorem actual_original_first_prebase_strict_native_chart
    (hProper : IsProper Pu) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord)))) :
    let m : Ideal (A i) := RingHom.ker (AlgHom.toRingHom (ρi i))
    let u : (Ipre).subscheme ⟶ Y := (Ipre).subschemeι ≫ (proj ≫ pullback.fst π (originalParameterProjection k))
    ∃ b : Proj (grade m) ⟶ (Ipre).subscheme,
      IsPullback (Proj.toSpecCoeff (R := A i) (grade m)) b (v i) u ∧ IsOpenImmersion b := by
  intro m u
  let hJ : Jb i = originalFirstStrictPolynomialCentre m :=
    actual_first_center_chart_ideal_readback
      (v := v i) (π := π) (hv := hv i) (p := p) (hbase := hbase) (i := i)
      (I := I) (avoid := avoid i) (hI := hI) (hp := owns i)
  let K : (Proj (grade (Jb i))).IdealSheafData := (Ipre).comap (leg i)
  let t : Proj (grade (originalFirstStrictPolynomialCentre m)) ⟶ Proj (grade (Jb i)) :=
    (eqToIso (congrArg (fun J : Ideal (Polynomial (A i)) => Proj (grade J)) hJ.symm)).hom
  obtain ⟨e,he⟩ := actual_original_first_prebase_strict_marked_piece
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEtale
  let l : Proj (grade (Jb i)) ⟶ Zb := leg i
  let j := originalFirstStrictReesProjInclusion m
  have he' : e.hom ≫ K.subschemeι = j ≫ t := he
  let a : K.subscheme ≅ pullback l (Ipre).subschemeι := (Ipre).comapIso l
  let b := (e.hom ≫ a.hom) ≫ pullback.snd l (Ipre).subschemeι
  have hRead : b ≫ (Ipre).subschemeι = (e.hom ≫ K.subschemeι) ≫ l := by
    calc
      b ≫ (Ipre).subschemeι = e.hom ≫ a.hom ≫ (pullback.snd l (Ipre).subschemeι ≫ (Ipre).subschemeι) := by
        simp only [b,Category.assoc]
      _ = e.hom ≫ a.hom ≫ (pullback.fst l (Ipre).subschemeι ≫ l) :=
        congrArg (fun f => e.hom ≫ a.hom ≫ f) (pullback.condition (f := l) (g := (Ipre).subschemeι)).symm
      _ = e.hom ≫ (a.hom ≫ pullback.fst l (Ipre).subschemeι) ≫ l := by simp only [Category.assoc]
      _ = e.hom ≫ K.subschemeι ≫ l :=
        congrArg (fun f => e.hom ≫ f ≫ l) ((Ipre).comapIso_hom_fst l)
      _ = _ := (Category.assoc _ _ _).symm
  let U : (Xb).Opens := Ub i
  let q : Proj (grade (Jb i)) ⟶ Spec (CommRingCat.of (Polynomial (A i))) :=
    Proj.toSpecCoeff (R := Polynomial (A i)) (grade (Jb i))
  let jU : Spec (CommRingCat.of (Polynomial (A i))) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let pY := pullback.fst π (originalParameterProjection k)
  let cA := Spec.map (CommRingCat.ofHom (Polynomial.C : A i →+* Polynomial (A i)))
  let cZero := Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff : Polynomial (A i) →+* A i))
  let q0 := Proj.toSpecCoeff (R := A i) (grade m)
  have Hleg : IsPullback (q ≫ jU) l U.ι proj :=
    actual_original_first_glued_chart_cartesian (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  have hjU : jU ≫ U.ι = jb i :=
    actual_original_first_chart_base_factor_fac (v := v i) (π := π) (hv := hv i)
  have hL : l ≫ proj = q ≫ jb i :=
    Hleg.w.symm.trans ((Category.assoc q jU U.ι).trans (congrArg (q ≫ ·) hjU))
  have HC : IsPullback (jb i) cA pY (v i) :=
    actual_surface_affine_parameter_cartesian (v := v i) (π := π) (hv := hv i)
  have hLY : l ≫ (proj ≫ pY) = q ≫ (cA ≫ v i) := by
    calc
      _ = (l ≫ proj) ≫ pY := (Category.assoc _ _ _).symm
      _ = (q ≫ jb i) ≫ pY := congrArg (· ≫ pY) hL
      _ = q ≫ (jb i ≫ pY) := Category.assoc _ _ _
      _ = _ := congrArg (q ≫ ·) HC.w
  have hT : t ≫ q = Proj.toSpecCoeff (R := Polynomial (A i))
      (grade (originalFirstStrictPolynomialCentre m)) := coeff_eqToIso hJ.symm
  have hQ : (j ≫ t) ≫ q = q0 ≫ cZero :=
    (Category.assoc j t q).trans
      ((congrArg (j ≫ ·) hT).trans (actual_original_first_strict_rees_proj_coefficient_readback m))
  have hCancel : cZero ≫ cA = 𝟙 (Spec (CommRingCat.of (A i))) :=
    constant_specialization_identity (A i)
  have hProj : b ≫ u = q0 ≫ v i := by
    change b ≫ ((Ipre).subschemeι ≫ (proj ≫ pY)) = _
    calc
      _ = (b ≫ (Ipre).subschemeι) ≫ (proj ≫ pY) := (Category.assoc _ _ _).symm
      _ = ((e.hom ≫ K.subschemeι) ≫ l) ≫ (proj ≫ pY) := congrArg (· ≫ (proj ≫ pY)) hRead
      _ = ((j ≫ t) ≫ l) ≫ (proj ≫ pY) := congrArg (fun g => (g ≫ l) ≫ (proj ≫ pY)) he'
      _ = (j ≫ t) ≫ (l ≫ (proj ≫ pY)) := Category.assoc _ _ _
      _ = (j ≫ t) ≫ (q ≫ (cA ≫ v i)) := congrArg ((j ≫ t) ≫ ·) hLY
      _ = ((j ≫ t) ≫ q) ≫ (cA ≫ v i) := (Category.assoc _ _ _).symm
      _ = (q0 ≫ cZero) ≫ (cA ≫ v i) := congrArg (· ≫ (cA ≫ v i)) hQ
      _ = q0 ≫ ((cZero ≫ cA) ≫ v i) := by simp only [Category.assoc]
      _ = _ := by rw [hCancel,Category.id_comp]
  let _ : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion) Hleg
    (inferInstance : IsOpenImmersion U.ι)
  let _ : IsOpenImmersion (jb i) := actual_surface_affine_parameter_open_immersion (v := v i) (π := π) (hv := hv i)
  let _ : IsOpenImmersion b := by
    change IsOpenImmersion ((e.hom ≫ a.hom) ≫ pullback.snd l (Ipre).subschemeι)
    infer_instance
  have hU : U = (jb i).opensRange :=
    actual_first_center_affine_range_is_opensRange (v := v i) (π := π) (hv := hv i)
  have hRj : (jb i).opensRange = pY ⁻¹ᵁ (v i).opensRange := by
    calc
      (jb i).opensRange = (HC.isoPullback.hom ≫ pullback.fst pY (v i)).opensRange :=
        (opensRange_eq_of_hom_eq _ _ HC.isoPullback_hom_fst).symm
      _ = (pullback.fst pY (v i)).opensRange :=
        Scheme.Hom.opensRange_comp_of_isIso _ _
      _ = _ := Scheme.Hom.opensRange_pullbackFst (f := v i) (g := pY)
  have hRl : l.opensRange = proj ⁻¹ᵁ U := by
    calc
      l.opensRange = (Hleg.isoPullback.hom ≫ pullback.snd U.ι proj).opensRange :=
        (opensRange_eq_of_hom_eq _ _ Hleg.isoPullback_hom_snd).symm
      _ = (pullback.snd U.ι proj).opensRange := Scheme.Hom.opensRange_comp_of_isIso _ _
      _ = proj ⁻¹ᵁ U.ι.opensRange := Scheme.Hom.opensRange_pullbackSnd (f := U.ι) (g := proj)
      _ = _ := congrArg (fun O : (Xb).Opens => proj ⁻¹ᵁ O) U.opensRange_ι
  have hRb : b.opensRange = u ⁻¹ᵁ (v i).opensRange := by
    change ((e.hom ≫ a.hom) ≫ pullback.snd l (Ipre).subschemeι).opensRange =
      ((Ipre).subschemeι ≫ (proj ≫ pY)) ⁻¹ᵁ (v i).opensRange
    rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.opensRange_pullbackSnd,hRl,hU,hRj,
      Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage]
  refine ⟨b,?_,inferInstance⟩
  exact IsOpenImmersion.isPullback q0 b (v i) u hProj hRb.symm

end
end BiranII.OriginalFirstPrebaseStrictNativeChart
