import BiranIIOriginalFirstPrebaseExceptionalProjectiveChartSquare
import BiranIIOriginalFirstPrebaseStrictSurfaceOnNativeAxis
import BiranIIProjectiveLabelledHyperplaneAwayKernel
import BiranIIProjectiveLabelledHyperplaneIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

/-! Genuine scheme ideal comparison on the original E_i's two variable
arms: same τ numerator and same original affine arrows. -/
namespace BiranII.OriginalFirstPrebaseAttachingHyperplaneOnAxis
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

local notation "Wb" => (originalAbsoluteFirstCenterOffSupport (π := π) I)
local notation "Ub" => (fun (i : ι) => Subtype.val (originalFirstCenterAffineRange
  (v := v i) (π := π) (hv := hv i)))
local notation "tag" i:arg => (FirstCenterTag.marked (U := Ub) (W := Wb) i)
local notation "Jb" i:arg => (originalFirstCenterChartIdeal
  (v := v i) (π := π) (hv := hv i) (I := I))

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)
local notation "sY" => (originalFirstPrebaseSurfaceZeroSection π)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



open BiranII.OriginalFirstPrebaseStrictSurfaceImage
open BiranII.OriginalFirstStandardReesZeroFibre
open BiranII.OriginalFirstPrebaseCoordinateCoeff BiranII.OriginalFirstPrebaseCoordinateCenter

open BiranII.OriginalFirstPrebaseExceptionalFibre
open BiranII.OriginalFirstPrebaseExceptionalFibreNativeOpen

local notation "emb" i:arg => (pullback.fst uY (p i) ≫ m₀)
local notation "imm" K:arg => (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)))

open BiranII.OriginalFirstPrebaseExceptionalOwnMarkedRees
open BiranII.NativeReesHomogeneousCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra



open BiranII.OriginalFirstPrebaseNativeExceptionalFullIdeal
open BiranII.NativeReesProjectiveAwayReadback
open HomogeneousLocalization


open BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
open BiranII.OriginalFirstPrebaseStrictSurfaceOnNativeAxis
open BiranII.OriginalFirstPrebaseSelectedAxisMembership
open BiranII.OriginalFirstNativeReesOverlapRatios
open BiranII.ProjectiveLabelledHyperplaneMap BiranII.ProjectiveLabelledHyperplaneAway
open BiranII.ProjectiveLabelledHyperplaneAwayKernel BiranII.ProjectiveLabelledHyperplaneIdeal

private theorem compare_closed_chart_ideal_pullbacks
    {B C D S T : Type u} [CommRing B] [CommRing C] [CommRing D] [CommRing S] [CommRing T]
    (r : B →+* C) (s : B →+* D)
    (f : S →+* C) (g : S →+* T)
    (h : Ideal.map r (RingHom.ker s) = Ideal.map f (RingHom.ker g)) :
    ((Spec.map (CommRingCat.ofHom s)).ker).comap (Spec.map (CommRingCat.ofHom r)) =
      ((Spec.map (CommRingCat.ofHom g)).ker).comap (Spec.map (CommRingCat.ofHom f)) := by
  rw [Scheme.Hom.ker_Spec_map, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
    Scheme.Hom.ker_Spec_map, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv]
  change Scheme.IdealSheafData.ofIdealTop
    ((Ideal.map r (RingHom.ker s)).map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom) =
    Scheme.IdealSheafData.ofIdealTop
    ((Ideal.map f (RingHom.ker g)).map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom)
  rw [h]

private theorem native_ratio_numerator_same
    {S : Type u} [CommRing S] (J : Ideal S)
    {x y z : S} (hx : x ∈ J) (hy : y ∈ J) (hz : z ∈ J) (h : y = z) :
    firstNativeReesRatio J hx hy = firstNativeReesRatio J hx hz := by
  subst z
  rfl

theorem actual_original_first_prebase_attaching_hyperplane_on_axis
    (hProper : IsProper Pu) (i : ι)
    (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (hEtale : Etale (Spec.map (CommRingCat.ofHom (AlgHom.toRingHom coord))))
    (b : pullback uY (p i) ⟶ Proj (Gri i)) (hb : b ≫ leg i = emb i) (axis : Fin 2) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : Option (Fin 2) → S := fun j => F (MvPolynomial.X j)
    let hJ : Ideal.span (Set.range x) = Jb i :=
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators (π := π) (p := p) (hbase := hbase)
        (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
    let H := Hi i (hx (some axis))
    let c : S →+* H := algebraMap S H
    let Jex : Ideal H := Ideal.map c (Jb i)
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let g : Proj (Gri i) ⟶ Proj GP :=
      nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
    let U : (pullback Pu z₀).Opens := uY ⁻¹ᵁ (sY ⁻¹ᵁ Wb)
    let Jreal := (U.ι ≫ m₀).ker.comap (emb i)
    let Jtarget := (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2))).ker
    ∃ e : Spec (CommRingCat.of (H ⧸ Jex)) ⟶ pullback uY (p i),
      IsPullback (imm Jex) e (std i (hx (some axis))) (emb i) ∧
      Jreal.comap e = (Jtarget.comap (b ≫ g)).comap e := by
  intro P S F x hJ hx H c Jex GP g U Jreal Jtarget
  let jvar : {j : Option (Fin 2) // j ≠ none} := ⟨some axis, Option.some_ne_none _⟩
  let q : H →+* H ⧸ Jex := Ideal.Quotient.mk Jex
  let θ := q.comp (nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hx (some axis))
  let j : Spec (CommRingCat.of (Away GP (MvPolynomial.X (some axis)))) ⟶ Proj GP :=
    Proj.awayι GP (MvPolynomial.X (some axis))
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k (some axis)))
      Nat.one_pos
  let η := projectiveLabelledHyperplaneAway (k := k) (none : Option (Fin 2)) jvar
  obtain ⟨e, He, Hp⟩ := actual_original_first_prebase_exceptional_projective_chart_square
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i coord hKer b hb (some axis)
  have Hp' : IsPullback (Spec.map (CommRingCat.ofHom θ)) e j (b ≫ g) := Hp
  let hτ := actual_first_center_chart_tau_mem (π := π) (p := p) (hbase := hbase)
    (i := i) (v := v i) (hv := hv i) (I := I) (hI := hI) (avoid := avoid i) (hp := owns i)
  let r : H := firstNativeReesRatio (Jb i) (hx (some axis)) hτ
  let B : Ideal H := Ideal.span ({r} : Set H)
  have hAxis : ((U.ι ≫ m₀).ker).comap (std i (hx (some axis))) = (imm B).ker :=
    actual_original_first_prebase_strict_surface_on_native_axis
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) hProper i coord hKer hEtale axis
  have hHyp : Jtarget.comap j = (Spec.map (CommRingCat.ofHom η)).ker :=
    projective_labelled_hyperplane_ideal_on_surviving_chart (k := k)
      (none : Option (Fin 2)) jvar
  have hη : RingHom.ker η =
      Ideal.span ({TauCeti.MvPolynomial.awayXRatio (R := k) (some axis) none} :
        Set (Away GP (MvPolynomial.X (some axis)))) :=
    (projective_labelled_hyperplane_away_kernel (k := k) (none : Option (Fin 2)) jvar).2
  have ht : x none = (Polynomial.X : S) := actual_original_first_prebase_coordinate_parameter coord
  have hr : θ (TauCeti.MvPolynomial.awayXRatio (R := k) (some axis) none) = q r := by
    change q (nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hx (some axis)
      (TauCeti.MvPolynomial.awayXRatio (R := k) (some axis) none)) = q r
    rw [native_rees_projective_away_map_ratio]
    exact congrArg q (native_ratio_numerator_same (Jb i) (hx (some axis)) (hx none) hτ ht)
  have hR : Ideal.map q (RingHom.ker (Ideal.Quotient.mk B)) = Ideal.map θ (RingHom.ker η) := by
    rw [Ideal.mk_ker, hη, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, hr]
  refine ⟨e, He, ?_⟩
  change (((U.ι ≫ m₀).ker).comap (emb i)).comap e = (Jtarget.comap (b ≫ g)).comap e
  rw [← Scheme.IdealSheafData.comap_comp ((U.ι ≫ m₀).ker) e (emb i), ← He.w,
    Scheme.IdealSheafData.comap_comp ((U.ι ≫ m₀).ker) (imm Jex) (std i (hx (some axis))), hAxis,
    ← Scheme.IdealSheafData.comap_comp Jtarget e (b ≫ g), ← Hp'.w,
    Scheme.IdealSheafData.comap_comp Jtarget (Spec.map (CommRingCat.ofHom θ)) j, hHyp]
  exact compare_closed_chart_ideal_pullbacks q (Ideal.Quotient.mk B) θ η hR

end
end BiranII.OriginalFirstPrebaseAttachingHyperplaneOnAxis
