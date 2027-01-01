import BiranIIOriginalFirstPrebaseExceptionalProjectiveMap
import BiranIIOriginalFirstPrebaseNativeExceptionalFullIdeal
import BiranIIOriginalFirstPrebaseExceptionalFibreNativeOpen
import BiranIINativeReesProjectiveAwayReadback

/-! Exact Cartesian restriction of the true canonical E_i→Proj map to
each same-labelled native exceptional open; no gluing by analogy. -/
namespace BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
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

variable (hI : I = ⨅ i, (originalSurfaceZeroRosterMark (π := π) (p := p) (hbase := hbase) i).ker)
variable (avoid : ∀ i l, l ≠ i → Disjoint (Set.range (v i)) (Set.range (p l)))
variable (owns : ∀ i, Set.range (p i) ⊆ Set.range (v i))

local notation "Zb" => (originalFirstGluedRees (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "proj" => (originalFirstGluedToProduct (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "leg" i:arg => (originalFirstGluedChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
      (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns) (tag i))
local notation "Gri" i:arg => (grade (Jb i))
local notation "Hi" i:arg h:arg => (HomogeneousLocalization.Away (Gri i) (reesAlgebra.monomialDegreeOne h))
local notation "tauι" i:arg h:arg => (Proj.awayι (Gri i) (reesAlgebra.monomialDegreeOne h)
  (reesAlgebra.monomialDegreeOne_mem_grade h) (by decide : 0 < (1 : ℕ)))

local notation "Pu" => (originalGluedFirstToParameter (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))
local notation "std" => (originalFirstGluedStandardReesChart (π := π) (A := A) (v := v) (hv := hv) (I := I)
  (p := p) (hbase := hbase) (hI := hI) (avoid := avoid) (owns := owns))

open BiranII.OriginalFirstPrebaseSurfaceZeroSection

local notation "z₀" => (parameterZero (k := k))
local notation "m₀" => (pullback.fst Pu z₀)


open BiranII.OriginalSurfaceAffineLabel BiranII.OriginalAbsoluteAffineTauCenter
open BiranII.OriginalFirstPrebaseSelectedAxisMembership BiranII.OriginalFirstPrebaseAxesExceptionalIdeal

local notation "ρi" i:arg => (originalSurfaceAffinePointCoeff
  (v := v i) (p := p i) (π := π) (hp := owns i) (hv := hv i) (hpk := hbase i))


open BiranII.OriginalFirstPrebaseAbsoluteZeroSurfaceCartesian

local notation "uY" => (originalFirstPrebaseAbsoluteZeroToSurface (π := π) (A := A)
  (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
  (hI := hI) (avoid := avoid) (owns := owns))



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

private theorem attach_to_actual_local_chart
    {Q H E M X : Scheme.{u}} (q : Q ⟶ H) (e : Q ⟶ E)
    (β : H ⟶ M) (b : E ⟶ M) (l : M ⟶ X) (m : E ⟶ X)
    [Mono l] (hb : b ≫ l = m) (Hbig : IsPullback q e (β ≫ l) m) :
    IsPullback q e β b := by
  let idE : E ⟶ E := 𝟙 E
  let _ : IsIso idE := inferInstanceAs (IsIso (𝟙 E))
  have hB : CommSq b idE l m := ⟨hb.trans (Category.id_comp m).symm⟩
  have Hbot : IsPullback b idE l m := IsPullback.of_vert_isIso_mono hB
  have hTop : q ≫ β = e ≫ b := by
    apply (cancel_mono l).mp
    rw [Category.assoc, Category.assoc, hb]
    exact Hbig.w
  have hId : e ≫ idE = e := Category.comp_id e
  have Hb : IsPullback q (e ≫ idE) (β ≫ l) m := hId.symm ▸ Hbig
  exact Hb.of_bot hTop Hbot

private theorem opensRange_of_actual_square
    {Q H E M : Scheme.{u}} (q : Q ⟶ H) (e : Q ⟶ E)
    (β : H ⟶ M) (b : E ⟶ M) [IsOpenImmersion β] [IsOpenImmersion e]
    (H : IsPullback q e β b) :
    e.opensRange = b ⁻¹ᵁ β.opensRange := by
  calc
    e.opensRange = (H.isoPullback.inv ≫ e).opensRange :=
      (Scheme.Hom.opensRange_comp_of_isIso H.isoPullback.inv e).symm
    _ = (pullback.snd β b).opensRange := by
      apply TopologicalSpace.Opens.ext
      rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange, H.isoPullback_inv_snd]
    _ = b ⁻¹ᵁ β.opensRange := Scheme.Hom.opensRange_pullbackSnd β b

theorem actual_original_first_prebase_exceptional_projective_chart_square
    (i : ι) (coord : MvPolynomial (Fin 2) k →ₐ[k] A i)
    (hKer : RingHom.ker (AlgHom.toRingHom (ρi i)) =
      Ideal.span (Set.range fun a : Fin 2 => coord (MvPolynomial.X a)))
    (b : pullback uY (p i) ⟶ Proj (Gri i)) (hb : b ≫ leg i = emb i)
    (a : Option (Fin 2)) :
    let P := MvPolynomial (Option (Fin 2)) k
    let S := Polynomial (A i)
    let F : P →+* S := originalFirstPrebaseCoordinateCoeff coord
    let x : Option (Fin 2) → S := fun j => F (MvPolynomial.X j)
    let hJ : Ideal.span (Set.range x) = Jb i :=
      BiranII.OriginalFirstPrebaseThreeChartCover.actual_original_first_prebase_three_generators (π := π) (p := p) (hbase := hbase)
        (i := i) (v := v i) (hv := hv i) (I := I)
        (hI := hI) (avoid := avoid i) (hp := owns i) coord hKer
    let hx : ∀ a, x a ∈ Jb i := fun a => hJ ▸ Ideal.subset_span ⟨a, rfl⟩
    let H := Hi i (hx a)
    let c : S →+* H := algebraMap S H
    let Jex : Ideal H := Ideal.map c (Jb i)
    let GP := MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k
    let j : Spec (CommRingCat.of (Away GP (MvPolynomial.X a))) ⟶ Proj GP :=
      Proj.awayι GP (MvPolynomial.X a)
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k a)) Nat.one_pos
    let g : Proj (Gri i) ⟶ Proj GP :=
      nativeReesProjectiveCoordinates (algebraMap k S) (Jb i) x hx hJ
    let ψ := (Ideal.Quotient.mk Jex).comp
      (nativeReesProjectiveAwayMap (algebraMap k S) (Jb i) x hx a)
    ∃ e : Spec (CommRingCat.of (H ⧸ Jex)) ⟶ pullback uY (p i),
      IsPullback (imm Jex) e (std i (hx a)) (emb i) ∧
      IsPullback (Spec.map (CommRingCat.ofHom ψ)) e j (b ≫ g) := by
  intro P S F x hJ hx H c Jex GP j g ψ
  let l : Proj (Gri i) ⟶ Zb := leg i
  let U : (Xb).Opens := Ub i
  let aff : Spec (CommRingCat.of S) ⟶ U.toScheme :=
    originalFirstChartBaseFactor (v := v i) (π := π) (hv := hv i)
  let coeff : Proj (Gri i) ⟶ Spec (CommRingCat.of S) :=
    Proj.toSpecCoeff (R := S) (Gri i)
  have Hl : IsPullback (coeff ≫ aff) l U.ι proj :=
    actual_original_first_glued_chart_cartesian
      (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
      (hI := hI) (avoid := avoid) (owns := owns) (tag i)
  let _ : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    Hl (inferInstance : IsOpenImmersion U.ι)
  obtain ⟨κ, Hκ⟩ := actual_original_first_prebase_native_exceptional_full_ideal
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns) i (hx a)
  obtain ⟨e, He, _, hOpen⟩ := actual_original_first_prebase_exceptional_fibre_native_open
    (π := π) (A := A) (v := v) (hv := hv) (I := I) (p := p) (hbase := hbase)
    (hI := hI) (avoid := avoid) (owns := owns)
    i (hx a) (imm Jex) (Spec.map (CommRingCat.ofHom κ)) Hκ
  let β : Spec (CommRingCat.of H) ⟶ Proj (Gri i) := tauι i (hx a)
  have HB : IsPullback (imm Jex) e (β ≫ l) (emb i) := He
  have Hm : IsPullback (imm Jex) e β b :=
    attach_to_actual_local_chart (imm Jex) e β b l (emb i) hb HB
  let _ : IsOpenImmersion e := hOpen
  have hRange : e.opensRange = b ⁻¹ᵁ β.opensRange :=
    opensRange_of_actual_square (imm Jex) e β b Hm
  have hAway : β ≫ g =
      Spec.map (CommRingCat.ofHom (nativeReesProjectiveAwayMap
        (algebraMap k S) (Jb i) x hx a)) ≫ j :=
    native_rees_projective_away_map_square (algebraMap k S) (Jb i) x hx hJ a
  have hSquare : e ≫ (b ≫ g) = Spec.map (CommRingCat.ofHom ψ) ≫ j := by
    rw [← Category.assoc, ← Hm.w, Category.assoc, hAway,
      ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hOpenRange : (b ≫ g) ⁻¹ᵁ j.opensRange = e.opensRange := by
    rw [Scheme.Hom.comp_preimage, hRange]
    have hj : j.opensRange = Proj.basicOpen GP (MvPolynomial.X a) :=
      Proj.opensRange_awayι ..
    have hβ : β.opensRange = Proj.basicOpen (Gri i) (reesAlgebra.monomialDegreeOne (hx a)) :=
      Proj.opensRange_awayι ..
    rw [hj, hβ]
    exact congrArg (fun W => b ⁻¹ᵁ W)
      (native_rees_projective_coordinates_preimage (algebraMap k S) (Jb i) x hx hJ a)
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion
    (Proj.awayι GP (MvPolynomial.X a)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X k a)) Nat.one_pos))
  exact ⟨e, He, IsOpenImmersion.isPullback _ e j _ hSquare hOpenRange⟩

end
end BiranII.OriginalFirstPrebaseExceptionalProjectiveChartSquare
