import EPIMarkedDirection
import EPI.NormalArcLine
import EPIPaperICommonNormalDiskIdeal093

/-! Paper I, Section 2. The first jet of the actual power series disk and separation of the ten marked sections. -/

namespace EPI.Incidence.Coble.NormalPencil
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open EPI.Incidence.Marked hiding X
open TangentBase Transverse EPI.Incidence.Coble.Normal MarkedSlice Hartogs ProjectiveMarks
open Scheme.IdealSheafData
open PlaneBase BlowBase BlowCenter
open EPI.ExtRow EPI.ExtRow.Thickening
open EPI.ActualNormalConnecting EPI.ActualNormalConnecting.Realized
open EPIOneMarkedRees EPIShared.ActualAtSitesMatrix EPI.PolynomialJet
open scoped AlgebraicGeometry
attribute [local instance] Hartogs.over
universe u
variable {K : Type u} [Field K] {v : Ten → K × K}

section
/-! The same two-digit map that defines linear motion cuts out exactly the square of the origin. -/
variable (K)

def firstTerms (x y : K) : PowerSeries K :=
  PowerSeries.C x + PowerSeries.X * PowerSeries.C y

theorem read_terms (x y : K) : twoDigits K (firstTerms K x y) = jet x y := by
  change jet (PowerSeries.constantCoeff _) (PowerSeries.coeff (0+1) _) = _
  simp [firstTerms]

theorem first_onto : Function.Surjective (twoDigits K) := by
  intro a
  exact ⟨firstTerms K a.fst a.snd,read_terms K _ _⟩

theorem origin_kernel : RingHom.ker (PowerSeries.constantCoeff (R:=K)) =
    Ideal.span {PowerSeries.X} := by
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]

theorem first_kernel : RingHom.ker (twoDigits K) =
    RingHom.ker (PowerSeries.constantCoeff (R:=K)) ^ 2 := by
  rw [origin_kernel,Ideal.span_singleton_pow]
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,PowerSeries.X_pow_dvd_iff]
  constructor
  · intro hx n hn
    interval_cases n
    · simpa using (show PowerSeries.constantCoeff x = 0 from congrArg TrivSqZeroExt.fst hx)
    · exact congrArg TrivSqZeroExt.snd hx
  · intro hx
    apply TrivSqZeroExt.ext
    · change PowerSeries.constantCoeff x = 0
      simpa using hx 0 (by decide)
    · exact hx 1 (by decide)
end

section
/-! The first closed subscheme of the power series base and its marked origin. -/
variable (K)

abbrev zeroTime := ofRing (PowerSeries.constantCoeff (R:=K))
abbrev firstTime := ofRing (twoDigits K)

theorem first_closed : IsClosedImmersion (firstTime K) :=
  IsClosedImmersion.spec_of_surjective _ (first_onto K)

theorem first_square : (firstTime K).ker = (zeroTime K).ker ^ 2 := by
  rw [firstTime,zeroTime,ofRing,ofRing,Scheme.Hom.ker_Spec_map,Scheme.Hom.ker_Spec_map]
  change ofIdealTop (Ideal.map _ (RingHom.ker (twoDigits K))) =
    ofIdealTop (Ideal.map _ (RingHom.ker (PowerSeries.constantCoeff (R:=K)))) ^ 2
  rw [first_kernel,Ideal.map_pow,ofIdealTop_pow]

theorem first_origin : ofRing (Transverse.residue K) ≫ firstTime K = zeroTime K := by
  rw [firstTime,zeroTime,ofRing,ofRing,ofRing,← Spec.map_comp]
  rfl
end

section
/-! The conormal on a power series family is unchanged by the first-order restriction. -/
theorem thick_square {E F B U V Z : Scheme.{u}} (g : E ⟶ F) (k : F ⟶ B)
    (u : F ⟶ U) (p : B ⟶ V) (t : U ⟶ V) [IsClosedImmersion t]
    (sq : IsPullback k u p t) (r : E ⟶ Z) (s : Z ⟶ U) (a : Z ⟶ V)
    (h : g ≫ u = r ≫ s) (e₀ : s ≫ t = a) (ht : t.ker = a.ker ^ 2) :
    k.ker ≤ (g ≫ k).ker ^ 2 := by
  have e : (g ≫ k) ≫ p = r ≫ a := by
    rw [Category.assoc,sq.w,← Category.assoc,h,Category.assoc,e₀]
  have b : a.ker.comap p ≤ (g ≫ k).ker := by
    rw [le_ker_iff_comap_eq_bot,← comap_comp,e,← le_ker_iff_comap_eq_bot]
    exact Scheme.Hom.le_ker_comp _ _
  rw [ker_eq_comap_of_isPullback t sq,ht,comap_pow]
  exact pow_le_pow_left₀ bot_le b 2

open Copies (SpecOf)
variable {E F B : Scheme.{u}} (g : E ⟶ F) (k : F ⟶ B)
  (u₁ : F ⟶ SpecOf (D K)) (p : B ⟶ SpecOf (PowerSeries K))
  (sq : IsPullback k u₁ p (firstTime K))
  (r : E ⟶ SpecOf K) (h : g ≫ u₁ = r ≫ ofRing (Transverse.residue K))
include sq

theorem disk_closed : IsClosedImmersion k :=
  MorphismProperty.of_isPullback (P:=@IsClosedImmersion) sq.flip (first_closed K)

include h in
theorem disk_square : k.ker ≤ (g ≫ k).ker ^ 2 := by
  have : IsClosedImmersion (firstTime K) := first_closed K
  exact thick_square g k u₁ p (firstTime K) sq r (ofRing (Transverse.residue K))
    (zeroTime K) h (first_origin K) (first_square K)

include h in
def disk_conormal [IsClosedImmersion g] :
    (Scheme.Modules.pullback (g ≫ k)).obj (g ≫ k).ker.sheaf ≅
      (Scheme.Modules.pullback g).obj g.ker.sheaf := by
  have := disk_closed k u₁ p sq
  exact conormalTrim g k (disk_square g k u₁ p sq r h)
end

section
/-! Lift the identical ten ordered sections to the entire power series base, remembering all three fibres. -/
variable (v) (w : Motion K)

def arcSites (i : Ten) : PowerSeries K × PowerSeries K :=
  (firstTerms K (v i).1 (w i 0), firstTerms K (v i).2 (w i 1))

abbrev diskMarks := coordinates (arcSites v w)

theorem arc_generic {L : Type u} [Field L] (σ : PowerSeries K →+* L) :
    PlaneBase.change σ (diskMarks v w) = coordinates (linearArc σ v w) := by
  funext i j
  fin_cases j <;> rfl

theorem arc_first : PlaneBase.change (twoDigits K) (diskMarks v w) = TangentBase.first v w := by
  funext i j
  fin_cases j <;> exact read_terms K _ _

theorem arc_special :
    PlaneBase.change (PowerSeries.constantCoeff (R:=K)) (diskMarks v w) = coordinates v := by
  funext i j
  fin_cases j
  · change PowerSeries.constantCoeff (firstTerms K _ _) = _
    simp [firstTerms]
    rfl
  · change PowerSeries.constantCoeff (firstTerms K _ _) = _
    simp [firstTerms]
    rfl

theorem arc_separated (d : Function.Injective v) : Separated (diskMarks v w) := by
  intro i j t
  obtain ⟨l,h⟩ := separate d t
  refine ⟨l,PowerSeries.isUnit_iff_constantCoeff.mpr ?_⟩
  rw [map_sub]
  have f (a : Ten) : PowerSeries.constantCoeff (diskMarks v w a l) = coordinates v a l :=
    congrFun (congrFun (arc_special v w) a) l
  rw [f,f]
  exact h
end

end
end EPI.Incidence.Coble.NormalPencil
