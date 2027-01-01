import EPICobleReesSeparatorCutMap
import BiranIIProjField

/-! The two maps between genuine localized Rees charts of the same
extended center. The chart indices differ by multiplication by the
literal separator, so their ideals agree only after cutting. -/
namespace EPI.CobleReesSeparatorCut
open BiranII
noncomputable section

universe u
variable {R : Type u} [CommRing R] [IsDomain R]

structure Comparison (I P : Ideal R) (a : actualReesIndex I) (b : actualReesIndex P) (s : R) : Prop where
  separator_ne : s ≠ 0
  generator_eq : a.val = s * b.val
  center_eq : I.map (algebraMap R (Localization.Away s)) =
    P.map (algebraMap R (Localization.Away s))

omit [IsDomain R] in
private theorem read_center_eq {D : Type u} [CommRing D] (I P : Ideal R) (s : R)
    (h : I.map (algebraMap R (Localization.Away s)) =
      P.map (algebraMap R (Localization.Away s)))
    (c : R →+* D) (hc : IsUnit (c s)) : I.map c = P.map c := by
  let q : Localization.Away s →+* D := IsLocalization.Away.lift s hc
  let j : R →+* Localization.Away s := algebraMap _ _
  have hq : q.comp j = c := RingHom.ext (IsLocalization.Away.lift_eq s hc)
  calc
    I.map c = (I.map j).map q :=
      (congrArg (fun f : R →+* D => I.map f) hq.symm).trans (Ideal.map_map j q).symm
    _ = (P.map j).map q := congrArg (Ideal.map q) h
    _ = P.map c :=
      (Ideal.map_map j q).trans (congrArg (fun f : R →+* D => P.map f) hq)

omit [IsDomain R] in
theorem coefficient_unit (I : Ideal R) (a : actualReesIndex I) (s : R) :
    IsUnit (coefficient I a s s) :=
  IsLocalization.Away.algebraMap_isUnit (S := Cut I a s) (algebraMap R (actualReesChart I a) s)

omit [IsDomain R] in
theorem coefficient_principal (I : Ideal R) (a : actualReesIndex I) (s : R) :
    I.map (coefficient I a s) = Ideal.span {coefficient I a s a.val} := by
  let c : R →+* actualReesChart I a := algebraMap _ _
  let j := includeChart I a s
  have h : I.map c = Ideal.span {c a.val} := actualReesChart_ideal_principal I a
  change I.map (j.comp c) = Ideal.span {j (c a.val)}
  rw [← Ideal.map_map, h, Ideal.map_span, Set.image_singleton]

private theorem chart_domain (I : Ideal R) (a : actualReesIndex I) :
    IsDomain (actualReesChart I a) :=
  Function.Injective.isDomain
    (projFieldMap I (FractionRing R) a).toRingHom
    (projFieldMap_injective I (FractionRing R) a)

theorem coefficient_injective (I : Ideal R) (a : actualReesIndex I) (s : R) (hs : s ≠ 0) :
    Function.Injective (coefficient I a s) := by
  let B := actualReesChart I a
  let _ : IsDomain B := chart_domain I a
  let c : R →+* B := algebraMap _ _
  have hc : Function.Injective c := actualReesChart_coeff_injective I a
  have hn : c s ≠ 0 := fun h => hs (hc (h.trans (map_zero c).symm))
  exact (IsLocalization.injective (Cut I a s)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)).comp hc

theorem cut_domain (I : Ideal R) (a : actualReesIndex I) (s : R) (hs : s ≠ 0) :
    IsDomain (Cut I a s) := by
  let B := actualReesChart I a
  let _ : IsDomain B := chart_domain I a
  let c : R →+* B := algebraMap _ _
  have hc : Function.Injective c := actualReesChart_coeff_injective I a
  have hn : c s ≠ 0 := fun h => hs (hc (h.trans (map_zero c).symm))
  exact IsLocalization.Away.isDomain (S := Cut I a s) hn

theorem coefficient_regular (I : Ideal R) (a : actualReesIndex I) (s x : R)
    (hs : s ≠ 0) (hx : x ≠ 0) : IsLeftRegular (coefficient I a s x) := by
  let _ : IsDomain (Cut I a s) := cut_domain I a s hs
  let f := coefficient I a s
  have hf : Function.Injective f := coefficient_injective I a s hs
  exact (IsRegular.of_ne_zero (fun h : f x = 0 => hx (hf (h.trans (map_zero f).symm)))).left

omit [IsDomain R] in
private theorem generator_units {D : Type u} [CommRing D] (f : R →+* D) (s x y : R)
    (h : x = s*y) (hs : IsUnit (f s)) :
    Ideal.span {f x} = Ideal.span {f y} := by
  rw [h,map_mul]
  exact Ideal.span_singleton_mul_left_unit hs (f y)

variable {I P : Ideal R} {a : actualReesIndex I} {b : actualReesIndex P} {s : R}

omit [IsDomain R] in
private theorem forward_principal (H : Comparison I P a b s) :
    I.map (coefficient P b s) ≤ Ideal.span {coefficient P b s a.val} := by
  let c := coefficient P b s
  let hc := coefficient_unit P b s
  exact ((read_center_eq I P s H.center_eq c hc).trans
    ((coefficient_principal P b s).trans
      (generator_units c s a.val b.val H.generator_eq hc).symm)).le

omit [IsDomain R] in
private theorem backward_principal (H : Comparison I P a b s) :
    P.map (coefficient I a s) ≤ Ideal.span {coefficient I a s b.val} := by
  let c := coefficient I a s
  let hc := coefficient_unit I a s
  exact ((read_center_eq I P s H.center_eq c hc).symm.trans
    ((coefficient_principal I a s).trans
      (generator_units c s a.val b.val H.generator_eq hc))).le

def compareForward (H : Comparison I P a b s) : Cut I a s →+* Cut P b s :=
  lift I a s (coefficient P b s) (forward_principal H)
    (coefficient_regular P b s a.val H.separator_ne a.property.2) (coefficient_unit P b s)

def compareBackward (H : Comparison I P a b s) : Cut P b s →+* Cut I a s :=
  lift P b s (coefficient I a s) (backward_principal H)
    (coefficient_regular I a s b.val H.separator_ne b.property.2) (coefficient_unit I a s)

variable (H : Comparison I P a b s)

theorem compareForward_coeff (x : R) :
    compareForward H (coefficient I a s x) = coefficient P b s x :=
  lift_coeff _ _ _ _ _ _ _ x

theorem compareBackward_coeff (x : R) :
    compareBackward H (coefficient P b s x) = coefficient I a s x :=
  lift_coeff _ _ _ _ _ _ _ x

end
end EPI.CobleReesSeparatorCut
