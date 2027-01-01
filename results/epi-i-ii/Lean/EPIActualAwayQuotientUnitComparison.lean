import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-! If the separator is already a unit on the actual closed quotient,
inverting it before cutting out the closed ideal does not change that
quotient. Both coefficient maps are retained. -/
noncomputable section
namespace EPI.ActualAwayQuotientUnitComparison

universe u
set_option autoImplicit false

variable {R : Type u} [CommRing R] (I : Ideal R) (s : R)
private abbrev L := Localization.Away s
private abbrev j : R →+* L s := algebraMap R (L s)
private abbrev J := I.map (j s)

private def down (hs : IsUnit (Ideal.Quotient.mk I s)) : L s →+* R ⧸ I :=
  IsLocalization.Away.lift (g := Ideal.Quotient.mk I) (S := L s) s hs

private theorem down_coeff (hs : IsUnit (Ideal.Quotient.mk I s)) (r : R) :
    down I s hs (j s r) = Ideal.Quotient.mk I r :=
  IsLocalization.Away.lift_eq (g := Ideal.Quotient.mk I) (S := L s) s hs r

private theorem kill_map (hs : IsUnit (Ideal.Quotient.mk I s)) : J I s ≤ (down I s hs).ker := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  apply RingHom.mem_ker.mpr
  exact (down_coeff I s hs r).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hr)

private def qdown (hs : IsUnit (Ideal.Quotient.mk I s)) : (L s ⧸ J I s) →+* R ⧸ I :=
  Ideal.Quotient.lift (J I s) (down I s hs) fun _ hr => RingHom.mem_ker.mp (kill_map I s hs hr)

private def qup : R ⧸ I →+* L s ⧸ J I s :=
  Ideal.quotientMap (J I s) (j s) (fun _ hr => Ideal.mem_map_of_mem (j s) hr)

private theorem qdown_mk (hs : IsUnit (Ideal.Quotient.mk I s)) (r : L s) :
    qdown I s hs (Ideal.Quotient.mk (J I s) r) = down I s hs r :=
  Ideal.Quotient.lift_mk _ _ _

private theorem qup_mk (r : R) :
    qup I s (Ideal.Quotient.mk I r) = Ideal.Quotient.mk (J I s) (j s r) :=
  Ideal.quotientMap_mk

private theorem qup_down (hs : IsUnit (Ideal.Quotient.mk I s)) :
    (qup I s).comp (down I s hs) = Ideal.Quotient.mk (J I s) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  apply RingHom.ext
  intro r
  change qup I s (down I s hs (j s r)) = Ideal.Quotient.mk (J I s) (j s r)
  exact (congrArg (qup I s) (down_coeff I s hs r)).trans (qup_mk I s r)

/-- The canonical original quotient readback after a harmless separator cut. -/
def actualAwayQuotientEquiv (hs : IsUnit (Ideal.Quotient.mk I s)) :
    (L s ⧸ J I s) ≃+* R ⧸ I where
  toFun := qdown I s hs
  invFun := qup I s
  left_inv := by
    intro y
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (I := J I s) y
    exact (congrArg (qup I s) (qdown_mk I s hs r)).trans
      (RingHom.congr_fun (qup_down I s hs) r)
  right_inv := by
    intro y
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
    exact (congrArg (qdown I s hs) (qup_mk I s r)).trans
      ((qdown_mk I s hs (j s r)).trans (down_coeff I s hs r))
  map_add' := (qdown I s hs).map_add
  map_mul' := (qdown I s hs).map_mul

theorem actualAwayQuotientEquiv_coeff (hs : IsUnit (Ideal.Quotient.mk I s)) (r : R) :
    actualAwayQuotientEquiv I s hs (Ideal.Quotient.mk (J I s) (j s r)) =
      Ideal.Quotient.mk I r := by
  change qdown I s hs (Ideal.Quotient.mk (J I s) (j s r)) = _
  exact (qdown_mk I s hs (j s r)).trans (down_coeff I s hs r)

end EPI.ActualAwayQuotientUnitComparison
