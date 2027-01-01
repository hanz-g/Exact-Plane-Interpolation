import TauCeti.RingTheory.Ideal.AffineBlowup.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.FormallyEtale
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! I, 2.6. Lifting a derivation to the affine Rees blowup, the exact tangent sequence and the transition on the exceptional divisor. -/

namespace EPI.Incidence.NormalDirections.BlowChart
noncomputable section
set_option autoImplicit false
open TrivSqZeroExt
open scoped Classical
variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]

section
/-! Paper I, Proposition 2.6. Dual-number lifting on the affine blowup of a pair. -/
variable (x y : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]

/-- The affine chart of the actual Rees blowup adjoining y/x. -/
abbrev Chart := (Ideal.span ({x,y} : Set A)).affineBlowup x S

abbrev down : A →+* Chart x y S := algebraMap A (Chart x y S)

def ratio : Chart x y S :=
  ⟨TauCeti.Localization.divBy y x,Ideal.divBy_mem_affineBlowup
    (Ideal.subset_span (by simp : y ∈ ({x,y} : Set A)))⟩

theorem mul_ratio : down x y S x * ratio x y S = down x y S y :=
  Ideal.algebraMap_mul_algHom_divBy (AlgHom.id A (Chart x y S))
    (Ideal.subset_span (by simp : y ∈ ({x,y} : Set A)))

theorem pivot_regular : IsLeftRegular (down x y S x) :=
  Ideal.isRegular_algebraMap_affineBlowup.1

theorem chart_ext {f g : Chart x y S →+* B}
    (e : ∀ a, f (down x y S a) = g (down x y S a))
    (hx : IsLeftRegular (f (down x y S x))) : f = g := by
  let u := f.comp (down x y S)
  let := u.toAlgebra
  let a : Chart x y S →ₐ[A] B := { f with commutes' := fun _ => rfl }
  let b : Chart x y S →ₐ[A] B := { g with commutes' := fun z => (e z).symm }
  have eq : a = b := Ideal.affineBlowup_algHom_ext (show IsLeftRegular (algebraMap A B x) from hx)
  exact congrArg AlgHom.toRingHom eq

theorem chart_lift (u : A →+* B) (hx : IsLeftRegular (u x)) (hy : u x ∣ u y) :
    ∃! f : Chart x y S →+* B, ∀ a, f (down x y S a) = u a := by
  let := u.toAlgebra
  have h : Ideal.map u (Ideal.span ({x,y} : Set A)) ≤ Ideal.span {u x} := by
    rw [Ideal.map_span,Ideal.span_le]
    rintro _ ⟨z,hz,rfl⟩
    change u z ∈ Ideal.span {u x}
    rw [Ideal.mem_span_singleton]
    rcases hz with rfl|hz
    · exact dvd_refl _
    · rw [Set.mem_singleton_iff] at hz
      exact hz.symm ▸ hy
  let m : Chart x y S →ₐ[A] B :=
    Ideal.affineBlowupLift _ x S (show Ideal.map (algebraMap A B)
      (Ideal.span ({x,y} : Set A)) ≤ Ideal.span {algebraMap A B x} from h) hx
  refine ⟨m.toRingHom,fun a => m.commutes a,?_⟩
  intro f hf
  exact chart_ext x y S (fun a => (hf a).trans (m.commutes a).symm) (by rw [hf]; exact hx)

/-- A regular function remains regular after an arbitrary first-order
variation. This is where regularity, rather than inversion of x, is used. -/
theorem dual_regular (a : DualNumber B) (h : IsLeftRegular a.fst) :
    IsLeftRegular a := by
  intro b c e
  have hf : b.fst = c.fst := h (congrArg TrivSqZeroExt.fst e)
  have hs := congrArg TrivSqZeroExt.snd e
  change (a * b).snd = (a * c).snd at hs
  rw [DualNumber.snd_mul,DualNumber.snd_mul,hf] at hs
  exact TrivSqZeroExt.ext hf (h (add_right_cancel hs))

theorem dual_divides (a b : DualNumber B) (t : B)
    (h : IsLeftRegular a.fst) (ht : a.fst * t = b.fst) :
    a ∣ b ↔ a.fst ∣ b.snd - a.snd * t := by
  constructor
  · rintro ⟨w,e⟩
    have ew : w.fst = t := h ((congrArg TrivSqZeroExt.fst e).symm.trans ht.symm)
    refine ⟨w.snd,?_⟩
    rw [e,DualNumber.snd_mul,ew,add_sub_cancel_right]
  · rintro ⟨z,hz⟩
    let w : DualNumber B := ⟨t,z⟩
    refine ⟨w,TrivSqZeroExt.ext ht.symm ?_⟩
    rw [DualNumber.snd_mul]
    exact (sub_eq_iff_eq_add.mp hz)
end

section
/-! Paper I, Proposition 2.6. The exact criterion to lift along a chart of the Rees blowup. -/
variable (x y : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]

/-- The projection to the central fiber of a dual-number ring. -/
abbrev center (T : Type*) [CommRing T] : DualNumber T →+* T :=
  (TrivSqZeroExt.fstHom T T T).toRingHom

theorem chart_center (u : A →+* DualNumber B) (f : Chart x y S →+* B)
    (hf : ∀ a, (u a).fst = f (down x y S a)) (hx : IsLeftRegular (u x).fst)
    (g : Chart x y S →+* DualNumber B) (hg : ∀ a, g (down x y S a) = u a) :
    ∀ z, (g z).fst = f z := by
  have e : (center B).comp g = f := by
    apply chart_ext x y S
    · intro a
      rw [RingHom.comp_apply,hg]
      exact hf a
    · rw [RingHom.comp_apply,hg]
      exact hx
  exact fun z => DFunLike.congr_fun e z

/-- The lifting obstruction is the single exceptional residue of
dy minus the slope times dx. The statement permits restriction to
any ring over the chart on which the exceptional equation is regular. -/
theorem chart_lift_iff (u : A →+* DualNumber B) (f : Chart x y S →+* B)
    (hf : ∀ a, (u a).fst = f (down x y S a)) (hx : IsLeftRegular (u x).fst) :
    (∃! g : Chart x y S →+* DualNumber B,
      (∀ a, g (down x y S a) = u a) ∧ ∀ z, (g z).fst = f z) ↔
      (u x).fst ∣ (u y).snd - (u x).snd * f (ratio x y S) := by
  have ht : (u x).fst * f (ratio x y S) = (u y).fst := by
    rw [hf,hf,← map_mul,mul_ratio]
  rw [← dual_divides _ _ _ hx ht]
  constructor
  · rintro ⟨g,⟨hg,_⟩,_⟩
    exact ⟨g (ratio x y S),by rw [← hg,← hg,← map_mul,mul_ratio]⟩
  · intro hy
    obtain ⟨g,hg,unique⟩ := chart_lift x y S u (dual_regular _ hx) hy
    exact ⟨g,⟨hg,chart_center x y S u f hf hx g hg⟩,fun h e => unique h e.1⟩

theorem lift_slope (g : Chart x y S →+* DualNumber B) :
    (g (down x y S x)).fst * (g (ratio x y S)).snd =
      (g (down x y S y)).snd - (g (down x y S x)).snd * (g (ratio x y S)).fst := by
  rw [← mul_ratio,map_mul,DualNumber.snd_mul,add_sub_cancel_right]
end

section
/-! Paper I, Proposition 2.6. Dual-number variations with values in a ring on the chart. -/
variable [Algebra K A] [Algebra A B] [Algebra K B]

def vary (D : Derivation K A B) : A →+* DualNumber B where
  toFun a := ⟨algebraMap A B a,D a⟩
  map_one' := TrivSqZeroExt.ext (map_one _) D.map_one_eq_zero
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero D)
  map_add' a b := TrivSqZeroExt.ext (map_add _ a b) (map_add D a b)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul _ a b) ?_
    change D (a*b) = algebraMap A B a * D b + D a * algebraMap A B b
    rw [D.leibniz,Algebra.smul_def,Algebra.smul_def,mul_comm (algebraMap A B b)]

theorem vary_injective :
    Function.Injective (vary (K := K) (A := A) (B := B)) := by
  intro D E e
  exact DFunLike.ext D E fun a => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e a)

variable [IsScalarTower K A B]

def differentiate (g : A →+* DualNumber B) (hf : ∀ z, (g z).fst = algebraMap A B z)
    (hg : ∀ c, (g (algebraMap K A c)).snd = 0) : Derivation K A B where
  toFun a := (g a).snd
  map_add' a b := by rw [map_add,snd_add]
  map_smul' c a := by
    change (g (c • a)).snd = c • (g a).snd
    rw [Algebra.smul_def,map_mul,DualNumber.snd_mul,hg,zero_mul,add_zero,hf,
      ← IsScalarTower.algebraMap_apply K A B,Algebra.smul_def]
  map_one_eq_zero' := by
    change (g 1).snd = 0
    rw [map_one,snd_one]
  leibniz' a b := by
    change (g (a*b)).snd = a • (g b).snd + b • (g a).snd
    rw [map_mul,DualNumber.snd_mul,hf,hf,Algebra.smul_def,Algebra.smul_def,
      mul_comm (algebraMap A B b)]

theorem vary_differentiate (g : A →+* DualNumber B) (hf : ∀ z, (g z).fst = algebraMap A B z)
    (hg : ∀ c, (g (algebraMap K A c)).snd = 0) :
    vary (differentiate g hf hg) = g :=
  DFunLike.ext _ _ fun a => TrivSqZeroExt.ext (hf a).symm rfl
end

section
/-! Paper I, Proposition 2.6. Exact tangent image on a genuine affine blowup chart. -/
variable (x y : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]
  [Algebra K A] [Algebra A B] [Algebra K B] [Algebra K (Chart x y S)]
  [Algebra (Chart x y S) B] [IsScalarTower K A (Chart x y S)]
  [IsScalarTower A (Chart x y S) B]

theorem vary_comp (E : Derivation K (Chart x y S) B) (a : A) :
    vary E (down x y S a) = vary (E.compAlgebraMap A) a :=
  TrivSqZeroExt.ext (IsScalarTower.algebraMap_apply A (Chart x y S) B a).symm rfl

theorem differential_injective (hx : IsLeftRegular (algebraMap A B x)) :
    Function.Injective (fun E : Derivation K (Chart x y S) B => E.compAlgebraMap A) := by
  intro D E he
  change D.compAlgebraMap A = E.compAlgebraMap A at he
  apply vary_injective
  apply chart_ext x y S
  · intro a
    rw [vary_comp,vary_comp,he]
  · rw [vary_comp]
    exact dual_regular _ hx

variable [IsScalarTower K (Chart x y S) B]

/-- Exact tangent image on a pair chart. B may be the ring of the
chart itself or a restriction on which the pivot remains regular. -/
theorem lift_derivation_iff (hx : IsLeftRegular (algebraMap A B x)) (D : Derivation K A B) :
    (∃! E : Derivation K (Chart x y S) B, E.compAlgebraMap A = D) ↔
      algebraMap A B x ∣ D y - D x * algebraMap (Chart x y S) B (ratio x y S) := by
  have l := chart_lift_iff x y S (vary D) (algebraMap (Chart x y S) B)
    (fun a => IsScalarTower.algebraMap_apply A (Chart x y S) B a) hx
  refine Iff.trans ?_ l
  constructor
  · rintro ⟨E,hE,_⟩
    have h (a) : vary E (down x y S a) = vary D a := by rw [vary_comp,hE]
    refine ⟨vary E,⟨h,fun _ => rfl⟩,?_⟩
    rintro g ⟨hg,_⟩
    apply chart_ext x y S
    · intro a
      rw [hg,h]
    · rw [hg]
      exact dual_regular _ hx
  · rintro ⟨g,⟨hg,hf⟩,_⟩
    have hk (c : K) : (g (algebraMap K (Chart x y S) c)).snd = 0 := by
      rw [IsScalarTower.algebraMap_apply K A (Chart x y S)]
      change (g (down x y S (algebraMap K A c))).snd = 0
      rw [hg]
      exact D.map_algebraMap c
    let E := differentiate g hf hk
    have hE : E.compAlgebraMap A = D := by
      apply vary_injective
      apply DFunLike.ext
      intro a
      rw [← vary_comp,show vary E = g from vary_differentiate g hf hk,hg]
    exact ⟨E,hE,fun F hF => differential_injective x y S (K := K) hx (hF.trans hE.symm)⟩
end

section
/-! Paper I, Proposition 2.6. The exact tangent sequence and exceptional residue on a pair chart. -/
variable [Algebra K A] [Algebra A B] [Algebra K B]
variable (x y : A) (t : B)

/-- Normal coefficient on the exceptional line, in the frame on D₊(x). -/
def residueMap :
    Derivation K A B →ₗ[B] B ⧸ Ideal.span {algebraMap A B x} where
  toFun D := Ideal.Quotient.mk _ (D y - D x * t)
  map_add' D E := by
    change Ideal.Quotient.mk _ (D y + E y - (D x + E x) * t) =
      Ideal.Quotient.mk _ (D y - D x * t) + Ideal.Quotient.mk _ (E y - E x * t)
    rw [← map_add,add_mul,add_sub_add_comm]
  map_smul' b D := by
    change Ideal.Quotient.mk _ (b * D y - b * D x * t) =
      b • Ideal.Quotient.mk _ (D y - D x * t)
    rw [mul_assoc,← mul_sub,map_mul]
    rfl

theorem residue_zero (D : Derivation K A B) :
    residueMap x y t D = 0 ↔ algebraMap A B x ∣ D y - D x * t :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem residue_surjective (D : Derivation K A B) (hx : D x = 0) (hy : D y = 1) :
    Function.Surjective (residueMap (K := K) x y t) := by
  intro w
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
  refine ⟨z • D,?_⟩
  change Ideal.Quotient.mk _ (z * D y - z * D x * t) = _
  rw [hx,hy,mul_one,mul_zero,zero_mul,sub_zero]

variable (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away x S]
  [Algebra K (Chart x y S)] [Algebra (Chart x y S) B] [IsScalarTower K A (Chart x y S)]
  [IsScalarTower A (Chart x y S) B] [IsScalarTower K (Chart x y S) B]

theorem tangent_exact (hx : IsLeftRegular (algebraMap A B x)) :
    Function.Exact (Derivation.compAlgebraMapL K A (Chart x y S) B)
      (residueMap (K := K) x y (algebraMap (Chart x y S) B (ratio x y S))) := by
  intro D
  rw [residue_zero,← lift_derivation_iff x y S hx D]
  exact ⟨fun h => h.exists,fun ⟨E,hE⟩ => ⟨E,hE,fun G hG =>
    differential_injective x y S (K := K) hx (hG.trans hE.symm)⟩⟩
end

section
/-! Paper I, Proposition 2.6. Tangent fields on arbitrary etale plane charts. -/
open MvPolynomial

abbrev PlaneRing (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K
variable (K A) [Algebra K A] [Algebra (PlaneRing K) A]
  [IsScalarTower K (PlaneRing K) A] [Algebra.FormallyEtale (PlaneRing K) A]

abbrev coord (i : Fin 2) := algebraMap (PlaneRing K) A (MvPolynomial.X i)

def axis (i : Fin 2) : Derivation K A A :=
  ((Algebra.linearMap (PlaneRing K) A).compDer
    (MvPolynomial.pderiv i : Derivation K (PlaneRing K) (PlaneRing K))).extendOfFormallyEtale A

theorem axis_coord (i j : Fin 2) :
    axis K A i (coord K A j) = if j = i then 1 else 0 := by
  unfold axis coord
  rw [Derivation.extendOfFormallyEtale_algebraMap]
  change algebraMap (PlaneRing K) A (MvPolynomial.pderiv i (MvPolynomial.X j)) = _
  by_cases h : j = i
  · subst j
    simp
  · rw [ite_eq_right h,MvPolynomial.pderiv_X_of_ne h,map_zero]

variable (B) [Algebra A B] [Algebra K B] [IsScalarTower K A B]

theorem transverse_axis :
    ∃ D : Derivation K A B, D (coord K A 0) = 0 ∧ D (coord K A 1) = 1 := by
  refine ⟨(Algebra.linearMap A B).compDer (axis K A 1),?_,?_⟩
  · change algebraMap A B (axis K A 1 (coord K A 0)) = _
    rw [axis_coord, ite_eq_right (by decide),map_zero]
  · change algebraMap A B (axis K A 1 (coord K A 1)) = _
    rw [axis_coord,ite_eq_left rfl,map_one]
end

section
/-! Paper I, Proposition 2.6. The full tangent sequence and the exceptional-line transition on etale charts. -/
section
variable (K A) [Algebra K A] [Algebra (PlaneRing K) A]
  [IsScalarTower K (PlaneRing K) A] [Algebra.FormallyEtale (PlaneRing K) A]

/-- Actual coordinate chart of the blowup of the inverse image of the origin. -/
abbrev Surface :=
  Chart (coord K A 0) (coord K A 1) (Localization.Away (coord K A 0))

abbrev slope : Surface K A :=
  ratio (coord K A 0) (coord K A 1) (Localization.Away (coord K A 0))

/-- The affine tangent sequence on the standard open of a smooth
plane chart. Both endpoints are proved, including the surjection
onto the structure module of the exceptional affine line. -/
theorem tangent_sequence :
    let C := Surface K A
    let _ : Algebra K C := ((algebraMap A C).comp (algebraMap K A)).toAlgebra
    let _ : IsScalarTower K A C := IsScalarTower.of_algebraMap_eq' rfl
    let j := Derivation.compAlgebraMapL K A C C
    let r : Derivation K A C →ₗ[C] C ⧸ Ideal.span {algebraMap A C (coord K A 0)} :=
      residueMap (coord K A 0) (coord K A 1) (slope K A)
    Function.Injective j ∧ Function.Exact j r ∧ Function.Surjective r := by
  intro C a t j r
  let x := coord K A 0
  let y := coord K A 1
  let S := Localization.Away x
  have hx : IsLeftRegular (algebraMap A C x) := pivot_regular x y S
  obtain ⟨D,hD,hE⟩ := transverse_axis K A C
  exact ⟨differential_injective x y S (K := K) hx,
    tangent_exact x y S (K := K) hx,residue_surjective x y (slope K A) D hD hE⟩
end

variable (K A) [Algebra K A]

/-- Reversing the two coordinates multiplies the residue by the inverse
slope, with the sign from interchanging the two axes. This is the
transition of the quotient by the tautological line. -/
theorem overlap [Algebra A B] [Algebra K B] (x y : A) (t s : B)
    (h : s * t = 1) (D : Derivation K A B) :
    D x - D y * s = -s * (D y - D x * t) := by
  calc
    _ = D x * (s * t) - D y * s := by rw [h,mul_one]
    _ = _ := by ring

theorem kernel_on_overlap [Algebra A B] [Algebra K B] (x y : A) (t s : B)
    (h : s * t = 1) (ht : algebraMap A B x * t = algebraMap A B y)
    (D : Derivation K A B) :
    residueMap x y t D = 0 ↔ residueMap y x s D = 0 := by
  have hs : algebraMap A B y * s = algebraMap A B x := by
    rw [← ht,mul_assoc,mul_comm t,h,mul_one]
  rw [residue_zero,residue_zero]
  constructor
  · rintro ⟨b,hb⟩
    rw [overlap K A x y t s h,hb,← hs]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · rintro ⟨b,hb⟩
    rw [overlap K A y x s t ((mul_comm t s).trans h),hb,← ht]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
end

end
end EPI.Incidence.NormalDirections.BlowChart
