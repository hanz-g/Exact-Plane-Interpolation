import EPI.SeamProductIdempotents

/-! Single labels over nonempty connected bases. -/
namespace EPI.Incidence.Coble.BridgeProduct
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.Moments EPI.Incidence.Coble.LabelFrame EPI.Incidence.Coble.NewtonFrame
open EPI.Incidence.Coble.SplitSections
open EPI.Incidence.Coble.ProjectiveRows
open Polynomial Bridge
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K] {e : FieldOfDefinition →+* K}
variable {ι : Type*} [Fintype ι] {f : ι → A} {i j : ι} {σ : A →+* B}

variable {U V : Matrix2 A} {S T : Bin A} {r : Fin 11 → A}
variable {a b c d u v x y : A}

variable [Nontrivial A]

theorem hom_factor (f : (Fin 11 → A) →ₐ[A] A) (c : ∀ x : A, IsIdempotentElem x → x = 0 ∨ x = 1) :
    ∃! i, ∀ v, f v = v i := by
  obtain ⟨s,p,_⟩ := partitions f
  obtain ⟨i,t⟩ : ∃ i, f (indicator A i) = 1 := by
    by_contra! k
    have z := sum_eq_zero (s:=univ) fun i _ => (c _ (p i)).resolve_right (k i)
    exact one_ne_zero (s.symm.trans z)
  have e (v : Fin 11 → A) : f v = v i := by
    have l := congrArg f (indicator_mul i v)
    rw [map_mul,map_mul,t,one_mul,one_mul,f.commutes] at l
    exact l
  refine ⟨i,e,fun j h => ?_⟩
  by_contra n
  have w := h (indicator A i)
  rw [t,indicator,ite_eq_right (Ne.symm n)] at w
  exact one_ne_zero w

theorem connected_root (d : Distinct r) (x : Root r)
    (c : ∀ y : A, IsIdempotentElem y → y = 0 ∨ y = 1) :
    ∃! i, x.1 = r i := by
  let f := (rootPoints r x).comp (split d).symm.toAlgHom
  obtain ⟨i,h,_⟩ := hom_factor f c
  have k := h (split d (Ideal.Quotient.mk _ X))
  change rootPoints r x ((split d).symm _) = _ at k
  rw [AlgEquiv.symm_apply_apply,split_x] at k
  have e : x.1 = r i := (aeval_X x.1).symm.trans k
  refine ⟨i,e,fun j g => ?_⟩
  by_contra n
  have p := d i j (Ne.symm n)
  rw [← e,← g,sub_self] at p
  exact not_isUnit_zero p
end
end EPI.Incidence.Coble.BridgeProduct
