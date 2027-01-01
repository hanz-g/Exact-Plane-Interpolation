import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.DualNumber

/-! I, 2.6. Projective frames and the unique slice of marked motions over the dual numbers. -/

namespace EPI.Incidence.NormalDirections.Frame
noncomputable section
set_option autoImplicit false
open Module
open scoped Classical
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]

section
/-! Paper I, Proposition 2.6. The infinitesimal stabilizer of an arbitrary projective frame. -/
/-- Motions of chosen representatives, taken modulo change of scale.
The representative identifies each tangent space with this quotient. -/
abbrev Motions (K : Type*) [Field K] [Module K V] (p : I → V) :=
  ∀ i, V ⧸ (K ∙ p i)

def action (K : Type*) [Field K] [Module K V] (p : I → V) :
    Module.End K V →ₗ[K] Motions K p where
  toFun a i := (K ∙ p i).mkQ (a (p i))
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

variable (K) (p : I → V)

theorem scalar_zero (c : K) :
    action K p (c • LinearMap.id) = 0 := by
  funext i
  change (K ∙ p i).mkQ (c • p i) = 0
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mem_span_singleton]
  exact ⟨c,rfl⟩

theorem line_fixed (a : Module.End K V) (i : I) :
    action K p a i = 0 ↔ ∃ c : K, c • p i = a (p i) := by
  change (K ∙ p i).mkQ (a (p i)) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.mem_span_singleton]

/-- The first three representatives form a basis. The fourth avoids
the three sides. No normalization of any of the four is required. -/
structure Marking where
  indices : Option (Fin 3) ↪ I
  basis : Basis (Fin 3) K V
  basis_eq : ∀ j, basis j = p (indices (some j))
  off_sides : ∀ j, basis.coord j (p (indices none)) ≠ 0

variable {K p} (F : Marking K p)

def Marking.restrict (F : Marking K p) :
    Motions K p →ₗ[K] Motions K (p ∘ F.indices) where
  toFun m j := m (F.indices j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Marking.frameAction (F : Marking K p) :
    Module.End K V →ₗ[K] Motions K (p ∘ F.indices) :=
  F.restrict.comp (action K p)

/-- Infinitesimal projectivities fixing the frame are scalar endomorphisms.
This works also in characteristic three, with no division by the trace. -/
theorem stabilizer (a : Module.End K V) (h : F.frameAction a = 0) :
    ∃ c : K, c • LinearMap.id = a := by
  have fixed (i) := (line_fixed K p a (F.indices i)).mp (congrFun h i)
  obtain ⟨c,hc⟩ := fixed none
  have diag (i) : ∃ d : K, d • F.basis i = a (F.basis i) := by
    rw [F.basis_eq]
    exact fixed (some i)
  choose d hd using diag
  refine ⟨c,F.basis.ext fun i => ?_⟩
  have comm : (F.basis.coord i).comp a = d i • F.basis.coord i := by
    apply F.basis.ext
    intro j
    rw [LinearMap.comp_apply,← hd,map_smul,LinearMap.smul_apply]
    by_cases hij : j = i
    · subst j; rfl
    · simp [Basis.coord_apply,Basis.repr_self,hij]
  have e := LinearMap.congr_fun comm (p (F.indices none))
  rw [LinearMap.comp_apply,← hc,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at e
  rw [LinearMap.smul_apply,LinearMap.id_apply,mul_right_cancel₀ (F.off_sides i) e,hd]

theorem frame_kernel (F : Marking K p) :
    LinearMap.ker F.frameAction = K ∙ (LinearMap.id : Module.End K V) := by
  ext a
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  refine ⟨stabilizer F a,?_⟩
  rintro ⟨c,rfl⟩
  exact congrArg F.restrict (scalar_zero K p c) |>.trans (map_zero _)

theorem action_kernel (F : Marking K p) :
    LinearMap.ker (action K p) = K ∙ (LinearMap.id : Module.End K V) := by
  ext a
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  refine ⟨fun h => stabilizer F a ((congrArg F.restrict h).trans (map_zero _)),?_⟩
  rintro ⟨c,rfl⟩
  exact scalar_zero K p c
end

section
/-! Paper I, Proposition 2.6. Motions of the centers modulo projectivities are the marked slice. -/
variable {p : I → V} (F : Marking K p)

theorem dim_three (F : Marking K p) : finrank K V = 3 := by
  rw [Module.finrank_eq_card_basis F.basis,Fintype.card_fin]

theorem off_zero (j : Option (Fin 3)) : (p ∘ F.indices) j ≠ 0 := by
  cases j with
  | some j => change p (F.indices (some j)) ≠ 0; rw [← F.basis_eq]; exact F.basis.ne_zero j
  | none =>
    intro h
    apply F.off_sides 0
    change p (F.indices none) = 0 at h
    rw [h,map_zero]

theorem motions_dimension [Fintype I] [FiniteDimensional K V]
    (h : finrank K V = 3) (hp : ∀ i, p i ≠ 0) :
    finrank K (Motions K p) = 2 * Fintype.card I := by
  have dim (i) : finrank K (V ⧸ (K ∙ p i)) = 2 := by
    have e := (K ∙ p i).finrank_quotient_add_finrank
    rw [finrank_span_singleton (hp i),h] at e
    omega
  unfold Motions
  rw [Module.finrank_pi_fintype]
  simp [dim,Nat.mul_comm]

theorem id_ne_zero (F : Marking K p) :
    (LinearMap.id : Module.End K V) ≠ 0 := fun h =>
  F.basis.ne_zero 0 (LinearMap.congr_fun h (F.basis 0))

theorem dimension_eight (F : Marking K p) :
    finrank K (LinearMap.range (action K p)) = 8 := by
  let := Module.Finite.of_basis F.basis
  have e := LinearMap.finrank_range_add_finrank_ker (action K p)
  rw [action_kernel F,finrank_span_singleton (id_ne_zero F),
    Module.finrank_linearMap,dim_three F] at e
  omega

theorem arbitrary_frame_motion :
    Function.Surjective F.frameAction := by
  let := Module.Finite.of_basis F.basis
  have e := LinearMap.finrank_range_add_finrank_ker F.frameAction
  rw [frame_kernel F,finrank_span_singleton (id_ne_zero F),
    Module.finrank_linearMap,dim_three F] at e
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [motions_dimension (dim_three F) (off_zero F),Fintype.card_option,Fintype.card_fin]
  omega

/-- Tangent vectors of the slice fix precisely the four prescribed centers. -/
abbrev Marking.slice (F : Marking K p) := LinearMap.ker F.restrict

theorem split_motions :
    IsCompl (LinearMap.range (action K p)) F.slice := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a,rfl⟩ ha
    obtain ⟨c,hc⟩ := stabilizer F a ha
    exact hc ▸ scalar_zero K p c
  · rw [codisjoint_iff,eq_top_iff]
    intro m _
    obtain ⟨a,ha⟩ := arbitrary_frame_motion F (F.restrict m)
    refine Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,m - action K p a,?_,add_sub_cancel _ _⟩
    change F.restrict (m - action K p a) = 0
    rw [map_sub,show F.restrict (action K p a) = _ from ha,sub_self]

def Marking.modProjectivities (F : Marking K p) :
    (Motions K p ⧸ LinearMap.range (action K p)) ≃ₗ[K] F.slice :=
  Submodule.quotientEquivOfIsCompl _ _ (split_motions F)

theorem fixed_motion (m : F.slice) :
    F.modProjectivities (Submodule.Quotient.mk (m : Motions K p)) = m :=
  Submodule.quotientEquivOfIsCompl_apply_mk_right _ _

theorem dimension_slice [Fintype I] (hp : ∀ i, p i ≠ 0) :
    finrank K F.slice = 2 * Fintype.card I - 8 := by
  let := Module.Finite.of_basis F.basis
  have e := (LinearMap.range (action K p)).finrank_quotient_add_finrank
  rw [F.modProjectivities.finrank_eq,dimension_eight F,
    motions_dimension (dim_three F) hp] at e
  omega
end

section
/-! Paper I, Proposition 2.6. Homogeneous motions and projectivities over dual numbers. -/
open TrivSqZeroExt
abbrev V3 (k : Type*) := Fin 3 → k
def jet (p v : V3 K) : V3 (DualNumber K) := fun i => ⟨p i,v i⟩

/-- All lifts of a chosen representative occur. A unit coordinate
survives automatically, so these are honest projective points. -/
theorem lifts (p : V3 K) (hp : p ≠ 0) (z : V3 (DualNumber K)) (hz : ∀ i, (z i).fst = p i) :
    (∃ i, IsUnit (z i)) ∧ ∃! v, jet p v = z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  refine ⟨⟨i,?_⟩,⟨fun j => (z j).snd,?_,?_⟩⟩
  · rw [isUnit_iff_isUnit_fst,hz,isUnit_iff_ne_zero]
    exact hi
  · funext j
    exact TrivSqZeroExt.ext (hz j).symm rfl
  · intro v e
    funext j
    exact congrArg TrivSqZeroExt.snd (congrFun e j)

theorem unit_change (p : V3 K) (hp : p ≠ 0) (v w : V3 K) :
    (K ∙ p).mkQ v = (K ∙ p).mkQ w ↔
    ∃ u : (DualNumber K)ˣ, (u : DualNumber K) • jet p v = jet p w := by
  rw [eq_comm,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c,hc⟩
    let u : DualNumber K := ⟨1,c⟩
    have hu : IsUnit u := isUnit_iff_isUnit_fst.mpr isUnit_one
    refine ⟨hu.unit,?_⟩
    funext i
    change u * jet p v i = jet p w i
    apply TrivSqZeroExt.ext
    · change 1 * p i = p i
      rw [one_mul]
    · rw [DualNumber.snd_mul]
      change 1 * v i + c * p i = w i
      rw [one_mul,show c * p i = w i - v i from congrFun hc i,add_sub_cancel]
  · rintro ⟨u,hu⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    have eq (j) : (u : DualNumber K) * jet p v j = jet p w j := congrFun hu j
    have hf : (u : DualNumber K).fst = 1 := by
      apply mul_right_cancel₀ (show p i ≠ 0 from hi)
      rw [one_mul]
      exact congrArg TrivSqZeroExt.fst (eq i)
    refine ⟨(u : DualNumber K).snd,?_⟩
    funext j
    have h := congrArg TrivSqZeroExt.snd (eq j)
    rw [DualNumber.snd_mul,hf,one_mul] at h
    change v j + (u : DualNumber K).snd * p j = w j at h
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

/-- The actual matrix 1 + εa on homogeneous coordinates. -/
def change (a : Module.End K (V3 K)) :
    Module.End (DualNumber K) (V3 (DualNumber K)) where
  toFun z i := ⟨(z i).fst,(z i).snd + a (fun j => (z j).fst) i⟩
  map_add' z t := by
    funext i
    refine TrivSqZeroExt.ext rfl ?_
    change ((z i).snd + (t i).snd) +
      a ((fun j => (z j).fst) + fun j => (t j).fst) i = _
    rw [map_add,Pi.add_apply]
    exact add_add_add_comm _ _ _ _
  map_smul' c z := by
    funext i
    refine TrivSqZeroExt.ext rfl ?_
    let q : DualNumber K := ⟨(z i).fst,(z i).snd + a (fun j => (z j).fst) i⟩
    change (c * z i).snd + a (c.fst • fun j => (z j).fst) i =
      (c * q).snd
    rw [map_smul,Pi.smul_apply,smul_eq_mul,DualNumber.snd_mul,DualNumber.snd_mul c q]
    change _ = c.fst * ((z i).snd + a (fun j => (z j).fst) i) + c.snd * (z i).fst
    rw [mul_add,add_right_comm]

def projectivity (a : Module.End K (V3 K)) :
    V3 (DualNumber K) ≃ₗ[DualNumber K] V3 (DualNumber K) where
  toLinearMap := change a
  invFun := change (-a)
  left_inv z := by
    funext i
    exact TrivSqZeroExt.ext rfl (add_neg_cancel_right _ _)
  right_inv z := by
    funext i
    exact TrivSqZeroExt.ext rfl (neg_add_cancel_right _ _)

theorem jet_action (a : Module.End K (V3 K)) (p v : V3 K) :
    projectivity a (jet p v) = jet p (v + a p) := rfl

variable {p : I → V3 K}

def velocity (p v : I → V3 K) : Motions K p :=
  fun i => (K ∙ p i).mkQ (v i)

theorem all_velocities (m : Motions K p) : ∃ v, velocity p v = m := by
  choose v hv using fun i => (K ∙ p i).mkQ_surjective (m i)
  exact ⟨v,funext hv⟩

/-- One projectivity over the dual numbers and one unit per marked point. -/
def EquivalentLifts (p v w : I → V3 K) : Prop :=
  ∃ a : Module.End K (V3 K), ∀ i, ∃ u : (DualNumber K)ˣ,
    (u : DualNumber K) • projectivity a (jet (p i) (v i)) = jet (p i) (w i)

theorem equivalent_iff (hp : ∀ i, p i ≠ 0) (v w : I → V3 K) :
    EquivalentLifts p v w ↔
    (LinearMap.range (action K p)).mkQ (velocity p w) =
      (LinearMap.range (action K p)).mkQ (velocity p v) := by
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_range]
  apply exists_congr
  intro a
  rw [eq_sub_iff_add_eq,add_comm,funext_iff]
  apply forall_congr'
  intro i
  rw [jet_action,← unit_change _ (hp i)]
  exact iff_of_eq (congrArg (· = (K ∙ p i).mkQ (w i)) (map_add (K ∙ p i).mkQ (v i) (a (p i))))

/-- Each configuration lifting the marked points has exactly one velocity
in the frame slice up to such projectivities. No condition is imposed on
motions at the other centers. -/
theorem unique_framed_velocity (F : Marking K p) (hp : ∀ i, p i ≠ 0) (v : I → V3 K) :
    ∃! s : F.slice, ∃ w, velocity p w = s.val ∧ EquivalentLifts p v w := by
  let q := (LinearMap.range (action K p)).mkQ
  let s := F.modProjectivities (q (velocity p v))
  have hs : ∀ t : F.slice, F.modProjectivities (q t.val) = t := fixed_motion F
  refine ⟨s,?_,?_⟩
  · obtain ⟨w,e⟩ := all_velocities s.val
    refine ⟨w,e,(equivalent_iff hp _ _).mpr ?_⟩
    rw [e]
    exact F.modProjectivities.injective (hs s)
  · rintro t ⟨w,e,h⟩
    have hd := (equivalent_iff hp _ _).mp h
    rw [e] at hd
    exact (hs t).symm.trans (congrArg F.modProjectivities hd)
end

section
/-! Paper I, Proposition 2.6. Restriction to the frame for an exact sequence of center motions. -/
variable {p : I → V} {H J : Type*}
  [AddCommGroup H] [Module K H] [AddCommGroup J] [Module K J]

/-- The actual restriction of a connecting map to the marked slice. -/
def onSlice (F : Marking K p) (δ : Motions K p →ₗ[K] H) : F.slice →ₗ[K] H :=
  δ.comp F.slice.subtype

variable (F : Marking K p) (δ : Motions K p →ₗ[K] H)
  (e : Function.Exact (action K p) δ)

include e

theorem slice_bijective (surj : Function.Surjective δ) :
    Function.Bijective (onSlice F δ) := by
  have hd := (split_motions F).disjoint
  have hs := (split_motions F).codisjoint
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (Submodule.disjoint_def.mp hd x.val ((e x.val).mp hx) x.property)
  · intro x
    obtain ⟨m,rfl⟩ := surj x
    have hm : m ∈ LinearMap.range (action K p) ⊔ F.slice := by
      rw [codisjoint_iff.mp hs]; exact Submodule.mem_top
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hm
    refine ⟨⟨b,hb⟩,?_⟩
    rw [map_add,(e a).mpr ha,zero_add]
    rfl

theorem slice_suffices (surj : Function.Surjective δ) (r : H →ₗ[K] J) :
    Function.Surjective (r.comp (onSlice F δ)) ↔ Function.Surjective r := by
  constructor
  · intro h x
    obtain ⟨s,hs⟩ := h x
    exact ⟨onSlice F δ s,hs⟩
  · exact fun h => h.comp (slice_bijective F δ e surj).2

include F in
theorem dimension_target [Fintype I] (hp : ∀ i, p i ≠ 0) (surj : Function.Surjective δ) :
    finrank K H = 2 * Fintype.card I - 8 :=
  (LinearEquiv.ofBijective _ (slice_bijective F δ e surj)).finrank_eq.symm.trans
    (dimension_slice F hp)
end

end
end EPI.Incidence.NormalDirections.Frame
