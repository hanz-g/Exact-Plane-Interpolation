import EPIPaperICommonThicknessGenericPull

/-! I, §7.1. Read the leading rational function of a pullback on the whole exceptional component by local division. -/

namespace EPI.FastChain.Thickness
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {E X Y : Scheme.{u}}

section
/-! I, §7.1. Descend order to the stalk and separate the two transverse factors. -/
variable {A B F : Type u} [CommRing A] [CommRing B] [IsDomain B] [Field F]
    {q : A →+* B} {r : B →+* F} {a b t : A} {k : ℕ}

/-- At a crossing write π = a b, with b the equation of the chosen
component. Divisibility by π at its generic point already gives local
divisibility by b to the same order. -/
theorem descend_power (neq : q b ≠ 0) (hr : r (q b) = 0)
    (kernel : ∀ x, r (q x) = 0 → b ∣ x)
    (h : q b ^ k ∣ q t) : b ^ k ∣ t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,v⟩ := h
    rw [pow_succ',mul_assoc] at v
    obtain ⟨w,rfl⟩ := kernel t (by rw [v,map_mul,hr,zero_mul])
    rw [map_mul] at v
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ⟨u,mul_left_cancel₀ neq v⟩)

theorem crossed_power [IsDomain A] (p : Prime a) (h : ¬ a ∣ b) {s : A} {m n : ℕ}
    (d : a^m ∣ b^n * s) : a^m ∣ s := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have t : a ∣ s := (p.dvd_or_dvd ((dvd_pow_self a (Nat.succ_ne_zero m)).trans d)).resolve_left
      (fun k => h (p.dvd_of_dvd_pow k))
    obtain ⟨w,rfl⟩ := t
    rw [pow_succ',mul_left_comm] at d
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih ((mul_dvd_mul_iff_left p.ne_zero).mp d))
end

section
/-! I, §7.1. Initial form at the generic point of an internal component. -/
open TopologicalSpace
variable [AlgebraicGeometry.IsIntegral E]
variable {x : X} {y : Y} {c : X ⟶ Y} {j : E ⟶ X} {p : E}
variable {t : Y.presheaf.stalk y}

/-- An internal component of the contracted fibre. Reducedness is tested only
at its generic point, where the fibre has just this component. -/
structure Internal (j : E ⟶ X) (c : X ⟶ Y) (t : Y.presheaf.stalk y) : Prop where
  image : ∀ p, c (j p) = y
  regular : fromPoint c _ (image (genericPoint E)) t ≠ 0
  reduced : RingHom.ker (residue j) =
    Ideal.span {fromPoint c _ (image (genericPoint E)) t}

namespace Internal

variable (d : Internal j c t)

abbrev generic (d : Internal j c t) := fromPoint c _ (d.image (genericPoint E))

def Divides (d : Internal j c t) (a : Y.presheaf.stalk y) (k : ℕ) : Prop :=
  d.generic t ^ k ∣ d.generic a

theorem downstairs (a : Y.presheaf.stalk y) (ha : a ∈ maximalIdeal _) :
    residue j (d.generic a) = 0 := by
  have := at_local (d.image (genericPoint E))
  by_contra h
  have v : IsUnit (residue j (d.generic a)) := isUnit_iff_ne_zero.mpr h
  exact ha (isUnit_of_map_unit _ a (isUnit_of_map_unit (residue j) _ v))

theorem order_one {a : Y.presheaf.stalk y} (ha : a ∈ maximalIdeal _) :
    d.Divides a 1 := by
  rw [Divides,pow_one,← Ideal.mem_span_singleton]
  change d.generic a ∈ Ideal.span {fromPoint c _ (d.image (genericPoint E)) t}
  rw [← d.reduced]
  exact d.downstairs _ ha

theorem leading {a : Y.presheaf.stalk y} {k : ℕ}
    (v : d.Divides a k) (w : ¬ d.Divides a (k+1)) :
    ∃ u, d.generic a = d.generic t ^ k * u ∧ residue j u ≠ 0 := by
  obtain ⟨u,h⟩ := v
  refine ⟨u,h,fun z => w ?_⟩
  have m : u ∈ RingHom.ker (residue j) := z
  rw [d.reduced,Ideal.mem_span_singleton] at m
  rw [Divides,h,pow_succ]
  exact mul_dvd_mul_left _ m

end Internal
end

section
/-! I, §7.1. Divide at any point by a local equation of the component and read back the leading function. -/
open TopologicalSpace
variable [AlgebraicGeometry.IsIntegral E]
variable {x : X} {y : Y} {c : X ⟶ Y} {j : E ⟶ X} {p : E}
variable {t : Y.presheaf.stalk y}
variable [AlgebraicGeometry.IsIntegral X] {a b : X.presheaf.stalk x} {k : ℕ}

omit [AlgebraicGeometry.IsIntegral X] in
theorem vanishing_kernel {b : X.presheaf.stalk x} (s : j p = x)
    (hb : RingHom.ker (fromPoint j p s) = Ideal.span {b})
    (w : X.presheaf.stalk x) : residue j (toward j p s w) = 0 ↔ b ∣ w := by
  rw [toward_residue,map_eq_zero_iff _ (IsFractionRing.injective _ _),
    ← RingHom.mem_ker,hb,Ideal.mem_span_singleton]

namespace Internal

variable (d : Internal j c t) {g : Y.presheaf.stalk y}

include d in
theorem local_dvd (s : j p = x) (l : c x = y)
    (hb : RingHom.ker (fromPoint j p s) = Ideal.span {b})
    (h : b ∣ fromPoint c x l t) (v : d.Divides g k) :
    b^k ∣ fromPoint c x l g := by
  have h₁ := map_dvd (toward j p s) h
  rw [toward_point s l (d.image _)] at h₁
  have nb : toward j p s b ≠ 0 := fun z =>
    d.regular ((zero_dvd_iff.mp (z ▸ h₁ : (0 : X.presheaf.stalk _) ∣ _)))
  apply descend_power (r:=residue j) nb ((vanishing_kernel s hb _).mpr dvd_rfl)
    (fun a => (vanishing_kernel s hb a).mp)
  rw [toward_point s l (d.image _)]
  exact (pow_dvd_pow_of_dvd h₁ k).trans v

include d in
theorem leading_eq (s : j p = x) (l : c x = y) (e : fromPoint c x l t = a * b)
    {u} (v : d.generic g = d.generic t ^ k * u)
    {w} (f : fromPoint c x l g = b^k * w) :
    (algebraMap _ E.functionField (fromPoint j p s a))^k * residue j u =
      algebraMap _ E.functionField (fromPoint j p s w) := by
  let q := toward j p s
  have et : d.generic t = q a * q b := by
    rw [← toward_point s l (d.image _) t,e,map_mul]
  have eg : d.generic g = q b ^ k * q w := by
    rw [← toward_point s l (d.image _) g,f,map_mul,map_pow]
  have nb : q b ≠ 0 := right_ne_zero_of_mul (et ▸ d.regular)
  rw [v,et,mul_pow,mul_comm (_^k),mul_assoc] at eg
  have z := mul_left_cancel₀ (pow_ne_zero k nb) eg
  rw [← toward_residue,← toward_residue,← map_pow,← map_mul,z]

end Internal
end

end
end EPI.FastChain.Thickness
