import EPIPaperICommonChainCubicFlags

/-! A single congruence on the double pole divisor gives the prescribed extension, in local coordinates. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open Polynomial Finset
variable {R : Type*} [CommRing R] {x y u v t : R} {i j m n : ℕ}

section
/-! After clearing the pole the shear is the kernel of a single congruence on the doubled divisor. -/
variable {w g : R}

def columnsAt (w g : R) : (R × R) →ₗ[R] R × R where
  toFun z := ((w+g)*z.1+g*z.2, -g*z.1+(w-g)*z.2)
  map_add' := by intros; ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' := by intros; ext <;> simp only [Prod.smul_fst,Prod.smul_snd,
    RingHom.id_apply,smul_eq_mul] <;> ring

theorem adj_left (w g : R) (z : R × R) :
    (w-g)*(columnsAt w g z).1 - g*(columnsAt w g z).2 = w^2*z.1 := by
  change (w-g)*((w+g)*z.1+g*z.2)-g*(-g*z.1+(w-g)*z.2)=_
  ring

theorem adj_right (w g : R) (z : R × R) :
    g*(columnsAt w g z).1 + (w+g)*(columnsAt w g z).2 = w^2*z.2 := by
  change g*((w+g)*z.1+g*z.2)+(w+g)*(-g*z.1+(w-g)*z.2)=_
  ring

theorem columns_injective [IsDomain R] (hw : w ≠ 0) (g : R) :
    Function.Injective (columnsAt w g) := by
  intro z z' e
  apply Prod.ext <;> apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  · rw [← adj_left w g z,e,adj_left]
  rw [← adj_right w g z,e,adj_right]

theorem graph_iff (w : R) (hg : IsUnit g) (z : R × R) :
    z ∈ LinearMap.range (columnsAt w g) ↔ w^2 ∣ (w-g)*z.1 - g*z.2 := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,adj_left w g y⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,hy⟩ := (hg.dvd : g ∣ z.1 - (w+g)*x)
  refine ⟨(x,y),Prod.ext (show (w+g)*x+g*y=z.1 from by rw [← hy];ring) ?_⟩
  change -g*x+(w-g)*y=z.2
  apply hg.mul_right_inj.mp
  linear_combination hx - (w-g)*hy
end

section
/-! The subline and quotient in the cleared frame form a split exact row near the auxiliary mark. -/
variable {w g : R}

def graphInto (w g : R) : R →ₗ[R] R × R where
  toFun r := (-g*r,(w+g)*r)
  map_add' := by intros;ext <;> simp [mul_add]
  map_smul' := by intros;ext <;> simp <;> ring

def graphOnto (w g : R) : (R × R) →ₗ[R] R :=
  (LinearMap.fst R R R).comp (columnsAt w g)

theorem graph_into (w g r : R) :
    columnsAt w g (graphInto w g r) = (0,w^2*r) := by
  change ((w+g)*(-g*r)+g*((w+g)*r), -g*(-g*r)+(w-g)*((w+g)*r))=_
  ext <;> simp only <;> ring

theorem graph_exact (w : R) (hg : IsUnit g) :
    Function.Injective (graphInto w g) ∧ Function.Exact (graphInto w g) (graphOnto w g) ∧
    Function.Surjective (graphOnto w g) := by
  refine ⟨fun x y h => hg.neg.mul_right_inj.mp (congrArg Prod.fst h),?_,?_⟩
  · intro z
    constructor
    · intro he
      change (w+g)*z.1+g*z.2=0 at he
      obtain ⟨r,hr⟩ := (hg.neg.dvd : -g ∣ z.1)
      refine ⟨r,Prod.ext hr.symm (show (w+g)*r=z.2 from ?_)⟩
      apply hg.mul_right_inj.mp
      rw [hr] at he
      linear_combination -he
    rintro ⟨r,rfl⟩
    exact congrArg Prod.fst (graph_into w g r)
  intro r
  obtain ⟨s,hs⟩ := (hg.dvd : g ∣ r)
  exact ⟨(0,s),show (w+g)*0+g*s=r from by rw [mul_zero,zero_add,← hs]⟩

theorem graph_split (w : R) (hg : IsUnit g) (u v : R) :
    graphOnto w g (u,v) = (w+g)*u + g*v ∧
    ∃ r : R, (u,v) = graphInto w g r +
      (0,↑(hg.unit⁻¹)*graphOnto w g (u,v)) := by
  obtain ⟨r,hr⟩ := (hg.neg.dvd : -g ∣ u)
  refine ⟨rfl,r,Prod.ext ?_ ?_⟩
  · exact (hr.trans (add_zero _).symm)
  change v=(w+g)*r+↑(hg.unit⁻¹)*((w+g)*u+g*v)
  have h : ↑(hg.unit⁻¹)*g = (1:R) := hg.unit.inv_val
  rw [hr]
  linear_combination ((w+g)*r-v)*h
end

section
/-! Comparison of the graph presentation with the shear after inverting the section parameter. -/
variable {w g : R}

def multiplier (w : R) (h : IsUnit g) := w*(↑h.unit⁻¹:R)-1

theorem multiplier_spec (w : R) (hg : IsUnit g) :
    g * multiplier w hg = w-g := by
  unfold multiplier
  rw [mul_sub,mul_one,mul_left_comm,show g * ↑hg.unit⁻¹ = (1:R) from hg.unit.val_inv,
    mul_one]

theorem graph_relation (w : R) (hg : IsUnit g) (z : R × R) :
    z ∈ LinearMap.range (columnsAt w g) ↔ w^2 ∣ z.2 - multiplier w hg * z.1 := by
  rw [graph_iff w hg,← multiplier_spec w hg, mul_assoc,← mul_sub,
    hg.dvd_mul_left, dvd_sub_comm]

theorem columns_overlap {S : Type*} [CommRing S] (φ : R →+* S)
    {r a : S} (hw : φ w * a = 1) (hg : φ g = φ w * r) (z : R × R) :
    (a*φ (columnsAt w g z).1, a*φ (columnsAt w g z).2) =
      ((1+r)*φ z.1+r*φ z.2,-r*φ z.1+(1-r)*φ z.2) := by
  have ha : a * φ w = 1 := (mul_comm ..).trans hw
  have hb : a * φ g = r := by rw [hg,← mul_assoc,ha,one_mul]
  change (a*φ ((w+g)*z.1+g*z.2),a*φ (-g*z.1+(w-g)*z.2))=_
  simp only [map_add,map_sub,map_mul,map_neg]
  apply Prod.ext <;> simp only
  · linear_combination φ z.1 * ha + (φ z.1+φ z.2)*hb
  linear_combination φ z.2 * ha - (φ z.1+φ z.2)*hb

theorem pole_overlap {S : Type*} [CommRing S] (φ : R →+* S)
    {a : S} (ht : φ t * a = 1) {q : R[X]} (hu : q.natDegree ≤ m) (z : R × R) :
    let r := q.eval₂ φ a
    let v := columnsAt (t^m) (numerator q m t) z
    (a^m*φ v.1, a^m*φ v.2) =
      ((1+r)*φ z.1+r*φ z.2,-r*φ z.1+(1-r)*φ z.2) :=
  columns_overlap φ (by rw [map_pow,← mul_pow,ht,one_pow])
    (by rw [map_pow];exact clear_pole hu φ ht) z
end

end
end EPI.FastChain
