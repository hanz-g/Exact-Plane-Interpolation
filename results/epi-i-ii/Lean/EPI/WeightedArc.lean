import EPI.InitialCoefficient

/-! The literal arc y=b+w, z=(b+w)^2+T w^2 of (13.4).
The outer variable w measures order and the inner variable T keeps
all leading comparison coefficients simultaneous. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {H Q t : ℕ}

def yArc (b : K) : Plane K := X + C (C b)
def bump (K : Type*) [Field K] : Plane K := C X * X^2
def zArc (b : K) : Plane K := yArc b ^ 2 + bump K
def atBase (b : K) : K[X] →+* Plane K := (eval₂RingHom C (zArc b)).comp (zMap K)
def arc (b : K) := substitute (atBase b) (yArc b)

theorem base_apply (b : K) (p : K[X]) : atBase b p = (zMap K p).comp (zArc b) := by
  rw [atBase,RingHom.comp_apply,coe_eval₂RingHom]
  rfl

theorem base_C (b c : K) : atBase b (C c) = C (C c) := by
  rw [base_apply,zMap,coe_mapRingHom,map_C,C_comp]

theorem base_X (b : K) : atBase b X = zArc b := by
  rw [base_apply,zMap,coe_mapRingHom,map_X,X_comp]

theorem arc_lift (b : K) (p : K[X]) : arc b (zMap K p) = atBase b p :=
  sub_lift _ _ _

theorem arc_C (b : K) (p : K[X]) : arc b (C p) = zMap K (taylor b p) := by
  rw [arc,sub_C,taylor_apply,zMap,coe_mapRingHom,map_comp,Polynomial.map_add,map_X,map_C]
  have e : (atBase b).comp C = (C : K[X] →+* Plane K).comp C :=
    RingHom.ext (fun c => base_C b c)
  rw [e,← eval₂_map]
  rfl

theorem arc_bump (b : K) : arc b (X-C (X^2)) = bump K := by
  rw [map_sub,arc,sub_Z,sub_C,eval₂_pow,eval₂_X,base_X,zArc,add_sub_cancel_left]

theorem arc_expansion (b : K) (v : Col H Q → K) :
    arc b (encode v) = ∑ j ∈ Finset.range (Q+1),
      zMap K (taylor b (graph v j)) * C (X^j) * X^(2*j) := by
  rw [expansion,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,arc_C,map_pow,arc_bump,bump,mul_pow,← map_pow,← pow_mul,mul_assoc]

theorem arc_coeff (b : K) (v : Col H Q → K) (n : ℕ) :
    (arc b (encode v)).coeff n = ∑ j ∈ Finset.range (Q+1),
      if 2*j ≤ n then monomial j ((taylor b (graph v j)).coeff (n-2*j)) else 0 := by
  rw [arc_expansion,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_mul_X_pow',coeff_mul_C,zMap,coe_mapRingHom,coeff_map,C_mul_X_pow_eq_monomial]

theorem arc_get (b : K) (v : Col H Q → K) (n j : ℕ) :
    ((arc b (encode v)).coeff n).coeff j =
      if 2*j ≤ n then (taylor b (graph v j)).coeff (n-2*j) else 0 := by
  rw [arc_coeff,finsetSum_coeff,Finset.sum_eq_single j]
  · split <;> simp
  · intro i _ hi
    split <;> simp [coeff_monomial,hi]
  · intro hj
    have h : Q < j := by rw [Finset.mem_range] at hj;omega
    simp [graph_out v h]

theorem contact_iff (b : K) (v : Col H Q → K) (t : ℕ) :
    AtContact v b t ↔ X^t ∣ arc b (encode v) := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h n hn
    ext j
    rw [arc_get,coeff_zero]
    split
    · have d := h j
      rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff] at d
      exact d _ (by omega)
    rfl
  intro h j
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro l hl
  have e := arc_get b v (l+2*j) j
  rw [h _ (by omega),coeff_zero,ite_eq_left (by omega),Nat.add_sub_cancel] at e
  exact e.symm

def leading (b : K) (v : Col H Q → K) (t : ℕ) : K[X] := (arc b (encode v)).coeff t

theorem leading_degree (b : K) (v : Col H Q → K) (t : ℕ) :
    (leading b v t).natDegree ≤ t/2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [leading,arc_get,ite_eq_right (by omega)]

theorem leading_initial {b : K} {v : Col H Q → K} (h : AtContact v b t) :
    Initial t (leading b v t) (arc b (encode v)) := ⟨(contact_iff _ _ _).mp h,rfl⟩

end
end EPI.Roster.Transform
