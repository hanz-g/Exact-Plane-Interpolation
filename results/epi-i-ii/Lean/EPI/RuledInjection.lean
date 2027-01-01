import EPI.RuledSystem

/-! The map to the unknown polynomials of (13.2) is K-linear, injective
and satisfies the adjugate equation on the nose. -/
namespace EPI.Roster.Transform
open EPI.Sextic.Sample EPI.Roster.Rect Polynomial Module
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] [CharZero K] {H Q P t W : ℕ}
    {a Φ : Contact → K} {U : ℤ}

theorem represent (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (hq : Q+20*H = P+20*t) (hu : U = (↑(2*H) : ℤ)-t)
    (L : ℕ) (v : ruled a Φ H Q t W) :
    ∃ w : system a Φ H P U L W,
      backwardLinear a H Q v.val = recorded a t U.toNat P w.val := by
  obtain ⟨b,hb,_⟩ := exists_reduced a reg.separated reg.den_ne v.val v.property.1 hq
  have h : Weighted a b U.toNat := by
    rw [show U.toNat = 2*H-t by omega]
    exact opposite_weighted reg v.val b hb
  obtain ⟨w,hw⟩ := (weighted_assemble _ _ _).mp h
  have hm := transported_match reg hp v.val b v.property.1 v.property.2 hb U hu L
  have e : w ∈ system a Φ H P U L W :=
    (mem_solutions _).mpr ⟨b,(full_iff reg.sep _).mpr ⟨h,hm⟩,hw⟩
  refine ⟨⟨w,e⟩,?_⟩
  change backward a v.val = zMap K (delta a ^ t) * assemble a U.toNat w
  rw [hw,hb]

section Lifting
variable {M N V : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
  [Module K M] [Module K N] [Module K V]
omit [CharZero K] in
def pullLinear (f : M →ₗ[K] V) (g : N →ₗ[K] V) (inj : Function.Injective g)
    (h : ∀ x, ∃ y, f x = g y) : M →ₗ[K] N where
  toFun x := (h x).choose
  map_add' x y := by
    apply inj
    rw [← (h (x+y)).choose_spec,map_add,map_add,← (h x).choose_spec,← (h y).choose_spec]
  map_smul' c x := by
    apply inj
    rw [RingHom.id_apply,← (h (c • x)).choose_spec,map_smul,map_smul,← (h x).choose_spec]

end Lifting

def toSmall (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (hq : Q+20*H = P+20*t) (hu : U = (↑(2*H) : ℤ)-t) (L W : ℕ) :
    ruled a Φ H Q t W →ₗ[K] system a Φ H P U L W :=
  pullLinear ((backwardLinear a H Q).comp (ruled a Φ H Q t W).subtype)
    ((recorded a t U.toNat P).comp (system a Φ H P U L W).subtype)
    ((recorded_injective a t U.toNat P).comp Subtype.val_injective)
    (represent reg hp hq hu L)

theorem toSmall_formula (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (hq : Q+20*H = P+20*t) (hu : U = (↑(2*H) : ℤ)-t) (L : ℕ)
    (v : ruled a Φ H Q t W) :
    backward a v.val =
      zMap K (delta a ^ t) * assemble a U.toNat (toSmall reg hp hq hu L W v).val :=
  (represent reg hp hq hu L v).choose_spec

theorem toSmall_injective (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (hq : Q+20*H = P+20*t) (hu : U = (↑(2*H) : ℤ)-t) (L W : ℕ) :
    Function.Injective (toSmall reg hp hq hu L W) := by
  intro v w e
  apply Subtype.ext
  apply backward_injective a
  rw [toSmall_formula reg hp hq hu L v,toSmall_formula reg hp hq hu L w,e]

theorem dimension_le (reg : Regular a) (hp : ∀ e, Φ e ≠ 0)
    (hq : Q+20*H = P+20*t) (hu : U = (↑(2*H) : ℤ)-t) (L W : ℕ) :
    finrank K (ruled a Φ H Q t W) ≤ finrank K (system a Φ H P U L W) := by
  let : FiniteDimensional K (system a Φ H P U L W) := system_finite reg.sep
  exact LinearMap.finrank_le_finrank_of_injective (toSmall_injective reg hp hq hu L W)

end
end EPI.Roster.Transform
