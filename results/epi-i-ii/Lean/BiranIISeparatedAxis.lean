import BiranIIAxisSaturated
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Noetherian.Defs

/-! Differentiation removes power torsion in a single axis on a characteristic-zero chart. -/
namespace BiranII
noncomputable section
variable {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]

omit [CharZero K] in
theorem axis_dpow (D : Module.End K A) (hD : derivationRule D)
    (g : A) (hg : D g = 1) (n : ℕ) :
    D (g^(n+1)) = ((n+1 : ℕ) : A) * g^n := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    calc
      D (g^(n+1+1)) = D (g^(n+1)) * g + g^(n+1) * D g := by
        rw [pow_succ g (n+1), hD]
      _ = (((n+1+1 : ℕ) : A)) * g^(n+1) := by
        rw [ih,hg,pow_succ g n]
        push_cast
        ring

theorem differential_ideal_axis [IsNoetherianRing A]
    (D : Module.End K A) (hD : derivationRule D) (g : A) (hg : D g = 1)
    (J : Ideal A) (hJ : ∀ x ∈ J, D x ∈ J) (a : A) (ha : g*a ∈ J) : a ∈ J := by
  let C : ℕ → Ideal A := fun n => J.colon {g^n}
  have memC (n : ℕ) (y : A) : y ∈ C n ↔ g^n*y ∈ J := by
    simp only [C,Submodule.mem_colon_singleton,smul_eq_mul,mul_comm y]
  have monoC : Monotone C := monotone_nat_of_le_succ (fun n y hy => by
    apply (memC _ _).2
    simpa only [pow_succ',mul_assoc] using J.mul_mem_left g ((memC n y).1 hy))
  let chain : ℕ →o Submodule A A := ⟨C,monoC⟩
  obtain ⟨N,hN⟩ := (monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian A A from inferInstance)) chain
  let T (y : A) : Prop := ∃ m : ℕ, g^m*y ∈ J
  let P (n : ℕ) : Prop := ∀ y, T y → g^n*y ∈ J
  have uniform : P N := by
    intro y hy
    obtain ⟨m,hm⟩ := hy
    apply (memC N y).1
    have h : C N = C (max N m) := hN _ (le_max_left _ _)
    rw [h]
    exact monoC (le_max_right N m) ((memC m y).2 hm)
  have diffT (y : A) (hy : T y) : T (D y) := by
    obtain ⟨m,h⟩ := hy
    cases m with
    | zero =>
      refine ⟨0,?_⟩
      simpa using hJ y (by simpa using h)
    | succ m =>
      refine ⟨m+1+1,?_⟩
      have e := hJ _ h
      rw [hD,axis_dpow D hD g hg m] at e
      have ee := J.sub_mem (J.mul_mem_left g e) (J.mul_mem_left ((m+1 : ℕ) : A) h)
      convert ee using 1; simp only [pow_succ]; ring
  have desc (n : ℕ) (hp : P (n+1)) : P n := by
    intro y hy
    have e := hJ _ (hp y hy)
    rw [hD,axis_dpow D hD g hg n] at e
    have ee := J.sub_mem e (hp (D y) (diffT y hy))
    have ca : (((n+1:ℕ):A) * g^n) * y ∈ J := by
      simpa only [add_sub_cancel_right] using ee
    let v := algebraMap K A (((n+1:ℕ):K)⁻¹)
    have unit : v*((n+1:ℕ):A)=1 := by
      unfold v
      rw [← map_natCast (algebraMap K A),← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),map_one]
    have eee := J.mul_mem_left v ca
    simpa only [← mul_assoc,unit,one_mul] using eee
  have allzero : ∀ n, P n → P 0 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun hp => ih (desc n hp)
  have ht : T a := ⟨1,by simpa using ha⟩
  simpa only [pow_zero,one_mul] using (allzero N uniform) a ht

theorem separated_axes_dvd [IsNoetherianRing A]
    (D : Module.End K A) (hD : derivationRule D) (f g : A)
    (hf : D f = 0) (hg : D g = 1) (a : A) (ha : f ∣ a*g) : f ∣ a := by
  let J : Ideal A := Ideal.span {f}
  have closed (x : A) (hx : x ∈ J) : D x ∈ J := by
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [hD,hf,zero_mul,zero_add]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  apply Ideal.mem_span_singleton.mp
  exact differential_ideal_axis D hD g hg J closed a
    (Ideal.mem_span_singleton.mpr (by simpa only [mul_comm g] using ha))

theorem smooth_frame_centered_axis_dvd [IsNoetherianRing A] (T : Frame K A)
    (p : A →ₐ[K] K) (a : A)
    (ha : centerFun p T.x ∣ a * centerFun p T.y) : centerFun p T.x ∣ a := by
  apply separated_axes_dvd T.Y T.hy (centerFun p T.x) (centerFun p T.y) _ _ a ha
  · rw [centerFun,map_sub,T.yx,derivation_constant _ T.hy,sub_zero]
  · rw [centerFun,map_sub,T.yy,derivation_constant _ T.hy,sub_zero]
end
end BiranII
