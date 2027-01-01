import EPIPaperICommonEqualChainIntegralPoles

/-! I, A. From the marked order and central branch data to the two fast ranks via a single horizontal germ. -/

namespace EPI.FastChain.EqualRay
noncomputable section
set_option autoImplicit false
open Finset Polynomial Module
open EPI.Moment EPI.Moment.Rotation EPI.Moment.Rotation.Wide
open EPI.Moment.Line (column clear Source)
open EPI.Incidence.Coble EPI.Mixed
open EPI.Incidence.Coble.TwoWeights.Applications
open EPI.Incidence.Coble.AlgebraicGerm.EqualRay (system powers)
universe u
variable {K F : Type*} [Field K] [Field F] {d n : ℕ}
  {b : Fin 3 → K} {E : ℤ} {p : ℕ → K[X]}
  {t : EPI.Moment.Rotation.Model d n}
  {l s : ℚ}
open EPI.Elliptic EPI.Incidence.Coble.SmoothingWithArcs Cusp FastCurve

section
/-! The prescribed jet lengths of every homogeneous row come from the actual horizontal flag, with the same reduced numerator and denominator as in the rotation. -/
open EPI.Incidence.Coble.ActualTail TwoWeights TwoWeights.BinaryFrame

def weight (t : EPI.Moment.Rotation.Model d n) :=
  TwoWeights.order t.z.den t.z.num.toNat t.a t.b

theorem exact_order (i : ℕ) (h : i < t.a) : t.q i = weight t (t.r.n-i) := by
  have y := actual_uniform_contact t.parameters
  have e : 1/(t.z:ℝ) = 1/((t.z.num.toNat:ℝ)/t.z.den) := by rw [y.numerator.2]
  rw [EPI.Moment.Rotation.Model.q,lengths,e,one_div_div,div_mul_eq_mul_div,
    show (t.z.den:ℝ)*(i+1) = ((t.z.den*(i+1):ℕ):ℝ) by push_cast; rfl,
    Int.floor_div_natCast,Int.floor_natCast,← Int.natCast_div,Int.toNat_sub]
  unfold weight TwoWeights.order
  rw [show t.a - (t.r.n-i) = i+1 by change t.a-(t.a-1-i) = _; omega]

theorem jet_from_flag (h : AtMark.{u} t.r.n p (weight t)) (j : ℕ) (hj : j < t.a) :
    X^(t.q j) ∣ translated t.a j p := by
  obtain ⟨R,_,_,φ,V,B,D,c,v,ht,hu,hc,g,f⟩ := h
  have hn : t.r.n + 1 = t.a := by change t.a-1+1 = t.a; omega
  have y := contact_three (actual_uniform_contact t.parameters)
  have k := translated_orders (mono_order _ _ _ _) (order_step y.le _ _) g f hc ⟨j,by omega⟩
  rw [← translated_scalar φ (c:R) j] at k
  change φ X ^ weight t (t.r.n-j) ∣ (c:R) * φ (translated (t.r.n+1) j p) at k
  rw [hn] at k
  have o : φ (X-C 0) ≠ 0 := by simpa using ht
  have u : ¬ IsUnit (φ (X-C 0)) := by simpa using hu
  have v := branch_order (n:=t.q j) (f:=translated t.a j p) o u
  rw [map_zero,sub_zero] at v
  apply v.mp
  rw [exact_order j hj]
  exact c.isUnit.dvd_mul_left.mp k
end

section
/-! Identify the normalized polynomial of any order with an element of the certified Taylor kernel using only the four branches and the marked local flag. -/
open EPI.Incidence.Coble.ActualTail TwoWeights TwoWeights.BinaryFrame

variable {S : Subdivision t}

theorem Branches.column (h : Branches.{u} S b E p) (hb : Function.Injective b)
    (ha : ∀ i, b i ≠ 0) (i : Fin t.a) :
    ∃ y : degreeLT K (E+1+Line.total t.P i.val+t.R i.val).toNat,
      Line.clear t.a t.P b i.val * y.val = p i.val := by
  obtain ⟨q,r⟩ := h.poles
  have f : Line.clear t.a t.P b i.val ∣ p i.val := by
    apply prod_dvd_of_coprime _ (fun j _ => q _ i.isLt j)
    exact fun j _ j' _ e => (pairwise_coprime_X_sub_C hb e).pow
  obtain ⟨y,e⟩ := f
  refine ⟨⟨y,?_⟩,e.symm⟩
  by_cases hy : y = 0
  · exact hy ▸ Submodule.zero_mem _
  have a := Line.clear_chain ha t.increasing
  have c := a.nonzero _ i.isLt
  have z := r _ i.isLt (e.symm ▸ mul_ne_zero c hy)
  rw [e,natDegree_mul c hy,Nat.cast_add,a.degree _ i.isLt] at z
  rw [mem_degreeLT,degree_eq_natDegree hy]
  exact WithBot.coe_lt_coe.mpr (show y.natDegree < (E+1+Line.total t.P i.val+t.R i.val).toNat by omega)

abbrev Space (t : EPI.Moment.Rotation.Model d n) (b : Fin 3 → K) (E : ℤ) :=
  LinearMap.ker (t.jets b E)

def read (t : EPI.Moment.Rotation.Model d n) (b : Fin 3 → K) (E : ℤ) (i : Fin t.a) :
    Space t b E →ₗ[K] K[X] :=
  (Line.column t.a E (Line.total t.P) t.R (Line.clear t.a t.P b) i.val).comp (Space t b E).subtype

theorem Branches.kernel (h : Branches.{u} S b E p) (hb : Function.Injective b)
    (ha : ∀ i, b i ≠ 0) (g : AtMark.{u} t.r.n p (weight t)) :
    ∃ x : Space t b E, ∀ i : Fin t.a, read t b E i x = p i := by
  choose y hy using h.column hb ha
  have e (i : ℕ) (hi : i < t.a) :
      Line.column t.a E (Line.total t.P) t.R (Line.clear t.a t.P b) i y = p i := by
    rw [Line.column_eq _ hi]
    exact hy ⟨i,hi⟩
  refine ⟨⟨y,?_⟩,fun i => e i i.isLt⟩
  rw [Space,LinearMap.mem_ker]
  funext j a
  rw [EPI.Moment.Rotation.Model.jets,Line.taylorJets,Line.oriented_apply]
  have v := X_pow_dvd_iff.mp (jet_from_flag g j j.isLt) a a.isLt
  change _ = (0:K)
  rw [← v,translated,← lcoeff_apply,map_sum,functional]
  refine sum_congr rfl fun i hi => ?_
  rw [e _ (mem_range.mp hi),map_smul,smul_eq_mul,lcoeff_apply]
  rfl
end

section
/-! A single formal germ detects the normalized kernel. Coefficientwise specialization may use a different scalar for each section. -/
open EPI.Incidence.Coble.ActualTail TwoWeights TwoWeights.BinaryFrame

variable {G : Type*} [AddCommGroup G] [Module F G] {S : Subdivision t}

def coeffCheck (t : EPI.Moment.Rotation.Model d n) (b : Fin 3 → K) (E : ℤ)
    (i : Fin t.a × ℕ) : Space t b E →ₗ[K] K :=
  (lcoeff K i.2).comp (read t b E i.1)

theorem separates (ha : ∀ i, b i ≠ 0) :
    Separates (K:=K) (V:=↥(Space t b E)) (coeffCheck t b E) := by
  intro x hx
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have h : read t b E i x = 0 := by
    ext j
    rw [coeff_zero]
    exact hx (i,j)
  rw [read,LinearMap.comp_apply,Line.column_eq _ i.isLt] at h
  exact (mul_eq_zero.mp h).resolve_left ((Line.clear_chain ha t.increasing).nonzero _ i.isLt)

def AtOneGerm (F : Type*) [Field F] (G : Type*) [AddCommGroup G] [Module F G]
    (S : Subdivision t) (b : Fin 3 → K) (E : ℤ) : Prop :=
  ∃ a : (Fin t.a × ℕ) → G →ₗ[F] F, ∀ x : G, x ≠ 0 →
    ∃ p, (∃ i : Fin t.a, p i.val ≠ 0) ∧ Branches.{u} S b E p ∧ AtMark.{u} t.r.n p (weight t) ∧
      ∀ i j, a (i,j) x = 0 → (p i.val).coeff j = 0

theorem AtOneGerm.bound (h : AtOneGerm.{u} F G S b E)
    (hb : Function.Injective b) (ha : ∀ i, b i ≠ 0) :
    Module.Finite F G ∧ finrank F G ≤ finrank K (Space t b E) := by
  obtain ⟨a,q⟩ := h
  apply (separates ha).support a
  intro x hx
  obtain ⟨p,⟨i,ni⟩,r,g,v⟩ := q x hx
  obtain ⟨y,e⟩ := r.kernel hb ha g
  refine ⟨y,fun f => ni ((e i).symm.trans (by rw [f,map_zero])),?_⟩
  rintro ⟨j,k⟩ hj
  rw [coeffCheck,LinearMap.comp_apply,e]
  exact v j k hj
end

end
end EPI.FastChain.EqualRay
