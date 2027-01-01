import BiranIINativeOriginalMovingDirectionTaylorDerivative
import BiranIIFatPoints
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Paper II (11.3), first-direction movement at the generic slope of the
same actual first blow-up pivot. Clear denominators in the genuine
polynomial families of native sections, apply their checked derivative
lowering, and compare their leading spaces. No extra maximal-rank or
derivative-image hypothesis. This is the generic row-rank step; an
actual global surface H0 identification and rank-open specialization
remain separate. -/
namespace BiranII.NativeOriginalMovingDirectionGenericRank
open EPIOneMarkedRees EPI.Incidence.Coble.PlaneBlowup
open BiranII.NativeOriginalMovingDirectionTaylorDerivative
open BiranII.NativeOriginalFirstDirectionStrictQuotient
open BiranII LinearMap Module
open scoped BigOperators nonZeroDivisors
set_option autoImplicit false
noncomputable section
universe u w
variable {k L : Type u} [Field k] [Field L]
  [Algebra (Polynomial k) L] [IsFractionRing (Polynomial k) L]
variable {J : Type w} [Fintype J]

/-- A row of the actual polynomial family at its generic slope. -/
def genericDirectionRow (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (x : J → L) (a b : ℕ) : L :=
  ∑ j, algebraMap (Polynomial k) L (slopeHasseRow (strict p i ℓ (f j)) a b) * x j

def genericDirectionLayer (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (n : ℕ) : (J → L) →ₗ[L] Layer L n :=
  LinearMap.pi fun a => ∑ j,
    (algebraMap (Polynomial k) L (slopeHasseRow (strict p i ℓ (f j)) a.val a.rev.val)) •
      (LinearMap.proj j : (J → L) →ₗ[L] L)

omit [IsFractionRing (Polynomial k) L] in
theorem genericDirectionLayer_apply (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (n : ℕ) (x : J → L) (a : Fin (n+1)) :
    genericDirectionLayer p i ℓ f n x a = genericDirectionRow p i ℓ f x a.val a.rev.val := by
  simp only [genericDirectionLayer,genericDirectionRow,LinearMap.pi_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

omit [IsFractionRing (Polynomial k) L] in
theorem actual_genericDirection_flag_iff (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (n : ℕ) (x : J → L) :
    x ∈ orderFlag (genericDirectionLayer p i ℓ f) n ↔
      ∀ a b : ℕ, a+b<n → genericDirectionRow p i ℓ f x a b = 0 := by
  rw [flag_membership]
  constructor
  · intro h a b hab
    let j : Fin (a+b+1) := ⟨a,by omega⟩
    have hj : j.rev.val = b := by
      have e := rev_total j
      change a + j.rev.val = a+b at e
      omega
    have e := congrFun (h (a+b) hab) j
    rw [genericDirectionLayer_apply,hj] at e
    exact e
  · intro h m hm
    funext j
    rw [genericDirectionLayer_apply]
    exact h j.val j.rev.val (by rwa [rev_total j])

omit [IsFractionRing (Polynomial k) L] in
theorem genericDirectionRow_smul (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k)
    (x : J → L) (d : L) (a b : ℕ) :
    genericDirectionRow p i ℓ f (d • x) a b = d * genericDirectionRow p i ℓ f x a b := by
  unfold genericDirectionRow
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

omit [IsFractionRing (Polynomial k) L] in
theorem actual_map_nativeMovingDirectionFamilyRow
    (p : k × k) (i : Fin 2) (ℓ : ℕ) (f : J → R k) (c : J → Polynomial k) (a b : ℕ) :
    algebraMap (Polynomial k) L (nativeMovingDirectionFamilyRow p i ℓ f c a b) =
      genericDirectionRow p i ℓ f (fun j => algebraMap (Polynomial k) L (c j)) a b := by
  simp only [nativeMovingDirectionFamilyRow,genericDirectionRow,map_sum,map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

def slopeTopDerivative (n : ℕ) : Layer L (n+1) →ₗ[L] Layer L n :=
  LinearMap.pi fun a : Fin (n+1) =>
    ((a.rev.val+1 : ℕ) : L) • (LinearMap.proj a.castSucc : Layer L (n+1) →ₗ[L] L)

theorem slopeTopDerivative_apply (n : ℕ) (z : Layer L (n+1)) (a : Fin (n+1)) :
    slopeTopDerivative n z a = ((a.rev.val+1 : ℕ) : L) * z a.castSucc := by
  simp only [slopeTopDerivative,LinearMap.pi_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

/-- Every generic top form of order n+1 has its actual slope derivative
in the lower leading space. Clearing denominators produces the actual
native polynomial family on the unchanged pivot. -/
theorem actual_generic_native_moving_direction_leading_derivative
    [CharZero k] (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) (x : J → L)
    (hx : x ∈ orderFlag (genericDirectionLayer p i ℓ f) (n+1)) :
    ∃ y : J → L, y ∈ orderFlag (genericDirectionLayer p i ℓ f) n ∧
      genericDirectionLayer p i ℓ f n y =
        slopeTopDerivative n (genericDirectionLayer p i ℓ f (n+1) x) := by
  classical
  let _ : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial k)) x
  have hcExists (j : J) : ∃ c : Polynomial k,
      algebraMap (Polynomial k) L c = algebraMap (Polynomial k) L (d : Polynomial k) * x j := by
    obtain ⟨c,hc⟩ := hd j
    exact ⟨c,by simpa only [Algebra.smul_def] using hc⟩
  choose c hc using hcExists
  let D : L := algebraMap (Polynomial k) L (d : Polynomial k)
  have hD : D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) L)).mpr
    (nonZeroDivisors.coe_ne_zero d)
  have hscale : (fun j => algebraMap (Polynomial k) L (c j)) = D • x :=
    funext fun j => hc j
  have hclear (a b : ℕ) :
      algebraMap (Polynomial k) L (nativeMovingDirectionFamilyRow p i ℓ f c a b) =
        D * genericDirectionRow p i ℓ f x a b := by
    rw [actual_map_nativeMovingDirectionFamilyRow,hscale,genericDirectionRow_smul]
  have hRows (a b : ℕ) (hab : a+b<n+1) :
      nativeMovingDirectionFamilyRow p i ℓ f c a b = 0 := by
    apply IsFractionRing.injective (Polynomial k) L
    rw [hclear,map_zero,(actual_genericDirection_flag_iff p i ℓ f (n+1) x).mp hx a b hab,mul_zero]
  have hNative (t : k) : directionJetZero p i t (n+1)
      (nativeMovingDirectionFamilyCoefficient p i ℓ f hOrder c t) := by
    apply (actual_native_moving_direction_family_jet_iff p i ℓ (n+1) f hOrder c t).mpr
    intro a b hab
    rw [hRows a b hab,Polynomial.eval_zero]
  obtain ⟨hLower,hTop⟩ := actual_native_moving_direction_family_lowering p i ℓ n f hOrder c hNative
  have hLowerRows (a b : ℕ) (hab : a+b<n) :
      nativeMovingDirectionFamilyRow p i ℓ f (fun j => Polynomial.derivative (c j)) a b = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    exact (actual_native_moving_direction_family_jet_iff p i ℓ n f hOrder
      (fun j => Polynomial.derivative (c j)) t).mp (hLower t) a b hab
  let y : J → L := (-D⁻¹) • (fun j => algebraMap (Polynomial k) L (Polynomial.derivative (c j)))
  have hyRow (a b : ℕ) : genericDirectionRow p i ℓ f y a b =
      -D⁻¹ * algebraMap (Polynomial k) L
        (nativeMovingDirectionFamilyRow p i ℓ f (fun j => Polynomial.derivative (c j)) a b) := by
    change genericDirectionRow p i ℓ f
      ((-D⁻¹) • (fun j => algebraMap (Polynomial k) L (Polynomial.derivative (c j)))) a b = _
    rw [genericDirectionRow_smul,← actual_map_nativeMovingDirectionFamilyRow]
  refine ⟨y,(actual_genericDirection_flag_iff p i ℓ f n y).mpr ?_,?_⟩
  · intro a b hab
    rw [hyRow,hLowerRows a b hab,map_zero,mul_zero]
  · funext a
    rw [genericDirectionLayer_apply,slopeTopDerivative_apply,genericDirectionLayer_apply]
    have hcast : a.castSucc.rev.val = a.rev.val+1 := by
      have h₀ := rev_total a
      have h₁ := rev_total a.castSucc
      change a.val + a.castSucc.rev.val = n+1 at h₁
      omega
    rw [Fin.val_castSucc,hcast,hyRow,hTop a.val a.rev.val (rev_total a),map_neg,map_nsmul,hclear]
    simp only [nsmul_eq_mul]
    field_simp [hD]

theorem actual_generic_native_moving_direction_rank_step
    [CharZero k] (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) :
    outerSize (genericDirectionLayer (L := L) p i ℓ f) (n+1) ≤
      outerSize (genericDirectionLayer (L := L) p i ℓ f) n + 1 := by
  let _ : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective (Polynomial k) L)
  let F := genericDirectionLayer (L := L) p i ℓ f
  let U := initialSpace F (n+1)
  let W := initialSpace F n
  have hImage (z : U) : slopeTopDerivative n z.val ∈ W := by
    obtain ⟨x,hx,hz⟩ := Submodule.mem_map.mp z.property
    obtain ⟨y,hy,he⟩ := actual_generic_native_moving_direction_leading_derivative p i ℓ n f hOrder x hx
    exact Submodule.mem_map.mpr ⟨y,hy,he.trans (congrArg (slopeTopDerivative n) hz)⟩
  let g₁ : U →ₗ[L] W := ((slopeTopDerivative n).comp U.subtype).codRestrict W hImage
  let g₂ : U →ₗ[L] L := (LinearMap.proj (Fin.last (n+1))).comp U.subtype
  let g : U →ₗ[L] W × L := g₁.prod g₂
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    funext a
    refine Fin.lastCases ?_ (fun j => ?_) a
    · exact congrArg Prod.snd hxy
    · have e := congrArg (fun z : W × L => z.1.val j) hxy
      change slopeTopDerivative n x.val j = slopeTopDerivative n y.val j at e
      rw [slopeTopDerivative_apply,slopeTopDerivative_apply] at e
      have hnz : ((j.rev.val+1 : ℕ) : L) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j.rev.val
      exact mul_left_cancel₀ hnz e
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := g) hg
  rw [Module.finrank_prod,Module.finrank_self] at hdim
  exact hdim

/-- The exact dimension second difference at the generic slope for this
fixed native polynomial section roster. -/
theorem actual_generic_native_moving_direction_discrete_convex
    [CharZero k] (p : k × k) (i : Fin 2) (ℓ n : ℕ) (f : J → R k)
    (hOrder : ∀ j, f j ∈ markedIdeal p ^ ℓ) :
    2 * Module.finrank L (orderFlag (genericDirectionLayer (L := L) p i ℓ f) (n+1)) ≤
      Module.finrank L (orderFlag (genericDirectionLayer (L := L) p i ℓ f) n) +
      Module.finrank L (orderFlag (genericDirectionLayer (L := L) p i ℓ f) (n+2)) + 1 := by
  have h := actual_generic_native_moving_direction_rank_step (L := L) p i ℓ n f hOrder
  have h₀ := initial_step (genericDirectionLayer (L := L) p i ℓ f) n
  have h₁ := initial_step (genericDirectionLayer (L := L) p i ℓ f) (n+1)
  rw [show n+1+1 = n+2 by omega] at h₁
  omega

end
end BiranII.NativeOriginalMovingDirectionGenericRank
