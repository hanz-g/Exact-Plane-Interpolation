import EPIPaperISexticActualAffineImageLocalJet
import EPIPaperISexticActualAffineImageE0Cotangent
import EPIPaperISexticActualAffineImageLocalDimension
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! The actual local ring directly sees two independent first-order values.
Only the already verified affine cotangent surjectivity is used; we do not
construct a K-linear map on the native local residue-field cotangent space. -/
noncomputable section

namespace EPIPaperISexticProj
attribute [local instance] MvPolynomial.gradedAlgebra

universe u
variable (K : Type u) [Field K] (a r : K)
  (ua : IsUnit a) (ub : IsUnit (r*a))
  (ha : a^5 * PaperISexticLift.U r = 1) (hr : PaperISexticLift.quartic r = 0)

local notation "L₀" => ActualE0LocalRing K a ua
local notation "M₀" => IsLocalRing.maximalIdeal L₀

include ha hr in
private theorem actualRightAtSamePrime :
    actualAffineImageParamRead K (r*a) ub = actualAffineImageParamRead K a ua :=
  (actualSameLiftAffineImage_read_eq K a r ua ub ha hr).symm

private theorem jet_snd_mul_maximal (b : K) (vb : IsUnit b)
    (h : actualAffineImageParamRead K b vb = actualAffineImageParamRead K a ua)
    (c g : L₀) (hg : g ∈ M₀) :
    (actualAffineE0LocalJet K a b ua vb h (c*g)).snd =
      actualAffineE0LocalRead K a ua c * (actualAffineE0LocalJet K a b ua vb h g).snd := by
  let j : L₀ →+* TrivSqZeroExt K K := actualAffineE0LocalJet K a b ua vb h
  have hrc : (j c).fst = actualAffineE0LocalRead K a ua c :=
    RingHom.congr_fun (actualAffineE0LocalJet_reduce K a b ua vb h) c
  have hrg : (j g).fst = 0 :=
    (RingHom.congr_fun (actualAffineE0LocalJet_reduce K a b ua vb h) g).trans
      (RingHom.mem_ker.mp ((actualAffineE0LocalRead_ker K a ua).ge hg))
  change (j (c*g)).snd = actualAffineE0LocalRead K a ua c * (j g).snd
  rw [map_mul]
  change (j c).fst * (j g).snd + (j c).snd * (j g).fst = _
  rw [hrc, hrg, mul_zero, add_zero]

variable [CharZero K]

theorem actualAffineE0LocalJetPair_hits (w : K × K) :
    ∃ x : L₀, x ∈ M₀ ∧
      ((actualAffineE0LocalJet K a a ua ua rfl x).snd,
        (actualAffineE0LocalJet K a (r*a) ua ub
          (actualRightAtSamePrime K a r ua ub ha hr) x).snd) = w := by
  obtain ⟨v, hv⟩ := actualAffineE0Cotangent_surjective K a r ua ub ha hr w
  obtain ⟨p, rfl⟩ := (actualAffineE0PointIdeal K a ua).toCotangent_surjective v
  rw [actualAffineE0Cotangent_onClass K a r ua ub ha hr] at hv
  let x : L₀ := algebraMap (AffineImageRing K) L₀ (p : AffineImageRing K)
  have hx : x ∈ M₀ := by
    apply (actualAffineE0LocalRead_ker K a ua).le
    exact RingHom.mem_ker.mpr
      ((RingHom.congr_fun (actualAffineE0LocalRead_base K a ua) (p : AffineImageRing K)).trans
        (RingHom.mem_ker.mp p.property))
  have h₀ := RingHom.congr_fun (actualAffineE0LocalJet_base K a a ua ua rfl)
    (p : AffineImageRing K)
  have h₁ := RingHom.congr_fun (actualAffineE0LocalJet_base K a (r*a) ua ub
    (actualRightAtSamePrime K a r ua ub ha hr)) (p : AffineImageRing K)
  refine ⟨x, hx, ?_⟩
  calc
    ((actualAffineE0LocalJet K a a ua ua rfl x).snd,
      (actualAffineE0LocalJet K a (r*a) ua ub
        (actualRightAtSamePrime K a r ua ub ha hr) x).snd) =
        ((actualAffineImageParamJet K a ua (p : AffineImageRing K)).snd,
          (actualAffineImageParamJet K (r*a) ub (p : AffineImageRing K)).snd) :=
      congrArg₂ (fun x y : K => (x,y))
        (congrArg (fun z : TrivSqZeroExt K K => z.snd) h₀)
        (congrArg (fun z : TrivSqZeroExt K K => z.snd) h₁)
    _ = w := hv

include r ub ha hr in
theorem actualAffineE0Local_maximal_not_principal_direct : ¬ (IsLocalRing.maximalIdeal L₀).IsPrincipal := by
  intro hp
  obtain ⟨g, hg⟩ := hp
  change M₀ = Ideal.span ({g} : Set L₀) at hg
  have hgm : g ∈ M₀ := hg.symm ▸ Ideal.mem_span_singleton_self g
  have hgen (x : L₀) (hx : x ∈ M₀) : ∃ c : L₀, c*g = x := by
    rw [hg] at hx
    exact Ideal.mem_span_singleton'.mp hx
  obtain ⟨x, hxm, hx⟩ := actualAffineE0LocalJetPair_hits K a r ua ub ha hr (1,0)
  obtain ⟨y, hym, hy⟩ := actualAffineE0LocalJetPair_hits K a r ua ub ha hr (0,1)
  obtain ⟨c, hc⟩ := hgen x hxm
  obtain ⟨d, hd⟩ := hgen y hym
  let hb := actualRightAtSamePrime K a r ua ub ha hr
  let j₀ : L₀ →+* TrivSqZeroExt K K := actualAffineE0LocalJet K a a ua ua rfl
  let j₁ : L₀ →+* TrivSqZeroExt K K := actualAffineE0LocalJet K a (r*a) ua ub hb
  have hc₀ : actualAffineE0LocalRead K a ua c * (j₀ g).snd = 1 :=
    (jet_snd_mul_maximal K a ua a ua rfl c g hgm).symm.trans
      ((congrArg (fun z : L₀ => (j₀ z).snd) hc).trans (congrArg Prod.fst hx))
  have hc₁ : actualAffineE0LocalRead K a ua c * (j₁ g).snd = 0 :=
    (jet_snd_mul_maximal K a ua (r*a) ub hb c g hgm).symm.trans
      ((congrArg (fun z : L₀ => (j₁ z).snd) hc).trans (congrArg Prod.snd hx))
  have hd₁ : actualAffineE0LocalRead K a ua d * (j₁ g).snd = 1 :=
    (jet_snd_mul_maximal K a ua (r*a) ub hb d g hgm).symm.trans
      ((congrArg (fun z : L₀ => (j₁ z).snd) hd).trans (congrArg Prod.snd hy))
  have hcne : actualAffineE0LocalRead K a ua c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hc₀
    exact zero_ne_one hc₀
  have hg₁ : (j₁ g).snd = 0 := (mul_eq_zero.mp hc₁).resolve_left hcne
  rw [hg₁, mul_zero] at hd₁
  exact zero_ne_one hd₁

include r ub ha hr in
theorem actualAffineE0Local_not_regular_direct : ¬ IsRegularLocalRing L₀ := by
  intro h
  let : IsRegularLocalRing L₀ := h
  have hd : ringKrullDim L₀ ≤ (1 : WithBot ℕ∞) := by
    simpa only [Nat.cast_one] using Ring.krullDimLE_iff.mp
      (actualAffineImage_local_dimension_le_one K (actualAffineE0PointIdeal K a ua))
  have he : (Module.finrank (IsLocalRing.ResidueField L₀)
      (IsLocalRing.CotangentSpace L₀) : WithBot ℕ∞) = ringKrullDim L₀ :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace L₀).mp h
  have hle : Module.finrank (IsLocalRing.ResidueField L₀)
      (IsLocalRing.CotangentSpace L₀) ≤ 1 := by
    exact_mod_cast (he.le.trans hd)
  exact actualAffineE0Local_maximal_not_principal_direct K a r ua ub ha hr
    ((IsLocalRing.finrank_cotangentSpace_le_one_iff (R := L₀)).mp hle)

end EPIPaperISexticProj
