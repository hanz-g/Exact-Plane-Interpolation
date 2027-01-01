import EPI.BridgeSpeed

/-! The contact value of the actual seam error, with the ten other factors retained in the row weight. No abstract identification of normal or tangent spaces is assumed. -/
namespace EPI.Incidence.Coble.Bridge
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPIOneMarkedRees Image MvPolynomial
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] {m n : ℕ}

variable {s q P : Bin K} {F G : Bin (Bin K)}
variable {x : Point K} {e : FieldOfDefinition →+* K} {a b : K}

variable {l : EPI.Incidence.value Marked.system x = 0} {o : Marked.Open x}

open Module

variable {u v : D K} {dx : Point K} {f g : D (Bin K)}

variable {t : Point (D K)}

variable {i j : Fin 11} {c y : K}

theorem evaluate_ruled (x : Point K) (a : K) (u : D K) :
    deval u (ruled x a) = scalar (x 4) * ∏ i, valFiber a (parameters x i) u := by
  simp only [ruled,map_mul,eval_fixed,aeval_C,map_prod,eval_fiber]
  rfl

theorem other_factors (u : D K) (h : u.fst ≠ 0) (c : parameters x i = quotient u.fst)
    (a : K) : (∏ j ∈ univ.erase i, valFiber a (parameters x j) u).fst =
      (∏ j ∈ univ.erase i, (parameters x i - parameters x j)) * u.fst^10 := by
  let φ := TrivSqZeroExt.fstHom K K K
  change φ (∏ j ∈ univ.erase i, valFiber a (parameters x j) u) = _
  rw [map_prod]
  simp only [φ,TrivSqZeroExt.fstHom_apply,factor_value _ _ _ h,← c,prod_mul_distrib,
    prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

theorem rule (u : D K) (h : u.fst ≠ 0) (c : parameters x i = quotient u.fst)
    (a : K) : (-deval u (ruled x a)).snd =
       weight x i * u.fst^10 * (valFiber a (parameters x i) u).snd := by
  rw [evaluate_ruled,← mul_prod_erase _ _ (mem_univ i),mul_comm (valFiber _ _ _),
    ← mul_assoc,at_root a h c,scale_eps,TrivSqZeroExt.snd_neg,
    TrivSqZeroExt.fst_mul,other_factors u h c]
  simp only [eps,jet_snd,scalar,jet_fst,weight]
  ring

theorem contact_value (o : Marked.Open x) (l : EPI.Incidence.value Marked.system x = 0)
    (t : Unpaired (vary x dx)) (a : K) (j : Label) (c : parameters x i = quotient (contact x j)) :
    normalized x (variation x dx a).val j =
      weight x i * speed a (parameters x i) (contact (vary x dx) j) := by
  let u := contact (vary x dx) j
  have h : u.fst ≠ 0 := o.nonzero j
  have z := eval_error u (error_origin o l dx a)
  rw [errorFast,map_sub,moving_zero o t j,zero_sub] at z
  have d := congrArg TrivSqZeroExt.snd z
  rw [rule u h c,eps,jet_snd] at d
  change atPair u.fst 1 (movingOld (vary x dx) - ruled x a).snd / u.fst^11 =
    weight x i * speed a (parameters x i) u
  rw [← d,speed,← mul_div_assoc,div_eq_div_iff (pow_ne_zero _ h) h]
  ring

end
end EPI.Incidence.Coble.Bridge
