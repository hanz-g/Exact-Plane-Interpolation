import EPI.NumeratorInitial
import EPI.RuledExamples

/-! The signed derivative identity makes the normal scale common
to each pair. All powers in the frame are accounted for explicitly. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {d m t w : ℕ}
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem tangent_nonzero (c : K) (e : Contact) : tangent (param c) e ≠ 0 := by
  rw [tangent_formula]
  exact Finset.prod_ne_zero_iff.mpr fun _ hb =>
    sub_ne_zero.mpr ((param_inj c).ne (Finset.mem_erase.mp hb).1.symm)

def ratio (c : K) (e : Contact) :=
  W (coords K e)^6 / tangent (param c) e ^ 2

theorem ratio_eq (c : K) (g : Fin 5) (i : Fin 2) :
    ratio c (g,i,false) = ratio c (g,i,true) := by
  apply (div_eq_div_iff (pow_ne_zero 2 (tangent_nonzero c _))
    (pow_ne_zero 2 (tangent_nonzero c _))).mpr
  have z := tangent_signed c g i
  rw [add_comm,← eq_neg_iff_add_eq_zero] at z
  have h := congrArg (· ^ 2) z
  rw [neg_sq,mul_pow,mul_pow] at h
  unfold W
  linear_combination h

def atNode (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]
    (p : Pair) (a : BasisIndex d) :=
  (site K p).1 ^ ix a * (site K p).2 ^ iy a

theorem tr_at (c : K) (e : Contact) (a : BasisIndex d) :
    (tr c a).eval (param c e) =
      W (coords K e) ^ (iw a + ix a + iy a) * atNode K (pairOf e) a := by
  simp only [tr,mono,Ux,Uy,W,eval_add,eval_mul,eval_pow,eval_one,eval_ofNat,param_eval]
  change W (coords K e)^iw a * Ux (coords K e)^ix a * Uy (coords K e)^iy a = _
  rw [(at_site K e).1,(at_site K e).2,atNode,mul_pow,mul_pow,pow_add,pow_add]
  unfold W
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem split_scalar (a : BasisIndex d) (u g : K) (hg : g ≠ 0)
    (hw : d = 6*(d/6) + w) (ht : m+t = 2*(d/6)) :
    u ^ (iw a + ix a + iy a) * (g^2)^power a =
      g^m * (g^t*u^w) * (u^6/g^2)^(d/6-power a) := by
  have f := weight a
  have p := power_le a
  have u₀ : iw a + ix a + iy a = w + 6*(d/6-power a) := by omega
  have g₀ : m+t = 2*power a + 2*(d/6-power a) := by omega
  rw [u₀,pow_add,← mul_assoc (g^m),← pow_add g,g₀,pow_add g,div_pow,
    ← pow_mul,← pow_mul,← pow_mul]
  field_simp

def scaledFace (c : K) (e : Contact) (a : BasisIndex d) :=
  C (atNode K (pairOf e) a * ratio c e ^ (d/6-power a)) * X^(d/6-power a)

def scaledSum (c : K) (e : Contact) (v : BasisIndex d → K) :=
  ∑ a, C (v a) * scaledFace c e a

theorem scaled_eq (c : K) (v : BasisIndex d → K) (g : Fin 5) (i : Fin 2) :
    scaledSum c (g,i,false) v = scaledSum c (g,i,true) v := by
  unfold scaledSum scaledFace
  rw [ratio_eq]

def frame (c : K) (t w : ℕ) (e : Contact) :=
  tangent (param c) e ^ t * phi (coords K) e ^ w

theorem frame_ne (c : K) (t w : ℕ) (e : Contact) : frame c t w e ≠ 0 :=
  mul_ne_zero (pow_ne_zero t (tangent_nonzero c e)) (pow_ne_zero w (w_ne K e))

theorem face_ratio (c : K) (e : Contact) (a : BasisIndex d)
    (hw : d = 6*(d/6) + w) (ht : m+t = 2*(d/6)) :
    face c e a = C (tangent (param c) e)^m * (C (frame c t w e) * scaledFace c e a) := by
  have eq := split_scalar a (W (coords K e)) (tangent (param c) e) (tangent_nonzero c e) hw ht
  rw [face,tr_at,scaledFace,frame,ratio]
  rw [show phi (coords K) e = W (coords K e) from rfl]
  simp only [map_mul,map_pow]
  have eq' := congrArg (C : K →+* K[X]) eq
  simp only [map_mul,map_pow] at eq'
  linear_combination C (atNode K (pairOf e) a) * X^(d/6-power a) * eq'

end
end EPI.Roster.Direct
