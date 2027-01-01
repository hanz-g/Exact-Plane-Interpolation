import EPI.NormalizedFaces

/-! The quotient by all contact powers has precisely the inequalities
and normalized equalities of (13.4). -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
variable {d m t w h : ℕ}
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem frame_sum (c : K) (e : Contact) (v : BasisIndex d → K)
    (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6)) :
    boundarySum c e v =
      C (tangent (param c) e)^m * (C (frame c t w e) * scaledSum c e v) := by
  rw [boundarySum,scaledSum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [face_ratio c e a hw ht]
  ring

theorem divided_init (c : K) (e : Contact) (v : BasisIndex d → K) (f : Plane K)
    (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6))
    (eq : numerator c d v = C (product (param c)^m) * f) :
    Initial t (C (frame c t w e) * scaledSum c e v) (arc (param c e) f) := by
  have h := (product_init (param c) e).pow m
  rw [one_mul] at h
  apply h.cancel (pow_ne_zero _ (C_ne_zero.mpr (tangent_nonzero c e)))
  have z := numerator_init c e v
  rw [← ht,frame_sum c e v hw ht,eq,map_pow,map_mul,map_pow] at z
  exact z

theorem divided_normalized (c : K) (e : Contact) (v : BasisIndex d → K)
    (z : Col h (d/6) → K) (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6))
    (eq : numerator c d v = C (product (param c)^m) * encode z) :
    normalized (param c) (phi (coords K)) z t w e = scaledSum c e v := by
  rw [normalized,leading,(divided_init c e v _ hw ht eq).coeff]
  change C ((frame c t w e)⁻¹) * _ = _
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (frame_ne c t w e),map_one,one_mul]

def target (c : K) (h q t w : ℕ) :=
  ruled (param c) (phi (coords K)) h q t w

theorem into_target {c : K} {v : BasisIndex d → K} (hv : Good c m v)
    (hw : d = 6*(d/6)+w) (ht : m+t = 2*(d/6)) (hh : 6*d+2*(d/6) = 20*m+h) :
    ∃ z : target c h (d/6) t w, numerator c d v = C (product (param c)^m) * encode z.val := by
  obtain ⟨f,hf⟩ := divides hv
  let z := read h (d/6) f
  have eq : numerator c d v = C (product (param c)^m) * encode z := by
    rw [show encode z = f from encode_read (degree_divided hh hf)]
    exact hf
  refine ⟨⟨z,(ruled_iff _ _ _).mpr ⟨fun e => (divided_init c e v _ hw ht eq).dvd,?_⟩⟩,eq⟩
  intro g i
  rw [divided_normalized c _ v z hw ht eq,divided_normalized c _ v z hw ht eq,scaled_eq]

end
end EPI.Roster.Direct
