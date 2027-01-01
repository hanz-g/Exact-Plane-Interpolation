import EPI.ImplicitSextic

/-! Paired affine sites and the two independent normal covectors.
Only ten nonvanishing checks at the fixed residue field are needed. -/
namespace EPI.Roster.Direct
open EPI.Sextic.Sample EPI.Roster.Rect EPI.Roster.Transform Polynomial
noncomputable section
set_option autoImplicit false
abbrev side (p : Pair) (s : Bool) : Contact := (p.1,p.2,s)
abbrev pairOf (e : Contact) : Pair := (e.1,e.2.1)
abbrev number (e : Contact) : Fin 10 := unpair.symm (pairOf e)

theorem unpair_number (e : Contact) : unpair (number e) = pairOf e := unpair.apply_symm_apply _

def D {S : Type*} [CommRing S] (a b : S) := gx a * gy b - gy a * gx b

theorem D_map {S L : Type*} [CommRing S] [CommRing L] (f : S →+* L) (a b : S) :
    f (D a b) = D (f a) (f b) := by
  simp only [D,gx,gy,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_one]

theorem D_mod : ∀ p : Pair,
    D (reduce (point (side p false))) (reduce (point (side p true))) ≠ 0 := by
  simp only [reduce_point,side]
  decide +kernel

variable (K : Type*) [Field K] [CharZero K] [IsAlgClosed K]

theorem transverse (p : Pair) :
    D (coords K (side p false)) (coords K (side p true)) ≠ 0 := by
  intro h
  rw [coords,Function.comp_apply,Function.comp_apply,← D_map] at h
  have z := embed_injective K (h.trans (map_zero _).symm)
  apply D_mod p
  rw [← D_map,z,map_zero]

def siteOf (a : K) : K × K := (Ux a / W a, Uy a / W a)

def site (p : Pair) := siteOf K (coords K (side p false))

theorem w_ne (e : Contact) : W (coords K e) ≠ 0 :=
  pow_ne_zero _ ((coords_regular K).nonzero e)

theorem site_eq (e : Contact) : site K (pairOf e) = siteOf K (coords K e) := by
  rcases e with ⟨g,i,s⟩
  cases s
  · rfl
  obtain ⟨hx,hy⟩ := model_pair K (i,g)
  exact Prod.ext ((div_eq_div_iff (w_ne K (g,i,false)) (w_ne K (g,i,true))).mpr hx)
    ((div_eq_div_iff (w_ne K (g,i,false)) (w_ne K (g,i,true))).mpr hy)

theorem at_site (e : Contact) :
    Ux (coords K e) = W (coords K e) * (site K (pairOf e)).1 ∧
    Uy (coords K e) = W (coords K e) * (site K (pairOf e)).2 := by
  rw [site_eq,siteOf]
  exact ⟨(mul_div_cancel₀ _ (w_ne K e)).symm,(mul_div_cancel₀ _ (w_ne K e)).symm⟩

end
end EPI.Roster.Direct
