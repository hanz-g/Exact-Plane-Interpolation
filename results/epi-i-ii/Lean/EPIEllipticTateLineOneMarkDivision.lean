import EPIEllipticTateLineAtOneMark

/-! A common zero at the marked point forces a common zero at its partner. At no step is a second Taylor expansion required. -/
namespace EPI.Elliptic.TateLine
noncomputable section
set_option autoImplicit false
open TauCeti Module LinearMap
variable {K : Type*} [NormedField K] [CompleteSpace K] {q a b c u : Kˣ}
    {d e : ℕ} {hq : ‖(q : K)‖ < 1}

variable [IsUltrametricDist K]

variable {F G : Kˣ → K}

variable {p z : Kˣ}

open PowerSeries

variable {ι : Type*} {H : ι → Kˣ → K} {T : ι → PowerSeries K}
    {b₀ : ι → Kˣ} {δ : PowerSeries K}


def Paired (q : Kˣ) (H : ι → Kˣ → K) : Prop :=
  ∀ i, ∃ (j : ι) (a : Kˣ) (k : ℤ), ∀ z, H j (q*z) = ↑(a*z^k) * H i z

omit [CompleteSpace K] [IsUltrametricDist K] in
theorem Paired.partner (f : Paired q H) (w : ∀ i, H i p = 0) (i : ι) : H i (p/q) = 0 := by
  obtain ⟨j,a,k,e⟩ := f i
  have r := e (p/q)
  rw [mul_div_cancel,w] at r
  exact (mul_eq_zero.mp r.symm).resolve_left (Units.ne_zero _)

variable (J : Disc (sq_lt hq) p)

theorem Disc.reduce (t : J.sys.has (detWeight q p) 2 (det q p,δ))
    (hp : cl q p ≠ 1) (h₂ : (2:K) ≠ 0) (hd : 0 < d)
    (f : ∀ i, J.sys.has (b₀ i) (d+2) (H i,T i))
    (h : Paired q H) (u : ∀ i, X ∣ T i) :
    ∃ (G : ι → Kˣ → K) (V : ι → PowerSeries K),
      (∀ i, J.sys.has (b₀ i / detWeight q p) d (G i,V i)) ∧
      Paired q G ∧ (∀ i z, H i z = det q p z * G i z) ∧ ∀ i, T i = δ * V i := by
  have w := fun i => J.vanishes (hq:=hq) (f i) (u i)
  choose G hg e using fun i => (J.toRep (f i)).det_factor (hq:=hq) hd hp h₂ (w i) (h.partner w i)
  choose V hv using fun i => J.exists_germ (hg i)
  refine ⟨G,V,hv,?_,e,fun i => J.remove (hq:=hq) t (f i) (hv i) (e i)⟩
  intro i
  obtain ⟨j,a,k,s⟩ := h i
  refine ⟨j,a/(-p),k+1,divide_step hq hp h₂ (hg j) (hg i) a k ?_⟩
  intro z
  rw [← e,← e,s]

end
end EPI.Elliptic.TateLine
