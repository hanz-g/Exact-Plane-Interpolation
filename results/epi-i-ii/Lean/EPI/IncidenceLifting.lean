import EPI.IncidenceNewton

/-! Multivariate Hensel lifting from a prescribed finite precision, with uniqueness already in the first residue class. -/
namespace EPI.Incidence
noncomputable section
set_option autoImplicit false
open Finset Matrix

variable {ι R S : Type*} [CommRing R] [CommRing S]
  {p : R} {f : R →+* S} {s : ι → S} {F : Equations ι} {B : Matrix ι ι R}

theorem Complete.pointwise (h : Complete p) {u : ℕ → ι → R}
    (v : ∀ n, Van (p^n) (u (n+1)-u n)) :
    ∃ x, ∀ n, Van (p^n) (x-u n) := by
  choose x hx using fun i => h.lift (fun n => u n i) fun n => v n i
  exact ⟨x,fun n i => hx i n⟩

variable [Fintype ι] [DecidableEq ι]

theorem Chart.lift (h : Chart p f F s B) (c : Complete p)
    {x : ι → R} (a : f ∘ x = s) {r : ℕ} (l : 1 ≤ r) (v : Van (p^r) (value F x)) :
    ∃ y, value F y = 0 ∧ f ∘ y = s ∧ Van (p^r) (y-x) ∧
      ∀ z, value F z = 0 → f ∘ z = s → z = y := by
  obtain ⟨y,u⟩ := c.pointwise (h.coherent a l v)
  have e : Van (p^r) (y-x) := by simpa only [digits_first (le_refl r)] using u r
  have b : f ∘ y = s := (h.mod.same (e.weaken (dvd_pow_self p (by omega)))).trans a
  have k : value F y = 0 := by
    funext i
    apply c.sep
    intro n
    have t := dvd_add ((u n).evaluate F i) ((h.precision a l v n).2 i)
    rwa [Pi.sub_apply,sub_add_cancel] at t
  exact ⟨y,k,b,e,fun z p' q => h.injective c q b (p'.trans k.symm)⟩

theorem Chart.hensel (h : Chart p f F s B) (c : Complete p)
    {x : ι → R} (a : f ∘ x = s) {T : Type*} [CommRing T]
    {g : R →+* T} {r : ℕ} (l : 1 ≤ r) (m : Modulus (p^r) g)
    (v : value F (g ∘ x) = 0) :
    ∃ y, value F y = 0 ∧ f ∘ y = s ∧ g ∘ y = g ∘ x ∧
      ∀ z, value F z = 0 → f ∘ z = s → z = y := by
  obtain ⟨y,k,b,e,t⟩ := h.lift c a l (m.zero ((value_map g F x).trans v))
  exact ⟨y,k,b,m.same e,t⟩
end
end EPI.Incidence
