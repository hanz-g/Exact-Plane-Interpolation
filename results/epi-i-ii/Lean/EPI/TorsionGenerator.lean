import EPI.TorsionComparison

/-! The marked Coble sample supplies all the hypotheses. In particular its double member generates the one-dimensional restriction space at degree zero. -/
namespace EPI.Incidence.Coble.Torsion
noncomputable section
set_option autoImplicit false
open Finset Module
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {x : Fin 2 → K} {y : Fin 2 → L}

variable {k d n : ℕ}

open Marked

theorem MarkedPair.frame [CharZero K] [IsAlgClosed K] [IsAlgClosed L]
    {e : FieldOfDefinition →+* K} (t : MarkedPair p (site (point e)) w) (u : Primitive a) :
    ∃ f g x y, Frame p (site (point e)) w a f g x y := by
  obtain ⟨f,g,c,h,l,m,q⟩ := t.equations u
  have e' : f.totalDegree = g.totalDegree := by exact_mod_cast c.degree.trans l.degree.symm
  obtain ⟨x,r⟩ := choose_direction c.nz (by have := u.degree; have := c.degree;omega)
  obtain ⟨y,s,b⟩ := r.lift q e'
  have i := sites_injective e
  have z := sample_bound e
  exact ⟨f,g,x,y,⟨t,i,u.toNull,c,l,h,m,q,r,s,b,u.sample_one e,u.first e t.dim,
    u.sample_pencil e,full_primitive z i u (u.sample_one e),
    full_primitive (z.transfer t.dim) (t.inj i) u (u.first e t.dim)⟩⟩

theorem Frame.generator (t : Frame p v w a f g x y) :
    ∃ z ∈ tower v f a 2 0, z ≠ 0 ∧ ∀ s ∈ tower v f a 2 0, ∃ c : K, s = c • z := by
  have d := second_dimension t.left t.first t.second
  obtain ⟨z,m,q⟩ := (Submodule.ne_bot_iff _).mp
    (mt Submodule.finrank_eq_zero.mpr (d.trans_ne one_ne_zero))
  have h : Submodule.span K {z} = tower v f a 2 0 := by
    apply Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem];exact m)
    rw [d,finrank_span_singleton q]
  refine ⟨z,m,q,fun s l => ?_⟩
  rw [← h,Submodule.mem_span_singleton] at l
  exact l.imp fun _ j => j.symm

theorem defect_of_base (l : 0 ≤ a.1) (y : Fin 2 → L) (d : ℕ)
    (q : tower w g a k 0 ≠ ⊥) :
    Defect (tower w g a k) (res g (vanishAt y)) d := by
  obtain ⟨z,m,e⟩ := (Submodule.ne_bot_iff _).mp q
  have h := layer_power le_rfl (linear_layer w g y) d
  rw [smul_zero,mul_one] at h
  have t := layer_mul le_rfl (multiple_degree l k) h m
  rw [zero_add,add_zero] at t
  exact ⟨z,⟨layer_mono w g _ (Nat.zero_le d) m,t⟩,e⟩

end
end EPI.Incidence.Coble.Torsion
