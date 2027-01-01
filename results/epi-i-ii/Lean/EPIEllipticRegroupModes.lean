import EPIEllipticWeightedTerms

/-! Regroup the entire Fourier sum over the finite column set. No double counting, including the diagonal. -/
namespace EPI.Elliptic
noncomputable section
set_option autoImplicit false
open Finset

variable {n d e j : ℕ} {h N v u : ℤ} {l : ℕ → ℤ}

open scoped Classical
variable {K : Type*} [Field K] {t : ℕ} {k : ℕ}

open PowerSeries
variable {L : (PowerSeries K)ˣ} {ξ : PowerSeries K}

open scoped PowerSeries.WithPiTopology
variable {S : Type*} [Field S] {f : PowerSeries K →+* S} {P R T : Sˣ}
variable {a c : ℤ → ℤ → S} {i : Index n l}

theorem single_orbit (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (t : f X = T.val) (g : Normalized n h N (unitMap f L) c) (ξ : PowerSeries K)
    (y : j ≤ n) (k : ℕ) (a : ℤ × ℕ) :
    (∑ i : Index n l, f (term n h N l (freq N l i.1 i.2) i.1 j k L ξ a) *
        asColumn n h N l T c i) = weighted n h N l T (f ξ) c j k a := by
  obtain ⟨u,e⟩ := a
  have z (i : Index n l) (w : ¬ Labels h N i u e) :
      f (term n h N l (freq N l i.1 i.2) i.1 j k L ξ (u,e)) * asColumn n h N l T c i = 0 := by
    rw [term,ite_eq_right (fun x => w x.1),map_zero,zero_mul]
  by_cases r : Even (u+N-e)
  · obtain ⟨i,o,d⟩ := unique_column b p m r
    rw [sum_eq_single i,scaled_term b p m t g ξ y o]
    · exact fun w _ s => z w (fun x => s (d w x))
    simp
  rw [sum_eq_zero,weighted]
  · simp [g.parity u e r]
  intro i _
  exact z i (fun x => r (Orbit.parity x p (label_props b N i.1 i.2).parity))

variable [TopologicalSpace K] [TopologicalSpace S] [IsTopologicalRing S]

theorem weighted_sum (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (hf : Continuous f) (t : f X = T.val) (g : Normalized n h N (unitMap f L) c)
    (ξ : PowerSeries K) (y : j ≤ n) (k : ℕ) :
    HasSum (weighted n h N l T (f ξ) c j k)
      (∑ i : Index n l, f (series n h N l (freq N l i.1 i.2) i.1 j k L ξ) *
        asColumn n h N l T c i) := by
  have s := hasSum_sum (s:=univ) (fun (i : Index n l) _ =>
    (series_mapped b m hf N (freq N l i.1 i.2) i.1.val j k L ξ).mul_right (asColumn n h N l T c i))
  exact s.congr_fun (fun a => (single_orbit b p m t g ξ y k a).symm)

end
end EPI.Elliptic
