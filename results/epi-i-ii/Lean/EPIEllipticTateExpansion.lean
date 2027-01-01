import EPIEllipticTaylorSum

/-! The recurrence alone implies convergence of every required Taylor series over the Laurent field. -/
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

open scoped LaurentSeries
open WithZero Filter Topology

theorem Automorphic.summable [TopologicalSpace K] [TopologicalSpace S] [IsTopologicalRing S]
    (g : Automorphic n h N T R c) (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (hf : Continuous f) (t : f X = T.val) (w : unitMap f L = R*P^h)
    (ξ : PowerSeries K) (j : ℕ) (y : j ≤ n) (k : ℕ) :
    Summable (rawRow N P (f ξ) c j k) := by
  let r : ℕ → ℤ := fun _ => (k:ℤ)+1
  let i : Index n r := ⟨⟨j,by omega⟩,⟨k,Int.lt_toNat.mpr (by simp [r])⟩⟩
  exact (raw_sum b p m hf t w g ξ i).summable

scoped instance charLaurent [CharZero K] : CharZero (LaurentSeries K) where
  cast_injective := by
    intro a b e
    let f := (includePS K).comp (PowerSeries.C (R:=K))
    have i : Function.Injective f := f.injective
    apply Nat.cast_injective (R:=K)
    apply i
    rw [map_natCast,map_natCast,e]

variable [CharZero K] {ρ δ : (LaurentSeries K)ˣ} {x : ℤ → ℤ → LaurentSeries K}

theorem Automorphic.formal (g : Automorphic n h N (parameter K) ρ x)
    (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (w : unitMap (includePS K) L = ρ*δ^h) (ξ : PowerSeries K) :
    Represents n N δ (includePS K ξ) x (localSum N δ (includePS K ξ) x) := by
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  apply local_represents
  exact g.summable b p m laurent_continuous (show includePS K X = (parameter K).val from rfl) w ξ

theorem Automorphic.germ (g : Automorphic n h N (parameter K) ρ x)
    (b : Balanced n h l) (p : 2*N = n+h) (m : 0 < n)
    (w : unitMap (includePS K) L = ρ*δ^h) (ξ : PowerSeries K) (r : ℕ → ℤ) :
    Vanish n N r δ (includePS K ξ) x ↔
      FlatJet n r (fun j => coeff j (localSum N δ (includePS K ξ) x)) :=
  (g.formal b p m w ξ).vanish _

end
end EPI.Elliptic
