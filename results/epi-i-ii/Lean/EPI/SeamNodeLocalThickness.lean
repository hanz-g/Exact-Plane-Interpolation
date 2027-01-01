import EPI.SeamNodeLocalDisk

/-! Thickness test over the dual numbers. Through the crossing there is no section over a nonzero first-order base direction. Every higher power would admit one. -/
namespace EPI.Incidence.Coble.NodeLocal
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPI.Incidence.Coble.Smoothing
open EPI.Incidence.Coble.Transverse
open EPI.Incidence.Coble.ValuedArc EPI.Incidence.Coble.PlaneBlowup EPI.Incidence.Coble.FastSmooth
open EPI.Incidence.Coble.MarkedSlice EPI.Incidence.Coble.MarkedMeet
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module Image Bridge
open EPI.Incidence.Implicit
variable {K L : Type*} [Field K] [Field L] {A B : Type*} [CommRing A] [CommRing B]
variable {ρ : A →+* K} {al : K →+* A}
variable {x y : Fin 2 → A} {z w : Fin 2 → K}
variable {F G : Bin A} {f g : Bin K} {a b c d : A} {I : Ideal A}

variable {n : ℕ} {σ ψ : PowerSeries K →+* A} {h : A}

variable {m : ℕ} {J : Bin (PowerSeries K)} {D : Fin (m+1) → Bin (PowerSeries K)}

theorem infinitesimal_product {u v : Incidence.D K}
    (a : MarkedSlice.red K u = 0) (b : MarkedSlice.red K v = 0) : u*v = 0 := by
  change u.fst = 0 at a
  change v.fst = 0 at b
  apply TrivSqZeroExt.ext
  · change u.fst*v.fst = 0
    rw [a,zero_mul]
  change u.fst*v.snd + u.snd*v.fst = 0
  rw [a,b,zero_mul,mul_zero,zero_add]

theorem dual_node (e : Incidence.D K) :
    Nonempty (Node (MarkedSlice.red K) e) ↔ e = 0 := by
  constructor
  · rintro ⟨⟨⟨u,v⟩,a,b,r⟩⟩
    exact r.symm.trans (infinitesimal_product a b)
  · rintro rfl
    exact ⟨⟨(0,0),map_zero _,map_zero _,zero_mul _⟩⟩

theorem higher_power (K : Type*) [Field K] (n : ℕ) :
    Nonempty (Node (MarkedSlice.red K) ((eps (1:K))^(n+2))) := by
  apply (dual_node _).mpr
  rw [pow_add,pow_two,infinitesimal_product (u:=eps (1:K)) (v:=eps (1:K)) rfl rfl,mul_zero]

theorem thickness_one (t : AtContact PowerSeries.constantCoeff z J D)
    (σ : PowerSeries K →+* Incidence.D K)
    (k : (MarkedSlice.red K).comp σ = PowerSeries.constantCoeff) :
    Nonempty (Points (MarkedSlice.red K) z (MvPolynomial.map σ J)
      (MvPolynomial.map σ ∘ D) (σ PowerSeries.X)) ↔ σ PowerSeries.X = 0 := by
  have c := contact_map (σ:=σ) (τ:=MarkedSlice.red K) k t
  exact (equivalence (dual_thick K) c _).nonempty_congr.trans (dual_node _)

end
end EPI.Incidence.Coble.NodeLocal
