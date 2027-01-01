import EPI.SmoothInputs

/-! Bounds required for encoding the center and for changing the coefficients of the auxiliary rows. -/
namespace EPI.Incidence.Coble.Smoothing
noncomputable section
set_option autoImplicit false
open Finset Matrix EPI.Incidence.Coble.Cusp
open Marked hiding X
open EPI.Incidence.Coble.Seam
open EPIOneMarkedRees EPI.PolynomialJet MvPolynomial Module
open Image Bridge EPIShared.ActualAtSitesMatrix
variable {K L : Type*} [Field K] [Field L] {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
variable {x : Point K} {e : FieldOfDefinition →+* K} {v : Ten → K × K}
variable {f p q j : R K} {m n d : ℕ} {u : Fin 2 → K} {F : H 3 K}
variable {P : Bin A} {h : A} {U : Fin 2 → A}

variable {w r g : Levels → R K} {ι : Type*} {l : ι → ℕ}


variable {b c : Data A} {s : Data K} {t : Data L}


open EPI.Incidence.Coble.Torsion EPI.Incidence.Coble.Normal
variable {π : Place T K L} {arc : Arc π} {σ : PowerSeries K →+* L} {φ : K →+* L}
variable {z : Input → K} {dx : Motion K}

theorem map_degree (ρ : A →+* B) (P : Bin A) :
    (MvPolynomial.map ρ P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro i l
  apply le_totalDegree
  by_contra t
  apply MvPolynomial.mem_support_iff.mp l
  rw [coeff_map,notMem_support_iff.mp t,map_zero]

theorem short_map (φ : K →+* L) (l : Short n j) : Short n (MvPolynomial.map φ j) := by
  rcases l with rfl|h
  · exact .inl (map_zero _)
  exact .inr (lt_of_le_of_lt (Nat.add_le_add_right (map_degree φ _) _) h)

theorem bound_member {a : Data K} (h : a.sites 0 = (0,0)) (l : a.sextic ∈ sections a.sites J)
    (p : a.layers 0 = X 0) (k : ∀ i, a.layers i ∈ sections a.sites (Seam.layer i.val 0))
    (b : ∀ i, Short (Seam.sizes i) (a.aux i)) : Bounded a := by
  refine ⟨h,(mem_sections.mp l).1,⟨0,by rw [p,map_zero,add_zero]⟩,fun i => ?_,b⟩
  simpa only [Seam.layer,systemClass,Int.toNat_natCast] using (mem_sections.mp (k i)).1

def base (x : Point K) (j : R K) (u : Fin 2 → K) (w g : Levels → R K) : Data K :=
  ⟨site x,j,u,w,g⟩

structure Center (x : Point K) (j : R K) (u : Fin 2 → K) (w g : Levels → R K) : Prop where
  equation : j ∈ sections (site x) J
  line : w 0 = X 0
  layers : ∀ i, w i ∈ sections (site x) (Seam.layer i.val 0)
  jets : Jets j (direction u j) w g

theorem Center.bound (h : Center x j u w g) : Bounded (base x j u w g) :=
  bound_member (first_site x) h.equation h.line h.layers (fun i => (h.jets i).short)

theorem Center.solved (h : Center x j u w g) : (base x j u w g).total 0 = 0 :=
  (center h.bound).mpr ⟨old_zero h.equation h.layers,h.jets⟩

theorem Center.initial (h : Center x j u w g) :
    Implicit.run equations 0 (encode (base x j u w g)) = 0 :=
  (h.bound.evaluate 0).trans h.solved

end
end EPI.Incidence.Coble.Smoothing
