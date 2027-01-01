import EPIPlaneExceptionalContraction
import EPICentralScalarConditions

/-! The local tests on both charts are exactly ordinary ideal powers
in the local plane curve coordinate ring, evaluated on translated coefficients. -/
namespace EPI.Incidence.Coble.TwoWeights
noncomputable section
set_option autoImplicit false
open MvPolynomial EPIOneMarkedRees EPI.PolynomialJet EPIShared.ActualAtSitesMatrix
open Image Bridge Smoothing Seam PlaneBlowup MarkedSlice
universe u
variable {K : Type u} [Field K] {m n : ℕ}
  {v : Ten → K × K} {A : Div} {f : Bin K}
attribute [local instance 2100] Field.toCommRing

theorem same_tests {S : Type*} [CommRing S] (a b c d : S) (w : Fin (m+1) → S) :
    (∀ j, d ∣ shift c (a-c*b) w j) ↔ ∀ j, d ∣ shift c a w j := by
  let I : ℕ → Ideal S := fun _ => Ideal.span ({d} : Set S)
  have r := shift_iff (I := I) (m := m) (fun _ _ _ => le_rfl) 1 (-b) (shift c a w)
  rw [Units.val_one,shift_comp,mul_one,mul_neg,add_comm (-(c*b)),← sub_eq_add_neg] at r
  simp only [← Ideal.mem_span_singleton]
  exact r

namespace CentralJets
variable (U : Actual v A f) (D : Div) (l : Ten) (z : TestRow A → K)

def jetIdeal (f : Bin K) (p : K × K) (n : ℕ) : Ideal (Coord f) :=
  (markedIdeal p ^ n).map (res f).toRingHom

theorem jetIdeal_iff (p : K × K) (n : ℕ) (g : Bin K) :
    res f g ∈ jetIdeal f p n ↔ ∃ q, g - f*q ∈ markedIdeal p ^ n := by
  have s : Function.Surjective (res f).toRingHom := Ideal.Quotient.mk_surjective
  rw [jetIdeal,Ideal.mem_map_iff_of_surjective _ s]
  constructor
  · rintro ⟨w,r,e⟩
    change res f w = res f g at e
    have h : f ∣ g - w := res_zero.mp (by rw [map_sub,e,sub_self])
    obtain ⟨q,u⟩ := h
    exact ⟨q,by rwa [← u,sub_sub_cancel]⟩
  · rintro ⟨q,r⟩
    refine ⟨_,r,?_⟩
    change res f (g - f*q) = _
    rw [map_sub,map_mul,show res f f = 0 from res_zero.mpr dvd_rfl,zero_mul,sub_zero]

def representative (v : Ten → K × K) (z : TestRow A → K) (l : Ten) : Bin K :=
  (EPI.PolynomialJet.shift (v l)).symm
    (Seam.unpack (n := ordersOf A l) (fun j => z ⟨l,j⟩))

theorem representative_chart (i : Fin 2) :
    ∃ w, correction z l i = blow (v l) i (representative v z l) - X 0 ^ ordersOf A l * w := by
  let r : Column (ordersOf A l) → K := fun j => z ⟨l,j⟩
  let g := Seam.unpack r
  have a : blow (v l) i (representative v z l) = polarMap i g := by
    change polarMap i (EPI.PolynomialJet.shift (v l) ((EPI.PolynomialJet.shift (v l)).symm g)) = _
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨PlaneBlowup.cut i (ordersOf A l) g,?_⟩
  rw [a,correction_calc,show Seam.pack (ordersOf A l) g = r from Seam.pack_unpack _]
  rfl

variable [Infinite K]

theorem jet_on_charts (n : ℕ) (g : Coord f) :
    g ∈ jetIdeal f (v l) n ↔
      ∀ i, res _ (X 0)^n ∣ trace U l i _ rfl g := by
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective g
  exact (jetIdeal_iff _ _ w).trans (Radial.contract (U.order l)).symm

end CentralJets
end
end EPI.Incidence.Coble.TwoWeights
