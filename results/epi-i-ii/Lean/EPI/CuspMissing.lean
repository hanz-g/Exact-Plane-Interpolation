import EPI.CuspDifference
import EPI.TorsionCodimension

/-! The quartic with residual Y² detects the whole one-dimensional decic cokernel. Its normalized slow product also forces the generic decic dimension to be exactly two. -/
namespace EPI.Incidence.Coble.Cusp
noncomputable section
set_option autoImplicit false
open Finset Matrix Marked
open EPI.Incidence.Coble.Torsion
variable {K L S : Type*} [Field K] [Field L] [CommRing S]

open EPIOneMarkedRees MvPolynomial EPI.PolynomialJet
variable {p : Place S K L} {f r : R K} {g s : R L} {a : Div}
    {v : Ten → K × K} {w : Ten → L × L}

open Image EPI.Leading
variable {e : FieldOfDefinition →+* K}

open Module EPIShared.ActualAtSitesMatrix
variable {n k d : ℕ} {ι : Type} [Fintype ι]

variable {x : ι → R K} {y : ι → R L}

open EPI.Leading
variable {j ℓ : R K} {r' : R L}

variable {u : Point K} {t : MarkedPair p (site (point e)) w}

theorem decic_rows : Fintype.card (Row (ordersOf decic)) = 64 := by
  rw [card_row]
  simp [BiranII.jetLength,decic,systemClass,Fin.sum_univ_succ,ordersOf,BiranII.tri]

theorem difference_value {q : H 2 K} (b : f ∈ sections (site u) quartic)
    (h : residualRelation u 4 2 1 f q) :
    diff u f = pairs u * (eval ![0,1] q - 2 * eval ![1,0] q) := by
  obtain ⟨a,r⟩ := residual_ends b h
  change u 0 ^ 2 * atStart (top 2 f) = _ at a
  change u 0 ^ 2 * atStart (top 2 f) - 2 * pairs u * atEnd u (top 2 f) = _
  rw [a,r,pow_one]
  ring

variable [CharZero K]

theorem missing (e : FieldOfDefinition →+* K) :
    ∃ f ∈ sections (site (point e)) quartic, diff (point e) f ≠ 0 := by
  obtain ⟨B,h⟩ := quartic_equiv e
  obtain ⟨f,l⟩ := B.surjective ⟨MvPolynomial.X 1^2,isHomogeneous_X_pow _ _⟩
  refine ⟨f.val,f.property,?_⟩
  have j := h f
  rw [l] at j
  rw [difference_value f.property j]
  simp [pairs_ne e]

variable [IsAlgClosed K]

theorem frame_decic (e : FieldOfDefinition →+* K) :
    ∃ n, ∃ x : Fin n → R K, Detached (site (point e)) decic x ∧
      Fintype.card (Fin n)+1 = Fintype.card (Row (ordersOf decic)) := by
  obtain ⟨n,x,d,q⟩ := complement (site (point e)) decic
  have b := decic_three e
  rw [h0_eq (by decide)] at b
  rw [b,ambient_rank,show BiranII.tri (decic.1.toNat+1) = 66 by decide] at q
  exact ⟨n,x,d,by rw [Fintype.card_fin,decic_rows];omega⟩

theorem Coupled.decic_dimension (t : MarkedPair p (site (point e)) w)
    (z : Coupled p (point e) w s ℓ) : h0 w decic = 2 := by
  obtain ⟨f,h,b⟩ := missing e
  obtain ⟨g,m,r⟩ := t.sectionLift (quartic_full e) h
  have y := line_pair t r z.tangent
  have k := t.entries (ordersOf decic) (decic.1.toNat+1)
  have j := k.rank_jump y (by
    rw [in_image_iff]
    rintro ⟨u,a,w⟩
    exact b (difference_zero z.balance z.linear
      (by rw [mem_restrictTotalDegree];exact a) w)) (by
    rw [in_image_iff]
    exact ⟨s*g,by have l := decic_degree z.member m; rwa [mem_restrictTotalDegree] at l,
      slow_product z.member m⟩)
  have q := decic_three e
  have r := rank_add_planeDim (ordersOf decic) (site (point e)) (decic.1.toNat+1)
  have u := rank_add_planeDim (ordersOf decic) w (decic.1.toNat+1)
  have l := BiranII.space_lower (ordersOf decic) w (decic.1.toNat+1)
  rw [h0_eq (by decide),sections,system_dimension] at q ⊢
  rw [← card_row,decic_rows,show BiranII.tri (decic.1.toNat+1) = 66 by decide] at l
  unfold jetMatrix at j
  omega

end
end EPI.Incidence.Coble.Cusp
