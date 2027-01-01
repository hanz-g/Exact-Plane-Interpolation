import EPI.CuspNecessity

/-! A single normal column completes the jet image. For an old quartic in the kernel of the endpoint functional, the coefficient of the extra column specializes to zero. -/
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

theorem zero_coordinate (z : Balanced (point e) ℓ) (l : ℓ.IsHomogeneous 1)
    (d : Detached (site (point e)) decic x)
    (b : diff (point e) f = 0) (q : diff (point e) r ≠ 0)
    {a : K} {c : ι → K} (t : a • lineColumn (site (point e)) r ℓ +
      (jets (site (point e)) decic x).mulVec c = lineColumn (site (point e)) f ℓ) :
    a = 0 := by
  have v : lineColumn (site (point e)) (f - a • r) ℓ ∈
      LinearMap.range (jets (site (point e)) decic x).mulVecLin := by
    refine ⟨c,?_⟩
    rw [mulVecLin_apply,eq_sub_of_add_eq' t,column_relation,column_relation,column_relation,
      map_sub,map_smul,mul_sub,mul_smul_comm,map_sub,map_smul]
  have m := d.annihilate z l v
  rw [map_sub,map_smul,b,zero_sub,neg_eq_zero,smul_eq_mul] at m
  exact (mul_eq_zero.mp m).resolve_right q

theorem slow_compatible (t : MarkedPair p (site (point e)) w)
    (z : Coupled p (point e) w s ℓ) (h : Coeff p f g) (b : g ∈ sections w quartic)
    (i : Row (ordersOf decic)) :
    Related p (lineColumn (site (point e)) f ℓ i) (jetMap w decic (s*g) i) := by
  rw [slow_product z.member b]
  exact line_pair t h z.tangent i

theorem correction (t : MarkedPair p (site (point e)) w)
    (z : Coupled p (point e) w s ℓ)
    (d : Detached (site (point e)) decic x)
    (size : Fintype.card ι + 1 = Fintype.card (Row (ordersOf decic)))
    (l : ∀ i, Coeff p (x i) (y i)) (m : ∀ i, y i ∈ ambient L decic.1.toNat)
    (b : diff (point e) f = 0) (q : diff (point e) r ≠ 0)
    (h : Coeff p f g) (u : g ∈ sections w quartic)
    (a : Coeff p r r') (v : r' ∈ sections w quartic) :
    ∃ (b : L) (P : R K) (Q : R L), Related p 0 b ∧ Coeff p P Q ∧
      Q ∈ ambient L decic.1.toNat ∧
      b • jetMap w decic (s*r') + jetMap w decic Q = jetMap w decic (s*g) := by
  have l' := mt (d.annihilate (f:=r) z.balance z.linear) q
  obtain ⟨α,β,c,k,j,b',o,w'⟩ := (jets_entries t l decic).complete d.injective size l'
    (slow_compatible t z a v) (slow_compatible t z h u)
  have α0 := zero_coordinate z.balance z.linear d b q o
  subst α
  rw [jets_apply] at w'
  exact ⟨β,_,_,j,coeff_sum_pair l b',(ambient L decic.1.toNat).sum_mem
    (fun i _ => (ambient L decic.1.toNat).smul_mem _ (m i)),w'⟩

end
end EPI.Incidence.Coble.Cusp
