import EPI.CuspAdapted

/-! Given a lift of a decic specializing to j times a quartic, adjust the quartic upstairs so that the difference belongs to a complement with independent special jet columns. -/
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

variable {j : R K} {y : R L}

theorem decic_degree (b : s ∈ sections w slow) (q : g ∈ sections w quartic) :
    s*g ∈ ambient L decic.1.toNat := by
  rw [mem_restrictTotalDegree]
  have h : s.totalDegree ≤ 6 := (mem_sections.mp b).1
  have l : g.totalDegree ≤ 4 := (mem_sections.mp q).1
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h l)

theorem multiply_list {ι : Type} [Fintype ι] (b : R K) (x : ι → R K) (k : ι → K) :
    (∑ i, k i • (b * x i)) = b * ∑ i, k i • x i := by
  simp only [mul_sum,mul_smul_comm]

theorem detach_split {ι : Type} [Fintype ι] {x : ι → R K} {z : ι → R L}
    (d : Detached (site (point e)) decic x)
    (u : ∀ i, Coeff p (x i) (z i)) (k : ∀ i, z i ∈ ambient L decic.1.toNat)
    (n : finrank K (sections (site (point e)) quartic) + Fintype.card ι = BiranII.tri 11)
    (t : MarkedPair p (site (point e)) w) (h : Actual (site (point e)) J j)
    (a : Coeff p j s) (b : s ∈ sections w slow)
    (f' : f ∈ sections (site (point e)) quartic) (l : Coeff p (j*f) y) (q : y ∈ sections w decic) [CharZero K] :
    ∃ g ∈ sections w quartic, Coeff p f g ∧ ∃ c : ι → L,
      s*g - y = ∑ i, c i • z i := by
  obtain ⟨X,r,o⟩ := list_basis (sections (site (point e)) quartic)
  choose Y m v using fun i => t.sectionLift (quartic_full e) (r i)
  let U := Sum.elim (fun i => j*X i) x
  let V := Sum.elim (fun i => s*Y i) z
  have p' (i) : j * X i ∈ sections (site (point e)) decic := by
    rw [← decic_split]
    exact sections_mul (by decide) (by decide) h.mem (r i)
  have o' : LinearIndependent K (fun i => j * X i) :=
    o.map' (LinearMap.mulLeft K j) (LinearMap.ker_eq_bot.mpr fun _ _ w' => mul_left_cancel₀ h.nz w')
  have i : LinearIndependent K U := d.independent p' o'
  have r' (i) : Coeff p (U i) (V i) := by
    cases i with
    | inl i => exact (polynomialLink p).mul a (v i)
    | inr i => exact u i
  have y' (i) : V i ∈ ambient L decic.1.toNat := by
    cases i with
    | inl i => exact decic_degree b (m i)
    | inr i => exact k i
  obtain ⟨α,β,A,B,D⟩ := coordinates_ambient r' i y'
    (by rw [Fintype.card_sum,Fintype.card_fin];exact n) l (mem_ambient q)
  rw [Fintype.sum_sum_type] at A B
  simp only [U,V,Sum.elim_inl,Sum.elim_inr,multiply_list] at A B
  have e' : ∀ i, α (Sum.inr i) = 0 := by
    apply d.free (fun i => α (Sum.inr i))
    rw [eq_sub_of_add_eq' A]
    apply (sections _ _).sub_mem
    · have q' : j*f ∈ sections (site (point e)) decic := by
        rw [← decic_split]
        exact sections_mul (by decide) (by decide) h.mem f'
      exact q'
    rw [← multiply_list]
    exact (sections _ _).sum_mem fun i _ => (sections _ _).smul_mem _ (p' i)
  simp only [e',zero_smul,sum_const_zero,add_zero] at A
  have e'' := mul_left_cancel₀ h.nz A
  refine ⟨∑ i, β (Sum.inl i) • Y i,(sections w quartic).sum_mem fun i _ =>
      (sections w quartic).smul_mem (β (Sum.inl i)) (m i),?_,fun i => -β (Sum.inr i),?_⟩
  · rw [← e'']
    exact coeff_sum_pair v fun i => D (Sum.inl i)
  rw [← B,sub_add_eq_sub_sub,sub_self,zero_sub]
  simp only [neg_smul,sum_neg_distrib]

end
end EPI.Incidence.Coble.Cusp
