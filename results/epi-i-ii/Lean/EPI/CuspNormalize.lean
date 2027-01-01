import EPI.CuspJetColumns

/-! If the old kernel has dimension one and a generic section exists, a nonzero scalar multiple specializes to any prescribed generator. This needs no choice of a uniformizer. -/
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

theorem spans_ambient (h : ∀ i, Coeff p (x i) (y i)) (t : LinearIndependent K x)
    (b : ∀ i, y i ∈ ambient L d) (c : Fintype.card ι = BiranII.tri (d+1))
    (r : g ∈ ambient L d) : ∃ z : ι → L, ∑ i, z i • y i = g := by
  let _ : Module.Finite L (ambient L d) := Module.Finite.equiv (bounded L d)
  have j : Submodule.span L (Set.range y) ≤ ambient L d := Submodule.span_le.mpr
    (by rintro _ ⟨i,rfl⟩;exact b i)
  have u := Submodule.eq_of_le_of_finrank_le j (by
    rw [finrank_span_eq_card (poly_independent h t),ambient_rank,c])
  exact (Submodule.mem_span_range_iff_exists_fun L).mp (by rwa [u])

theorem Detached.normalize (t : MarkedPair p v w) (u : Detached v a x)
    (z : ∀ i, Coeff p (x i) (y i)) (h : f ∈ sections v a) (r : Coeff p f g)
    (l : s ∈ sections w a) (c : ι → L) (d : s = g + ∑ i, c i • y i) :
    Coeff p f s := by
  have e := (jet_zero (mem_ambient l)).mpr l
  rw [d,map_add,← jets_apply] at e
  have m (i) : Related p ((0 : Row (ordersOf a) → K) i) ((jets w a y).mulVec c i) := by
    rw [eq_neg_of_add_eq_zero_right e]
    have b := jet_compatible t r a i
    rw [(jet_zero (mem_ambient h)).mpr h,Pi.zero_apply] at b
    simpa only [zero_sub,neg_zero,Pi.neg_apply,Pi.zero_apply] using (Related.zero p).sub b
  obtain ⟨b,w',q⟩ := (jets_entries t z a).coordinates u.injective m c rfl
  have j := u.injective (w'.trans (mulVec_zero _).symm)
  subst b
  have a' := coeff_sum_pair z q
  simp only [Pi.zero_apply,zero_smul,sum_const_zero] at a'
  rw [d]
  simpa only [add_zero] using (show Coeff p (f+0) (g+∑ i, c i • y i)
    from (polynomialLink p).add r a')

theorem lift_one (t : MarkedPair p v w) (u : finrank K (sections v a) = 1)
    (h : f ∈ sections v a) (r : f ≠ 0) (l : s ∈ sections w a) (b : s ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ Coeff p f (c • s) := by
  obtain ⟨m,X,z,d⟩ := complement v a
  choose Y j e using fun i => lift_ambient p (z.bound i)
  obtain ⟨g,i,q⟩ := lift_ambient p (mem_ambient h)
  let U := Sum.elim (fun _ : Fin 1 => f) X
  let V := Sum.elim (fun _ : Fin 1 => g) Y
  have independent : LinearIndependent K U := z.independent (fun _ => h)
    (Fintype.linearIndependent_iff.mpr (by
      intro c w' i
      rw [Fin.sum_univ_one] at w'
      rw [Subsingleton.elim i 0]
      exact (smul_eq_zero.mp w').resolve_right r))
  have pair (i) : Coeff p (U i) (V i) := by cases i; exact q; exact e _
  have bound (k) : V k ∈ ambient L a.1.toNat := by cases k;exact i;exact j _
  rw [u,ambient_rank] at d
  obtain ⟨c,w'⟩ := spans_ambient pair independent bound (by simpa using d) (mem_ambient l)
  rw [Fintype.sum_sum_type,Fin.sum_univ_one] at w'
  simp only [V,Sum.elim_inl,Sum.elim_inr] at w'
  have nz : c (Sum.inl 0) ≠ 0 := by
    intro y
    rw [y,zero_smul,zero_add] at w'
    have m := (jet_zero (mem_ambient l)).mpr l
    have a' : (jets w a Y).mulVec (fun i => c (Sum.inr i)) = 0 := by
      rw [jets_apply,w',m]
    have x' := (jets_entries t e a).injective z.injective (a'.trans (mulVec_zero _).symm)
    apply b
    rw [← w']
    simp [show ∀ i, c (Sum.inr i) = 0 from congrFun x']
  refine ⟨_,inv_ne_zero nz,z.normalize t e h q ((sections w a).smul_mem _ l)
    (fun i => (c (Sum.inl 0))⁻¹ * c (Sum.inr i)) ?_⟩
  rw [← w',smul_add,inv_smul_smul₀ nz,smul_sum]
  simp only [mul_smul]

end
end EPI.Incidence.Coble.Cusp
