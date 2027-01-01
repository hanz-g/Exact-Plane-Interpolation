import EPIPaperICommonMixedCenter
import EPIPaperICommonAbsoluteMark
import EPIPaperICommonAbsoluteResidual

/-! The fixed gap through the radial bound, linked maximum and original curved tests -/

namespace EPI.Incidence.Coble.TwoWeights.Applications
noncomputable section
set_option autoImplicit false
open EPI.Mixed EPI.Elliptic SmoothingWithArcs Cusp FastCurve
open EPI.Moment EPI.Moment.Rotation
open EPI.Tail (U root_bounds floorSum)
open EPI.Tail.Middle (admissible)
open Filter Topology Module Finset
universe u
variable {D : Div} {P : Powers} {z : ℚ} {K : Type u} [Field K]
variable {v : Ten → K × K} {m : ℝ}
open EPI.Moment.Rotation.Wide

open EPI.Mixed.Effective
open EPI.Incidence.Marked
variable {j : Row} {g : Strip} {i : ℤ}
open EPI.Directional BiranII EPIShared.ActualAtSitesMatrix
open EPI.Incidence.Coble.Normal EPI.Incidence.Coble.Smoothing EPI.Incidence.Coble.Bridge
open EPI.Incidence.Coble.LocalDisk EPI.Incidence.Coble.MarkedSlice
open EPI.Incidence.Image EPIOneMarkedRees
open EPI.Incidence.Coble.CurveField EPI.Incidence.Coble.IntegralSpecialization

open EPI.Quartet.Criteria
variable {q : TenOrders} {d l : ℕ}

section
/-! Testing the radial direction before positivity of any particular entry is known -/
theorem radial_mem (r : 0 < Effective.Ten.norm (signed q))
    (p : Effective.Ten.norm (signed q)*j.cosine ≤ Effective.Ten.projection (signed q)) :
    RealCap j (fun i => (signed q i:ℝ)/Effective.Ten.norm (signed q)) := by
  refine ⟨fun i => div_nonneg (by simp only [signed,Int.cast_natCast];positivity) r.le,?_,?_⟩
  · simp only [div_pow,← sum_div,← Effective.Ten.norm_sq]
    exact div_self (sq_pos_of_pos r).ne'
  have e := Effective.Ten.distance r
  rw [Effective.Ten.theta,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at e
  rw [Effective.Ten.projection,Row.cosine] at p
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos r)).mp
  linarith only [e,mul_le_mul_of_nonneg_left p r.le]

theorem MixedStrip.radial (s : MixedStrip j) (e : 0 < genericDim q (d+1))
    (p : Effective.Ten.norm (signed q)*j.cosine ≤ Effective.Ten.projection (signed q)) :
    Effective.Ten.norm (signed q) ≤ d := by
  by_cases r : 0 < Effective.Ten.norm (signed q)
  · obtain ⟨v,g⟩ := EPI.Ten.very_general ℝ
    have b := s.positive g (radial_mem r p) q d (by rwa [g.minimum])
    have y : ∑ i, (signed q i:ℝ)/Effective.Ten.norm (signed q)*(signed q i:ℝ) ≤ d := by
      simpa only [signed,Int.cast_natCast] using b
    simp only [div_mul_eq_mul_div,← sq,← sum_div,← Effective.Ten.norm_sq] at y
    rw [div_le_iff₀ r,sq] at y
    exact (mul_le_mul_iff_left₀ r).mp y
  exact le_trans (le_of_not_gt r) (Nat.cast_nonneg _)

theorem MixedStrip.fixed (s : MixedStrip .large) (e : 0 < genericDim q (d+1))
    (l : 500000 ≤ d) (b : gap q d ≤ 0.0816) : Effective.Ten.Fixed (signed q) d := by
  exact Effective.Ten.fixed_strip (by exact_mod_cast l)
    (by rw [signed_gap];exact s.gap_nonneg e) (by rwa [signed_gap]) (s.passes e) (s.radial e)
end

section
/-! On the same smoothing, both actual ranks suffice for sharpness and a prime minor -/
open EPI.Mixed.Effective.Absolute
variable {a : Absolute.Zone} {x : Site} {f : ℝ}

variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {w : Ten → Geometric K × Geometric K} {F B : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e w F}

theorem fixed_sharp (u : LocalModel e w F B b Zg)
    (t : FixedTrial a D P z x f) (g : Effective.Ten.Fixed D.2 D.1)
    {m : TenOrders} {d : ℕ} {σ : Equiv.Perm Ten} (r : planeData (m ∘ σ) d = D)
    (y : Ranks u.fast_smooth.actual u.smooth.actual D P z) :
    upperAt m d ∧ PrimeTest m (d+1) := by
  have h := t.direct g (on_surface u) (model_null_one u)
  obtain ⟨_,_,_,_,ad,_⟩ := (on_smoothing u).2.2.2.2.2 (Fin.castLEEmb (by decide : 4 ≤ 10))
  have l : 0 < P.a.toNat := by have := t.contact.left; omega
  have k : 0 < P.b.toNat := by have := t.contact.right; omega
  obtain ⟨q,s,o⟩ := CentralJets.slow_first u.fast_smooth.actual u.smooth.actual D
    ad u.fast_prime u.separate.1 z.den_pos t.contact.numerator.1 l k
    rfl t.degrees.1 t.degrees.2 y.elliptic y.genus_two
  exact central_sharp (central_on u)
    (plane_attains _ _ r z.den_pos t.contact.numerator.1 l k s q (o.trans h))

def FixedRanks (u : LocalModel e w F B b Zg) : Prop :=
  ∀ (D : Div), Effective.Ten.Fixed D.2 D.1 → Effective.Ten.Best D.2 0 → CapOrder D.2 →
    ∀ (a : Absolute.Zone) (P : Powers) (x : Site) (f : ℝ), ∃ N : ℕ, ∀ z : ℚ, N < z.den →
      FixedTrial a D P z x f → Joint.{u} D P z →
      Ranks u.fast_smooth.actual u.smooth.actual D P z

variable {u : LocalModel e w F B b Zg}

theorem FixedRanks.reduced (r : FixedRanks u)
    (h : Effective.Ten.Fixed (signed q) d) (n : Varied q) : Formula q d := by
  have y : ∃ i k, signed q i ≠ signed q k := by simpa [signed,Varied] using n
  obtain ⟨σ,c,b⟩ := fixed_order y
  let D := planeData (q ∘ σ) d
  have k : Effective.Ten.Fixed D.2 D.1 := by
    change Effective.Ten.Fixed (signed q ∘ σ) ((d:ℤ):ℝ)
    rw [Int.cast_natCast]
    exact fixed_perm h σ
  obtain ⟨a,P,x,f,t⟩ := fixed_choose.{u} k b c
  obtain ⟨N,y⟩ := r D k b c a P x f
  obtain ⟨z,l,g,j⟩ := t N
  have m := fixed_sharp u g k (m:=q) (d:=d) (σ:=σ) rfl (y z l g j)
  exact ⟨le_antisymm m.1 (expected_le _ _),m.2⟩
end

section
/-! The absolute bound including empty, homogeneous and zero-order cases -/
variable [CharZero K] [IsAlgClosed K] {e : FieldOfDefinition →+* K}
    {w : Ten → Geometric K × Geometric K} {F B : Bin (Geometric K)}
    {b : Fin 2 → Geometric K} {Zg : FastContacts.Family e w F}
variable {u : LocalModel e w F B b Zg}

theorem FixedRanks.mixed (r : FixedRanks u) (s : MixedStrip .large) (n : Varied q)
    (l : 500000 ≤ d) (b : gap q d ≤ 0.0816) : Formula q d := by
  rcases Nat.eq_zero_or_pos (genericDim q (d+1)) with y|y
  · exact formula_of_empty y
  exact r.reduced (s.fixed y l b) n

theorem homogeneous_formula (h : EPI.Ten.Nagata.StripUpper)
    (n : ¬Varied q) (d : ℕ) : Formula q d := by
  have c : q = EPI.TenSmall.orders (q 0) :=
    funext fun i => Classical.byContradiction fun k => n ⟨i,0,k⟩
  have r := EPI.Ten.Nagata.strip_iff_all.mp h d (q 0)
  rw [EPI.Sextic.χ_pospart,← EPI.TenSmall.length_eq] at r
  rw [c]
  exact ⟨r,(genericDim_eq_iff _ _).mp r⟩

theorem FixedRanks.absolute (r : FixedRanks u) (s : MixedStrip .large)
    (h : EPI.Ten.Nagata.StripUpper) (l : 500000 ≤ d) (b : gap q d ≤ 0.0816) :
    Formula q d := by
  by_cases n : Varied q
  · exact r.mixed s n l b
  exact homogeneous_formula h n d

theorem absolute_gap (r : FixedRanks u) (c : CapRanks u .large)
    (h : EPI.Ten.Nagata.StripUpper) (l : 500000 ≤ d) (b : gap q d ≤ 0.0816) :
    GapConclusion.{u} q d :=
  (r.absolute c.strip h l b).conclusion

theorem mixed_absolute_gap (r : FixedRanks u) (c : CapRanks u .large)
    (n : Varied q) (l : 500000 ≤ d) (b : gap q d ≤ 0.0816) :
    GapConclusion.{u} q d :=
  (r.mixed c.strip n l b).conclusion
end

end
end EPI.Incidence.Coble.TwoWeights.Applications
