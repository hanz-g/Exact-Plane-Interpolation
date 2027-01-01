import EPIPaperISexticOriginalCobleDVRSecondAmbientCoverByCentralPairs
import Mathlib.RingTheory.Ideal.Cotangent

/-! On each actual Γ centre neighbourhood the two genuine radial
equations give independent coordinates modulo the ideal square. This
is the literal I/I², not the image ideal upon restricting to Γ. -/
noncomputable section
namespace EPIPaperISexticProj.E0AlgebraicSpecialization
open EPIPaperISexticProj AlgebraicGeometry BiranII
open scoped AlgebraicGeometry
universe u

private def pairCoeffIdeal {A : Type u} [CommRing A] (I : Ideal A) (t g : A) : Ideal A :=
  { carrier := {x | ∃ a ∈ I, ∃ b ∈ I, a*t + b*g = x}
    zero_mem' := ⟨0,I.zero_mem,0,I.zero_mem,by simp⟩
    add_mem' := by
      rintro x y ⟨a,ha,b,hb,ex⟩ ⟨c,hc,d,hd,ey⟩
      exact ⟨a+c,I.add_mem ha hc,b+d,I.add_mem hb hd,by rw [← ex,← ey]; ring⟩
    smul_mem' := by
      rintro r x ⟨a,ha,b,hb,e⟩
      exact ⟨r*a,I.mul_mem_left r ha,r*b,I.mul_mem_left r hb,by
        change (r*a)*t+(r*b)*g = r*x
        rw [← e]
        ring⟩ }

private theorem pairCoeffIdeal_contains_square {A : Type u} [CommRing A] (I : Ideal A) (t g : A)
    (hI : I = Ideal.span (insert t (Set.singleton g))) : I^2 ≤ pairCoeffIdeal I t g := by
  rw [pow_two]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  have hb' : b ∈ Ideal.span ({t,g} : Set A) := hI ▸ hb
  obtain ⟨x,y,e⟩ := Ideal.mem_span_pair.mp hb'
  change ∃ z ∈ I, ∃ w ∈ I, z*t+w*g=a*b
  exact ⟨x*a,I.mul_mem_left x ha,y*a,I.mul_mem_left y ha,by rw [← e]; ring⟩

private theorem regularPair_coefficients_mem_square_iff {A : Type u} [CommRing A] [IsDomain A]
    (I : Ideal A) (t g a b : A)
    (hI : I = Ideal.span (insert t (Set.singleton g))) (ht : t ∈ I) (hg : g ∈ I)
    (ht₀ : t ≠ 0)
    (hgt : ∀ z : A, g*z ∈ Ideal.span (Set.singleton t) → z ∈ Ideal.span (Set.singleton t)) :
    a*t + b*g ∈ I^2 ↔ a ∈ I ∧ b ∈ I := by
  constructor
  · intro h
    have h' : a*t+b*g ∈ pairCoeffIdeal I t g := pairCoeffIdeal_contains_square I t g hI h
    change ∃ a' ∈ I, ∃ b' ∈ I, a'*t+b'*g=a*t+b*g at h'
    obtain ⟨a',ha',b',hb',he⟩ := h'
    have hz : (a-a')*t+(b-b')*g=0 := by
      calc
        _ = (a*t+b*g)-(a'*t+b'*g) := by ring
        _ = 0 := sub_eq_zero.mpr he.symm
    have hBg : g*(b-b') = (a'-a)*t := by
      calc
        _ = -((a-a')*t) := (mul_comm _ _).trans (eq_neg_of_add_eq_zero_right hz)
        _ = _ := by ring
    have hB : b-b' ∈ Ideal.span (Set.singleton t) :=
      hgt _ ((congrArg (fun z => z ∈ Ideal.span (Set.singleton t)) hBg).mpr
        ((Ideal.span (Set.singleton t)).mul_mem_left _ (Ideal.mem_span_singleton_self t)))
    obtain ⟨z,hzB⟩ := Ideal.mem_span_singleton.mp hB
    have hA0 : ((a-a')+z*g)*t=0 := by
      calc
        _ = (a-a')*t+(t*z)*g := by ring
        _ = 0 := (congrArg (fun r => (a-a')*t+r*g) hzB.symm).trans hz
    have hA : a-a' = -(z*g) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hA0).resolve_right ht₀)
    have haDiff : a-a' ∈ I := (congrArg (fun x => x ∈ I) hA).mpr (I.neg_mem (I.mul_mem_left z hg))
    have hbDiff : b-b' ∈ I := (congrArg (fun x => x ∈ I) hzB).mpr (I.mul_mem_right z ht)
    exact ⟨(sub_add_cancel a a') ▸ I.add_mem haDiff ha',
      (sub_add_cancel b b') ▸ I.add_mem hbDiff hb'⟩
  · rintro ⟨ha,hb⟩
    rw [pow_two]
    exact (I*I).add_mem (Ideal.mul_mem_mul ha ht) (Ideal.mul_mem_mul hb hg)

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (v : Fin 10 → K × K)

theorem originalCobleDVRSecond_actual_pair_conormal_coefficients
    (r : OriginalCobleDVRSecondCentralPairIndex K v)
    (a b : Γ(originalCobleDVRFirstGlued K v,r.U.val)) :
    let I := (originalCobleDVRSecondCenter K v).ideal r.U
    a*r.tτ.val+b*r.tg.val ∈ I^2 ↔ a∈I ∧ b∈I := by
  let _ : IsDomain Γ(originalCobleDVRFirstGlued K v,r.U.val) := r.domain
  exact regularPair_coefficients_mem_square_iff _ r.tτ.val r.tg.val a b
    r.pair r.tτ.property.1 r.tg.property.1 r.tτ.property.2 r.g_regular

/-- The exact two coordinates of I/I² on a real original pair neighbourhood. -/
theorem originalCobleDVRSecond_actual_pair_cotangent_vanish_iff
    (r : OriginalCobleDVRSecondCentralPairIndex K v)
    (a b : Γ(originalCobleDVRFirstGlued K v,r.U.val)) :
    let I := (originalCobleDVRSecondCenter K v).ideal r.U
    ∀ h : a*r.tτ.val+b*r.tg.val ∈ I,
      I.toCotangent ⟨a*r.tτ.val+b*r.tg.val,h⟩=0 ↔
        Ideal.Quotient.mk I a=0 ∧ Ideal.Quotient.mk I b=0 := by
  dsimp only
  intro h
  exact (Ideal.toCotangent_eq_zero _ _).trans
    ((originalCobleDVRSecond_actual_pair_conormal_coefficients K v r a b).trans
      (and_congr Ideal.Quotient.eq_zero_iff_mem.symm Ideal.Quotient.eq_zero_iff_mem.symm))

end EPIPaperISexticProj.E0AlgebraicSpecialization
