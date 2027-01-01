import EPIPaperICommonChainRamifiedOrders
import EPIPaperICommonNodeCharacterEquivalence

/-! I, §7.1. A regular element on the nodal quotient with the given signed pole data exists precisely at the two rounded orders. Its vanishing, uniqueness and action are forced. -/

namespace EPI.FastChain
noncomputable section
set_option autoImplicit false
open EPI.Incidence.Coble.TwistedNode
variable {n : ℕ} {a b : ℤ} {d : ℕ → ℤ} {K : Type*} [Field K]

section
/-! Measure pole orders against the signed moments of a chain on the two genuine branches of the quotient chart. -/
open PowerSeries
variable {H J : ℤ} {f g : PowerSeries K} {ξ : K}

def ReadsNode (n : ℕ) (d : ℕ → ℤ) (H J : ℤ) (f g : PowerSeries K)
    (v : SpecialChart K) : Prop :=
  Shift (((n:ℤ)+1)*H-left n d) (expand (n+1) (Nat.succ_ne_zero n) f) (nodeBranch K 0 v) ∧
  Shift (((n:ℤ)+1)*J-right n d) (expand (n+1) (Nat.succ_ne_zero n) g) (nodeBranch K 1 v)

theorem ReadsNode.unique {u v : SpecialChart K} (p : ReadsNode n d H J f g u)
    (q : ReadsNode n d H J f g v) : u = v :=
  nodeBranch_ext (p.1.unique q.1) (p.2.unique q.2)

theorem UnitTwist.remainders (w : UnitTwist n d a b) :
    left n d - ((n:ℤ)+1)*a = (leftResidue n d a:ℤ) ∧
    right n d - ((n:ℤ)+1)*b = (rightResidue n d b:ℤ) := by
  obtain ⟨p,hp,t,u⟩ := w.position
  rw [leftResidue,rightResidue,t,u]
  omega

theorem ReadsNode.divides {v : SpecialChart K} (p : ReadsNode n d H J f g v)
    (w : UnitTwist n d a b) : X^(H-a).toNat ∣ f ∧ X^(J-b).toNat ∣ g := by
  obtain ⟨l,r,e⟩ := w.opposite
  obtain ⟨u,v⟩ := w.remainders
  have h := Nat.succ_ne_zero n
  have y := (regularAt_iff (H:=H) h (show leftResidue n d a < n+1 by omega)
    (q:=left n d) (z:=a) (by simpa using u) f)
  have z := (regularAt_iff (H:=J) h (show rightResidue n d b < n+1 by omega)
    (q:=right n d) (z:=b) (by simpa using v) g)
  rw [← y,← z,RegularAt,RegularAt,Nat.cast_succ,← shift_exists,← shift_exists]
  exact ⟨⟨_,p.1,fun _ q => q.unique p.1⟩,⟨_,p.2,fun _ q => q.unique p.2⟩⟩
end

section
/-! Compare both signed reads with the normalized coarse germs. This step is independent of roots of unity. -/
open PowerSeries
variable {H J : ℤ} {f g : PowerSeries K} {ξ : K}

theorem Shift.scaled {m r : ℕ} {a q : ℤ} (hm : m ≠ 0)
    (e : q - (m:ℤ)*a = r) (p : Shift (H-a) f g) :
    Shift ((m:ℤ)*H - q) (expand m hm f) (EPI.Incidence.Coble.TwistedNode.regular hm r g) := by
  have z := p.regular hm r
  rwa [mul_sub,← e,sub_sub_sub_cancel_right] at z

theorem UnitTwist.normalized {F G : PowerSeries K}
    (w : UnitTwist n d a b) (p : Shift (H-a) f F) (q : Shift (J-b) g G)
    (v : SpecialChart K) :
    ReadsNode n d H J f g v ↔
      nodeBranch K 0 v = regular (Nat.succ_ne_zero n) (leftResidue n d a) F ∧
      nodeBranch K 1 v = regular (Nat.succ_ne_zero n) (rightResidue n d b) G := by
  obtain ⟨u,t⟩ := w.remainders
  have x := p.scaled (Nat.succ_ne_zero n) (r:=leftResidue n d a) (q:=left n d)
    (by simpa using u)
  have y := q.scaled (Nat.succ_ne_zero n) (r:=rightResidue n d b) (q:=right n d)
    (by simpa using t)
  rw [Nat.cast_succ] at x y
  refine ⟨fun e => ⟨e.1.unique x,e.2.unique y⟩,?_⟩
  rintro ⟨l,r⟩
  rw [ReadsNode,l,r]
  exact ⟨x,y⟩
end

section
/-! Over an arbitrary field the signed ramified sections glue if and only if both rounded divisibilities hold. The common closed value is necessarily zero. -/
open PowerSeries
variable {H J : ℤ} {f g : PowerSeries K} {ξ : K}

theorem node_pair_image (F G : PowerSeries K) :
    (∃ v : SpecialChart K, nodeBranch K 0 v = F ∧ nodeBranch K 1 v = G) ↔
      F.constantCoeff = G.constantCoeff := by
  constructor
  · rintro ⟨v,rfl,rfl⟩
    exact same_constant v
  · intro h
    have t : (F,G) ∈ Set.range (specialBranches K) := by
      rw [specialBranches_range]
      exact h
    obtain ⟨v,a⟩ := t
    obtain ⟨l,rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨specialize K l,congrArg Prod.fst a,congrArg Prod.snd a⟩

theorem UnitTwist.paired_iff (w : UnitTwist n d a b) :
    (∃ v : SpecialChart K, ReadsNode n d H J f g v) ↔
      X^(H-a).toNat ∣ f ∧ X^(J-b).toNat ∣ g := by
  refine ⟨fun ⟨_,p⟩ => p.divides w,?_⟩
  rintro ⟨l,r⟩
  obtain ⟨F,p,_⟩ := shift_exists.mpr l
  obtain ⟨G,q,_⟩ := shift_exists.mpr r
  obtain ⟨α,β,e⟩ := w.opposite
  have hl : leftResidue n d a < n+1 := by omega
  have hr : rightResidue n d b < n+1 := by omega
  simp only [w.normalized p q,node_pair_image,regular_value _ hl,regular_value _ hr,
    ite_eq_right α.ne',ite_eq_right β.ne']

theorem ReadsNode.vanishing {v : SpecialChart K} (p : ReadsNode n d H J f g v)
    (w : UnitTwist n d a b) : value K v = 0 := by
  obtain ⟨F,l,_⟩ := shift_exists.mpr (p.divides w).1
  obtain ⟨G,r,_⟩ := shift_exists.mpr (p.divides w).2
  obtain ⟨α,β,e⟩ := w.opposite
  have hl : leftResidue n d a < n+1 := by omega
  have h : value K v = (nodeBranch K 0 v).constantCoeff := by
    obtain ⟨_,rfl⟩ := Ideal.Quotient.mk_surjective v
    rfl
  rw [h,((w.normalized l r v).mp p).1,regular_value _ hl,ite_eq_right α.ne']
end

section
/-! Equivariance follows at every available primitive root. No choice of a lift or tangent identification enters the proof. -/
open PowerSeries
variable {H J : ℤ} {f g : PowerSeries K} {ξ : K}

theorem ReadsNode.forced {v : SpecialChart K} (p : ReadsNode n d H J f g v)
    (w : UnitTwist n d a b) (root : IsPrimitiveRoot ξ (n+1)) :
    v ∈ weightSpace root (Nat.succ_ne_zero n) (leftResidue n d a) := by
  obtain ⟨F,l,_⟩ := shift_exists.mpr (p.divides w).1
  obtain ⟨G,r,_⟩ := shift_exists.mpr (p.divides w).2
  obtain ⟨α,β,e⟩ := w.opposite
  have hl : leftResidue n d a < n+1 := by omega
  have hr : rightResidue n d b < n+1 := by omega
  obtain ⟨u,t⟩ := (w.normalized l r v).mp p
  rw [weight_branches,u,t]
  exact ⟨regular_eigen root _ hl _,opposite_eigen root _ hr (dvd_of_eq e.symm) _⟩

theorem UnitTwist.regularity (w : UnitTwist n d a b)
    (root : IsPrimitiveRoot ξ (n+1)) :
    (∃! v : weightSpace root (Nat.succ_ne_zero n) (leftResidue n d a),
      ReadsNode n d H J f g v.val) ↔
      X^(H-a).toNat ∣ f ∧ X^(J-b).toNat ∣ g := by
  refine ⟨fun ⟨_,p,_⟩ => p.divides w,fun t => ?_⟩
  obtain ⟨v,h⟩ := w.paired_iff.mpr t
  exact ⟨⟨v,h.forced w root⟩,h,fun _ z => Subtype.ext (z.unique h)⟩
end

end
end EPI.FastChain
