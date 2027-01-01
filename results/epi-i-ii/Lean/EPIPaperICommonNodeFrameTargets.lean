import EPIPaperICommonNodeInvariantValues

/-! I, §§7.1, 7.5. Choose compatible nonzero coarse values through any permutation and unit changes of paired frames. -/

namespace EPI.Incidence.Coble.TwistedNode
noncomputable section
set_option autoImplicit false
variable {K : Type*} [Field K] {m r d : ℕ} {ξ : K}

section
/-! A unit change of branch frames and an arbitrary permutation of coordinates induce an invertible readout on constant vectors. -/
variable {ι : Type*}

structure EndFrame (K : Type*) (ι : Type*) [Field K] where
  perm : Equiv.Perm ι
  scalar : ι → (PowerSeries K)ˣ

namespace EndFrame
variable (e : EndFrame K ι)

def read (f : ι → PowerSeries K) (i : ι) : PowerSeries K :=
  e.scalar i * f (e.perm i)

def c (i : ι) : Kˣ := Units.map PowerSeries.constantCoeff.toMonoidHom (e.scalar i)

def residue : (ι → K) ≃ (ι → K) where
  toFun v i := e.c i * v (e.perm i)
  invFun v i := (e.c (e.perm.symm i))⁻¹ * v (e.perm.symm i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

theorem read_value (f : ι → PowerSeries K) (i : ι) :
    (e.read f i).constantCoeff = e.residue (fun j => (f j).constantCoeff) i := by
  rw [read,map_mul]
  rfl

theorem residue_zero : e.residue 0 = 0 := by
  ext i
  exact mul_zero _

theorem prescribed (v : ι → K) (p : ∃ i, v i ≠ 0) :
    ∃ a : ι → K, (∃ i, a i ≠ 0) ∧ e.residue a = v := by
  obtain ⟨i,h⟩ := p
  refine ⟨e.residue.symm v,?_,e.residue.apply_symm_apply v⟩
  by_contra! q
  have eq : e.residue.symm v = 0 := funext q
  apply h
  exact congrFun ((e.residue.apply_symm_apply v).symm.trans
    ((congrArg e.residue eq).trans e.residue_zero)) i

end EndFrame
end

section
/-! Conductor data for an arbitrary paired frame on the two coarse branches. Both permutations and both unit factors may vary. -/
structure NodeFrame (K : Type*) (ι : Type*) [Field K] where
  m : ℕ
  ξ : K
  h : IsPrimitiveRoot ξ m
  hm : m ≠ 0
  R : ι → ℕ
  D : ι → ℕ
  hr : ∀ i, R i < m
  hd : ∀ i, D i < m
  balance : ∀ i, m ∣ R i + D i
  left : EndFrame K ι
  right : EndFrame K ι

variable {ι : Type*}

namespace NodeFrame
variable (s : NodeFrame K ι)

def OnNode (f g : ι → PowerSeries K) (v : ι → SpecialChart K) : Prop :=
  VectorOnNode s.ξ s.hm s.R s.D (s.left.read f) (s.right.read g) v

theorem unique (f g : ι → PowerSeries K) :
    (∃! v, s.OnNode f g v) ↔
      ∀ i, s.R i = 0 → s.left.residue (fun j => (f j).constantCoeff) i =
        s.right.residue (fun j => (g j).constantCoeff) i := by
  rw [show (∃! v, s.OnNode f g v) ↔ _ from node_iff s.h s.hm s.hr s.hd s.balance]
  simp only [Compatible,EndFrame.read_value]

theorem primitive (f g : ι → PowerSeries K) :
    (∃! v, s.OnNode f g v ∧ ∃ i, IsUnit (v i)) ↔
      (∀ i, s.R i = 0 → s.left.residue (fun j => (f j).constantCoeff) i =
        s.right.residue (fun j => (g j).constantCoeff) i) ∧
      ∃ i, s.R i = 0 ∧ s.left.residue (fun j => (f j).constantCoeff) i ≠ 0 := by
  unfold OnNode
  rw [primitive_node_iff s.h s.hm s.hr s.hd s.balance]
  simp only [Compatible, Nonvanishing, EndFrame.read_value]

end NodeFrame
end

section
/-! At any node with one invariant position choose two nonzero residue vectors. Every pair of germs taking those values has primitive descent. -/
variable {ι : Type*}

namespace NodeFrame
variable (s : NodeFrame K ι)

def Targets (a b : ι → K) : Prop :=
  (∃ i, a i ≠ 0) ∧ (∃ i, b i ≠ 0) ∧
    ∀ f g : ι → PowerSeries K, (∀ i, (f i).constantCoeff = a i) →
      (∀ i, (g i).constantCoeff = b i) → ∃! v, s.OnNode f g v ∧ ∃ i, IsUnit (v i)

theorem choose_targets (hinv : ∃ j, s.R j = 0) :
    ∃ a b : ι → K, s.Targets a b := by
  classical
  obtain ⟨j,z⟩ := hinv
  let v : ι → K := fun i => if i = j then 1 else 0
  have p : v j ≠ 0 := by simp [v]
  obtain ⟨a,ha,ea⟩ := s.left.prescribed v ⟨j,p⟩
  obtain ⟨b,hb,eb⟩ := s.right.prescribed v ⟨j,p⟩
  refine ⟨a,b,ha,hb,?_⟩
  intro f g l r
  rw [s.primitive,funext l,funext r,ea,eb]
  exact ⟨fun _ _ => rfl,j,z,p⟩

theorem no_equations (n : ∀ i, s.R i ≠ 0) (f g : ι → PowerSeries K) :
    ∃! v, s.OnNode f g v ∧ ∀ i, value K (v i) = 0 :=
  no_invariant s.h s.hm s.hr s.hd s.balance n (s.left.read f) (s.right.read g)

end NodeFrame
end

end
end EPI.Incidence.Coble.TwistedNode
