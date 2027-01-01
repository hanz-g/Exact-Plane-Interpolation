import EPIPaperICommonOverlapGenericSymmetricPower
import EPIPaperIBridgeComparisonClosedCounit
import EPIPaperICommonFibreFrameTest

/-! I, §7.5. Lift two prescribed ordinary generators at once and compare their ratios on the closed open. -/

namespace EPI.FastChain.Overlap
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open scoped AlgebraicGeometry
universe u
variable {X : Scheme.{u}} {M N : X.Modules} {U O W V : X.Opens} {ι : Type}
variable {P : X.Modules}

section
/-! I, §7.5. Glue compatible local line generators on a basis of opens, retaining every specified formula. -/
open EPI.FastChain.Coarse
variable {I : X.Opens → Type u}

/-- Convert an isomorphism on all smaller opens to a line generator. -/
def lineFromIso (e : IsoOn (unit X) M U) : LineFrame M U where
  section₀ := e.app le_rfl (1 : Γ(X,U))
  frame W j := by
    have d : shrink M j (e.app le_rfl (1 : Γ(X,U))) =
        e.app j.le (1 : Γ(X,W)) :=
      (e.natural le_rfl j (1 : Γ(X,U))).symm.trans
        (congrArg (e.app j.le) (map_one (X.presheaf.map j.op).hom))
    have a : (fun r : Γ(X,W) => r • shrink M j (e.app le_rfl (1 : Γ(X,U)))) = e.app j.le := by
      funext r
      rw [d]
      refine ((e.app j.le).map_smul r (1 : Γ(X,W))).symm.trans ?_
      exact congrArg (e.app j.le) (mul_one r)
    exact a.symm ▸ (e.app j.le).bijective

theorem glue_frames (d : BasisBelow U I) (m : ∀ W, I W → LineFrame M W)
    (w : ∀ {A B : X.Opens}, A ≤ U → ∀ (i : B ⟶ A) (a : I A) (b : I B),
      ((m A a).restrict i).section₀ = (m B b).section₀) :
    ∃ f : LineFrame M U, ∀ (V : X.Opens) (p : V ≤ U) (b : I V),
      gen f p = (m V b).section₀ := by
  let e : IsoBasis (unit X) M U I :=
    { cover := d
      app := fun {_} _ a => (m _ a).synthesis
      natural := by
        intro W V h a i b x
        exact (congrArg ((res i.le (show Γ(X,V) from x)) • ·) (w h i a b).symm).trans
          ((shrink M i).map_smulₛₗ x (m V a).section₀).symm }
  refine ⟨lineFromIso e.iso,fun V p b => ?_⟩
  let j := homOfLE p
  refine (e.iso.natural le_rfl j (1 : Γ(X,U))).symm.trans ?_
  refine (congrArg (e.iso.app p) (map_one (X.presheaf.map j.op).hom)).trans ?_
  exact (e.iso_apply p b _).trans (one_smul Γ(X,V) _)
end

section
/-! I, §7.5. Lift an arbitrary chosen generator of the closed line locally around each point. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}

/-- Trivializations on the total space along the chosen ordinary open. -/
def Ordinary (M : X.Modules) (T : Y.Opens) : Prop :=
  ∀ y ∈ T, ∃ U : X.Opens, p y ∈ U ∧ Nonempty (LineFrame M U)

theorem Ordinary.lift [IsClosedImmersion p] (e : Ordinary p M T)
    (a : LineFrame ((pullback p).obj M) T) (h : J ≤ T) {y : Y} (z : y ∈ J) :
    ∃ U : X.Opens, IsAffineOpen U ∧ p y ∈ U ∧ ∃ v : p ⁻¹ᵁ U ≤ J,
      ∃ m : LineFrame M U, (m.onPreimage p).section₀ = gen a (v.trans h) := by
  obtain ⟨U,b,⟨m⟩⟩ := e y (h z)
  obtain ⟨S,v,c⟩ := p.isClosedEmbedding.isInducing.isOpen_iff.mp J.isOpen
  let W : X.Opens := ⟨S,v⟩
  have w : p ⁻¹ᵁ W = J := SetLike.ext' c
  obtain ⟨V,d,i,r⟩ := exists_isAffineOpen_mem_and_subset
    (show p y ∈ U ⊓ W from ⟨b,w.ge z⟩)
  have k : p ⁻¹ᵁ V ≤ J := (p.preimage_mono (r.trans inf_le_right)).trans w.le
  obtain ⟨O,g,f,u,ℓ,l⟩ := lift_twist p d (m.restrict (homOfLE (r.trans inf_le_left)))
    (a.restrict (homOfLE (k.trans h)))
  exact ⟨O,g,u.ge i,u.le.trans k,ℓ,l.trans
    (gen_shrink a _ ((TopologicalSpace.Opens.map p.base).map f))⟩

theorem Ordinary.hom (e : Ordinary p M T) (v : Ordinary p N T) :
    Ordinary p (homSheaf M N) T := by
  intro y h
  obtain ⟨U,x,⟨m⟩⟩ := e y h
  obtain ⟨V,z,⟨n⟩⟩ := v y h
  exact ⟨U ⊓ V,⟨x,z⟩,⟨homFrame (m.restrict (homOfLE inf_le_left))
    (n.restrict (homOfLE inf_le_right))⟩⟩
end

section
/-! I, §7.5. Two prescribed ordinary line generators lift on a common basis of opens. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} (a : LineFrame ((pullback p).obj M) T)
  (b : LineFrame ((pullback p).obj N) T)

/-- Two lifts on one ambient neighbourhood. -/
structure TwoLifts (J : Y.Opens) where
  domain : X.Opens
  left : LineFrame M domain
  right : LineFrame N domain
  above : J ≤ p ⁻¹ᵁ domain
  inside : J ≤ T
  first : (left.over p above).section₀ = gen a inside
  second : (right.over p above).section₀ = gen b inside

theorem pull_gen {m : LineFrame M U} (l : V ≤ U) (r : p ⁻¹ᵁ U ≤ T)
    (e : (m.onPreimage p).section₀ = gen a r) :
    ((m.restrict (homOfLE l)).over p le_rfl).section₀ =
      gen a ((p.preimage_mono l).trans r) := by
  let i := (TopologicalSpace.Opens.map p.base).map (homOfLE l)
  refine (gen_self ((m.restrict (homOfLE l)).onPreimage p)).trans ?_
  exact (LineFrame.onPreimage_shrink p _ _).trans
    ((congrArg (shrink ((pullback p).obj M) i) e).trans (gen_shrink _ _ i))

theorem basis_lifts [IsClosedImmersion p] (u : Ordinary p M T) (v : Ordinary p N T) :
    BasisBelow T (TwoLifts a b) := by
  intro J h y z
  obtain ⟨U,_,d,s,m,r⟩ := u.lift p a h z
  obtain ⟨V,_,e,t,n,w⟩ := v.lift p b h z
  have l : U ⊓ V ≤ U := inf_le_left
  have l' : U ⊓ V ≤ V := inf_le_right
  have k := (p.preimage_mono l).trans s
  exact ⟨p ⁻¹ᵁ (U ⊓ V),k,⟨d,e⟩,⟨⟨U ⊓ V,m.restrict (homOfLE l),n.restrict (homOfLE l'),
    le_rfl,k.trans h,pull_gen a l (s.trans h) r,pull_gen b l' (t.trans h) w⟩⟩⟩
end

section
/-! I, §7.5. The quotient of the scaling factors for Hom from evaluating on a local generator. -/
open EPI.FastChain.Coarse

/-- The ratio of the two Hom generators is determined by its action
on the first generator. This avoids dividing by any function. -/
theorem hom_cross {m m' : LineFrame M U} {n n' : LineFrame N U} {x y z : Γ(X,U)}
    (a : m.section₀ = x • m'.section₀) (b : n.section₀ = y • n'.section₀)
    (c : (homFrame m n).section₀ = z • (homFrame m' n').section₀) :
    z*x = y := by
  apply n'.at_self.injective
  change (z*x) • n'.section₀ = y • n'.section₀
  rw [← b,← homFrame_eval m n,c,hom_smul_self,a]
  exact (mul_smul z x n'.section₀).trans
    (congrArg (z • ·) ((((sectionHom (homFrame m' n').section₀).app le_rfl).map_smul x
      m'.section₀).trans (congrArg (x • ·) (homFrame_eval m' n'))).symm)

theorem scalar_fixed {m : LineFrame M U} {r : Γ(X,U)} (e : m.section₀ = r • m.section₀) :
    r = 1 :=
  m.at_self.injective (e.symm.trans (one_smul Γ(X,U) m.section₀).symm)
end

section
/-! I, §7.5. The ratio of two representatives of the same generator pulls back to one. -/
open EPI.FastChain.Coarse
variable {Y : Scheme.{u}} (p : Y ⟶ X) {J T : Y.Opens}
variable {p} (a : LineFrame ((pullback p).obj M) T)
  (b : LineFrame ((pullback p).obj N) T)
variable {A B : Y.Opens}

theorem ratio_one {m : LineFrame M U} {n : LineFrame M V}
    {h : A ≤ p ⁻¹ᵁ U} {k : B ≤ p ⁻¹ᵁ V}
    {l : A ≤ T} {r : B ≤ T} (i : B ⟶ A)
    (u : (m.over p h).section₀ = gen a l) (v : (n.over p k).section₀ = gen a r)
    (j : W ≤ U) (j' : W ≤ V) (w : B ≤ p ⁻¹ᵁ W) {x : Γ(X,W)}
    (e : (m.restrict (homOfLE j)).section₀ = x • (n.restrict (homOfLE j')).section₀) :
    p.appLE W B w x = 1 := by
  apply scalar_fixed (m:=n.over p k)
  refine Eq.trans ?_ (frame_over_scale m n h k i j j' w e)
  exact v.trans (((congrArg (shrink ((pullback p).obj M) i) u).trans
    (gen_shrink a l i)).symm)
end

end
end EPI.FastChain.Overlap
