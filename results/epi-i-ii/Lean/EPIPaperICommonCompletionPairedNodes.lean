import EPIPaperICommonCompletionArcEqualizer

/-! I, §7.1. The two ordered nodes and the actual series of their germs. -/

namespace EPI.FastChain.Completion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}

section
/-! I, §7.1. Ordered arcs of the normalization identify the completed local ring. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {x : Z} {U : Z.Opens} {ν : R ⟶ Z} {p q : Spec (.of K) ⟶ R}
    {f g : Spec (.of (PowerSeries K)) ⟶ R}

/-- A pointed pair of arcs, retaining their order in the completed local ring. -/
structure PairedAt (x : Z) (f g : Spec (.of (PowerSeries K)) ⟶ Z) : Prop where
  left : f (closedPoint (PowerSeries K)) = x
  right : g (closedPoint (PowerSeries K)) = x
  jets : TwoJets (maximalIdeal (Z.presheaf.stalk x)) (pull f left) (pull g right)

theorem complete_pair [IsAffineHom ν] {b : Z ⟶ Spec (.of K)} [IsSeparated b]
    {ρ : R ⟶ Spec (.of K)} [IsSeparated ρ] (base : ν ≫ b = ρ)
    (v : p ≫ ρ = 𝟙 _) (v' : q ≫ ρ = 𝟙 _)
    (l : parameter f) (r : parameter g)
    (e : center K ≫ f = p) (d : center K ≫ g = q)
    (n : p (closedPoint K) ≠ q (closedPoint K)) (w : p ≫ ν = q ≫ ν)
    (a : IsAffineOpen U) (h : ν (p (closedPoint K)) ∈ U)
    (u : ∀ s : Γ(R,ν ⁻¹ᵁ U), (∃! t : Γ(Z,U), ν.app U t = s) ↔ SameValue p q s) :
    PairedAt (ν (p (closedPoint K))) (f ≫ ν) (g ≫ ν) := by
  have c := point_closed (p:=p ≫ ν) (b:=b) (by rw [Category.assoc,base,v])
  have z : (f ≫ ν) (closedPoint (PowerSeries K)) = ν (p (closedPoint K)) :=
    congrArg ν (arc_point e)
  have y : (g ≫ ν) (closedPoint (PowerSeries K)) = ν (p (closedPoint K)) :=
    (congrArg ν (arc_point d)).trans
      (congrArg (fun t : Spec (.of K) ⟶ Z => t (closedPoint K)) w.symm)
  refine ⟨z,y,lift_pair a h c z y ?_⟩
  have t := on_pair a l r e d (point_closed v) (point_closed v') n w u
    (z.symm ▸ h) (y.symm ▸ h)
  have m : (⟨_,z.symm ▸ h⟩ : U) = ⟨_,h⟩ := Subtype.ext z
  rw [m] at t
  exact t
end

section
/-! I, §7.1. The two ordered nodes of the contracted four-point line. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {ρ : R ⟶ Spec (.of K)} {b : Z ⟶ Spec (.of K)}
    {m : Spec (.of K) ⟶ R} {f g : Spec (.of (PowerSeries K)) ⟶ R}

theorem avoid {x y : Z} (c : IsClosed ({y} : Set Z)) (e : x ≠ y) :
    ∃ U : Z.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∉ U := by
  let V : Z.Opens := ⟨_,c.isOpen_compl⟩
  obtain ⟨U,a,h,k⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
    (show x ∈ V from e)
  exact ⟨U,a,h,fun j => (show y ≠ y from k j) rfl⟩

theorem paired_left [IsSeparated b] [IsSeparated ρ] (D : FourPoint ρ m b)
    (l : parameter f) (r : parameter g)
    (e : center K ≫ f = D.q 0) (d : center K ≫ g = D.q 1) :
    PairedAt (D.ν (D.q 0 (closedPoint K))) (f ≫ D.ν) (g ≫ D.ν) := by
  have := D.finite
  have c := point_closed (p:=D.q 2 ≫ D.ν) (b:=b) (by rw [Category.assoc,D.base,D.rational])
  obtain ⟨U,a,h,k⟩ := avoid c D.distinct
  refine complete_pair D.base (D.rational _) (D.rational _) l r e d
    (D.separate _ _ (by decide)) D.first a h (fun s => ?_)
  rw [D.equalizer,and_iff_left]
  exact fun t => (k (t (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial))).elim

theorem paired_right [IsSeparated b] [IsSeparated ρ] (D : FourPoint ρ m b)
    (l : parameter f) (r : parameter g)
    (e : center K ≫ f = D.q 2) (d : center K ≫ g = D.q 3) :
    PairedAt (D.ν (D.q 2 (closedPoint K))) (f ≫ D.ν) (g ≫ D.ν) := by
  have := D.finite
  have c := point_closed (p:=D.q 0 ≫ D.ν) (b:=b) (by rw [Category.assoc,D.base,D.rational])
  obtain ⟨U,a,h,k⟩ := avoid c D.distinct.symm
  refine complete_pair D.base (D.rational _) (D.rational _) l r e d
    (D.separate _ _ (by decide)) D.second a h (fun s => ?_)
  rw [D.equalizer,and_iff_right]
  exact fun t => (k (t (show closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial))).elim
end

section
/-! I, §7.1. The two actual series of a special-fibre germ. -/
open EPI.FastChain.Specialization
variable {x : Z} {U : Z.Opens} {f g : Spec (.of (PowerSeries K)) ⟶ Z}

namespace PairedAt
variable (t : PairedAt x f g)

def equiv : formalRing (Z.presheaf.stalk x) ≃+* SpecialChart K := t.jets.equiv

def germ (h : x ∈ U) : Γ(Z,U) →+* SpecialChart K :=
  t.equiv.toRingHom.comp ((algebraMap (Z.presheaf.stalk x)
    (formalRing (Z.presheaf.stalk x))).comp (Z.presheaf.germ U x h).hom)

theorem branches (h : x ∈ U) (s : Γ(Z,U)) :
    nodeBranch K 0 (t.germ h s) = read f (V:=U) (t.left.symm ▸ h) s ∧
    nodeBranch K 1 (t.germ h s) = read g (V:=U) (t.right.symm ▸ h) s :=
  let a := t.jets.reads (Z.presheaf.germ U x h s)
  ⟨a.1.trans (pull_germ t.left h s),a.2.trans (pull_germ t.right h s)⟩

end PairedAt
end

end
end EPI.FastChain.Completion
