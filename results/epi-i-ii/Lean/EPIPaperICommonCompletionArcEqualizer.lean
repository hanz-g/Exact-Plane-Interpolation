import EPIPaperICommonCompletionBranchEvaluation

/-! I, §7.1. Jets of the affine equalizer and the arcs through one point. -/

namespace EPI.FastChain.Completion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}

section
/-! I, §7.1. Reading two arcs through one point directly on the stalk. -/
variable {x : Z} {U : Z.Opens} {f g : Spec (.of (PowerSeries K)) ⟶ Z}

def pull (f : Spec (.of (PowerSeries K)) ⟶ Z)
    (e : f (closedPoint (PowerSeries K)) = x) : Z.presheaf.stalk x →+* PowerSeries K :=
  by
    subst x
    exact (Scheme.stalkClosedPointTo f).hom

theorem pull_germ (e : f (closedPoint (PowerSeries K)) = x) (h : x ∈ U)
    (s : Γ(Z,U)) :
    pull f e (Z.presheaf.germ U x h s) = read f (V:=U) (e.symm ▸ h) s := by
  subst x
  exact read_germ f h s

theorem lift_pair (a : IsAffineOpen U) (h : x ∈ U) (c : IsClosed ({x} : Set Z))
    (e : f (closedPoint (PowerSeries K)) = x) (d : g (closedPoint (PowerSeries K)) = x)
    (k : TwoJets (a.primeIdealOf ⟨_,h⟩).asIdeal (read f (V:=U) (e.symm ▸ h))
      (read g (V:=U) (d.symm ▸ h))) :
    TwoJets (maximalIdeal (Z.presheaf.stalk x)) (pull f e) (pull g d) :=
  k.forward (affine_jet a ⟨_,h⟩ c) (pull_germ e h) (pull_germ d h)
end

section
/-! I, §7.1. Two distinct rational points have comaximal ideals on every affine neighbourhood. -/
variable {V : R.Opens} {U : Z.Opens} {ν : R ⟶ Z}

theorem separate (a : IsAffineOpen V) (x y : V)
    (h : IsClosed ({x.val} : Set R)) (k : IsClosed ({y.val} : Set R)) (e : x.val ≠ y.val) :
    IsCoprime (a.primeIdealOf x).asIdeal (a.primeIdealOf y).asIdeal := by
  have := a.primeIdealOf_isMaximal_of_isClosed x h
  have := a.primeIdealOf_isMaximal_of_isClosed y k
  apply Ideal.isCoprime_of_isMaximal
  intro d
  apply e
  exact (a.fromSpec_primeIdealOf x).symm.trans
    ((congrArg a.fromSpec (PrimeSpectrum.ext d)).trans (a.fromSpec_primeIdealOf y))

theorem pull_ideal (a : IsAffineOpen U) (k : IsAffineOpen (ν ⁻¹ᵁ U))
    (x : ν ⁻¹ᵁ U) (s : Γ(Z,U)) :
    s ∈ (a.primeIdealOf ⟨ν x,x.property⟩).asIdeal ↔
      ν.app U s ∈ (k.primeIdealOf x).asIdeal := by
  obtain ⟨x,hx⟩ := x
  have h := IsAffineOpen.comap_primeIdealOf_appLE (f:=ν) U a _ k le_rfl hx
  rw [Scheme.Hom.appLE_eq_app] at h
  exact Iff.of_eq (congrArg (fun p => s ∈ PrimeSpectrum.asIdeal p) h.symm)
end

section
/-! I, §7.1. The affine equalizer and the pair of completed parameters. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {x : Z} {U : Z.Opens} {ν : R ⟶ Z} {p q : Spec (.of K) ⟶ R}
    {f g : Spec (.of (PowerSeries K)) ⟶ R}

theorem on_pair [IsAffineHom ν] (a : IsAffineOpen U)
    (l : parameter f) (r : parameter g)
    (e : center K ≫ f = p) (d : center K ≫ g = q)
    (c : IsClosed ({p (closedPoint K)} : Set R)) (c' : IsClosed ({q (closedPoint K)} : Set R))
    (n : p (closedPoint K) ≠ q (closedPoint K)) (w : p ≫ ν = q ≫ ν)
    (u : ∀ s : Γ(R,ν ⁻¹ᵁ U), (∃! t : Γ(Z,U), ν.app U t = s) ↔ SameValue p q s)
    (h : (f ≫ ν) (closedPoint (PowerSeries K)) ∈ U)
    (k : (g ≫ ν) (closedPoint (PowerSeries K)) ∈ U) :
    TwoJets (a.primeIdealOf ⟨_,h⟩).asIdeal (read (f ≫ ν) h) (read (g ≫ ν) k) := by
  rw [← arc_point e] at c n
  rw [← arc_point d] at c' n
  have v := a.preimage ν
  have i : Function.Injective (ν.app U) := fun s _ t =>
    ((u _).mpr (SameValue.from_target w s)).unique rfl t.symm
  have y := l.read_on v h c
  have z := r.read_on v k c'
  have b := separate v ⟨_,h⟩ ⟨_,k⟩ c c' n
  have t := of_equal_values (l:=(ν.app U).hom) y z b i (pull_ideal a v ⟨_,h⟩)
    (fun s => by
      rw [← same_iff (V:=ν ⁻¹ᵁ U) e d h k s]
      exact ⟨by rintro ⟨t,rfl⟩; exact SameValue.from_target w t,
        fun m => ((u s).mpr m).exists⟩)
  have j : read (f ≫ ν) h = (read (V:=ν ⁻¹ᵁ U) f h).comp (ν.app U).hom :=
    RingHom.ext (read_comp f ν h)
  have j' : read (g ≫ ν) k = (read (V:=ν ⁻¹ᵁ U) g k).comp (ν.app U).hom :=
    RingHom.ext (read_comp g ν k)
  rw [j,j']
  exact t
end

end
end EPI.FastChain.Completion
