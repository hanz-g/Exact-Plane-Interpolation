import EPIPaperICommonCompletionPolynomialParameter
import EPIPaperICommonCoordinateMarkedOpen

/-! I, §7.1. Taylor arcs on the normalization, their residues, and all affine jets. -/

namespace EPI.FastChain.Completion
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open IsLocalRing EPI.Incidence.Coble.TwistedNode
universe u
variable {K : Type u} [Field K] {R Z Y : Scheme.{u}}

section
/-! I, §7.1. The Taylor arc and its centre. -/
open Coordinate Polynomial

def center (K : Type u) [Field K] : Spec (.of K) ⟶ Spec (.of (PowerSeries K)) :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

theorem center_closed : center K (closedPoint K) = closedPoint (PowerSeries K) := by
  have : IsLocalHom (CommRingCat.ofHom (PowerSeries.constantCoeff (R:=K))).hom :=
    by
      apply IsLocalHom.of_surjective
      intro a
      exact ⟨PowerSeries.C (a : K),by change PowerSeries.constantCoeff (PowerSeries.C (a : K)) = _; simp⟩
  exact Spec_closedPoint

def arc (a : K) : Spec (.of (PowerSeries K)) ⟶ line K :=
  Spec.map (CommRingCat.ofHom (atPoint a))

theorem arc_param (a : K) : parameter (arc a) := by
  have : (RingHom.ker (evalRingHom a)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun b => ⟨C b,eval_C⟩
  exact (taylor_jet a).toSpec

@[reassoc]
theorem arc_at (a : K) : center K ≫ arc a = pt a := by
  rw [center,arc,pt,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (atPoint_zero a)
end

section
/-! I, §7.1. Reading local functions on a branch commutes with reduction. -/
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {V : R.Opens}

theorem inside (f : Spec (.of A) ⟶ R) (h : f (closedPoint A) ∈ V) : ⊤ ≤ f ⁻¹ᵁ V :=
  (Scheme.preimage_eq_top_of_closedPoint_mem f h).ge

def read (f : Spec (.of A) ⟶ R) (h : f (closedPoint A) ∈ V) : Γ(R,V) →+* A :=
  (f.appLE V ⊤ (inside f h) ≫ (Scheme.ΓSpecIso (.of A)).hom).hom

theorem read_germ (f : Spec (.of A) ⟶ R) (h : f (closedPoint A) ∈ V) (s : Γ(R,V)) :
    Scheme.stalkClosedPointTo f (R.presheaf.germ V _ h s) = read f h s := by
  rw [← ConcreteCategory.comp_apply,Scheme.germ_stalkClosedPointTo]
  rfl

theorem read_comp (f : Spec (.of A) ⟶ Z) (j : Z ⟶ R)
    (h : (f ≫ j) (closedPoint A) ∈ V) (s : Γ(R,V)) :
    read (f ≫ j) h s = read (V:=j ⁻¹ᵁ V) f h (j.app V s) := by
  unfold read
  rw [Scheme.Hom.comp_appLE]
  rfl

theorem read_base (f : Spec (.of A) ⟶ R) (l : A →+* B)
    (h : f (closedPoint A) ∈ V) (k : (Spec.map (CommRingCat.ofHom l) ≫ f) (closedPoint B) ∈ V)
    (s : Γ(R,V)) :
    read (Spec.map (CommRingCat.ofHom l) ≫ f) k s = l (read f h s) := by
  let m := Spec.map (CommRingCat.ofHom l)
  have e : (m ≫ f).appLE V ⊤ (inside _ k) = f.appLE V ⊤ (inside _ h) ≫ m.appTop := by
    rw [Scheme.Hom.comp_appLE,Scheme.Hom.appLE,Category.assoc]
    unfold Scheme.Hom.appTop
    erw [m.app_eq_appLE,m.map_appLE]
    rfl
  unfold read
  erw [e,Category.assoc,Scheme.ΓSpecIso_naturality]
  rfl
end

section
/-! I, §7.1. The equal-value condition reads exactly the two constant terms. -/
open EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {V : R.Opens} {f g : Spec (.of (PowerSeries K)) ⟶ R}
    {p q : Spec (.of K) ⟶ R}

theorem arc_point (e : center K ≫ f = p) :
    f (closedPoint (PowerSeries K)) = p (closedPoint K) := by
  rw [← e]
  change _ = f (center K (closedPoint K))
  rw [center_closed]

theorem at_center (e : center K ≫ f = p) (h : f (closedPoint (PowerSeries K)) ∈ V)
    (s : Γ(R,V)) (a : ⊤ ≤ p ⁻¹ᵁ V) :
    PowerSeries.constantCoeff (read f h s) = (Scheme.ΓSpecIso (.of K)).hom
      (p.appLE V ⊤ a s) := by
  subst p
  have t : (center K ≫ f) (closedPoint K) ∈ V := a trivial
  exact (read_base f PowerSeries.constantCoeff h t s).symm

theorem same_iff (e : center K ≫ f = p) (d : center K ≫ g = q)
    (h : f (closedPoint (PowerSeries K)) ∈ V) (k : g (closedPoint (PowerSeries K)) ∈ V)
    (s : Γ(R,V)) :
    SameValue p q s ↔
      PowerSeries.constantCoeff (read f h s) = PowerSeries.constantCoeff (read g k s) := by
  have a := inside p (V:=V) (by rwa [← arc_point e])
  have b := inside q (V:=V) (by rwa [← arc_point d])
  rw [at_center e h s a,at_center d k s b]
  refine ⟨fun l => congrArg _ (l a b),fun l _ _ => ?_⟩
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).hom).injective l
end

section
/-! I, §7.1. A parameter reads all jets in each affine neighbourhood of the point. -/
variable {V : R.Opens} {f : Spec (.of (PowerSeries K)) ⟶ R}

theorem affine_jet (a : IsAffineOpen V) (x : V) (h : IsClosed ({x.val} : Set R)) :
    OnJets (a.primeIdealOf x).asIdeal (maximalIdeal (R.presheaf.stalk x))
      (R.presheaf.germ V x x.property).hom := by
  let := R.presheaf.algebra_section_stalk x
  have := a.isLocalization_stalk x
  have := a.primeIdealOf_isMaximal_of_isClosed x h
  exact at_maximal _ _

theorem parameter.read_on (t : parameter f) (a : IsAffineOpen V)
    (h : f (closedPoint (PowerSeries K)) ∈ V)
    (x : IsClosed ({f (closedPoint (PowerSeries K))} : Set R)) :
    OneJet (a.primeIdealOf ⟨_,h⟩).asIdeal (read f h) := by
  exact t.back (affine_jet a ⟨_,h⟩ x) (read_germ f h)
end

end
end EPI.FastChain.Completion
