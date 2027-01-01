import EPIPaperICommonOverlapGlueOnTwo
import TauCeti.AlgebraicGeometry.Modules.Biprod
import EPIExtensionRow

/-! I, §7.5. Split charts on two opens imply short exactness. Glue the universal kernel factorization. -/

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
/-! I, §7.5. Coordinates of a direct sum on every open and under restriction. -/
open CategoryTheory.Limits

def two (M N : X.Modules) (W : X.Opens) :
    (sectionsFunctor W).obj (M ⊞ N) ≃ₗ[Γ(X,W)]
      (sectionsFunctor W).obj M × (sectionsFunctor W).obj N where
  toLinearMap := ((sectionsFunctor W).map biprod.fst).hom.prod
    ((sectionsFunctor W).map biprod.snd).hom
  invFun z := (biprod.inl : M ⟶ M ⊞ N).app W z.1 + (biprod.inr : N ⟶ M ⊞ N).app W z.2
  left_inv z := congrArg (fun f : M ⊞ N ⟶ M ⊞ N => f.app W z) biprod.total
  right_inv z := by
    let i : M ⟶ M ⊞ N := biprod.inl
    let j : N ⟶ M ⊞ N := biprod.inr
    apply Prod.ext
    · change (biprod.fst : M ⊞ N ⟶ M).app W (i.app W z.1 + j.app W z.2) = z.1
      rw [map_add]
      change (i ≫ biprod.fst).app W z.1 + (j ≫ biprod.fst).app W z.2 = z.1
      dsimp only [i,j]
      rw [biprod.inl_fst,biprod.inr_fst]
      exact add_zero _
    change (biprod.snd : M ⊞ N ⟶ N).app W (i.app W z.1 + j.app W z.2) = z.2
    rw [map_add]
    change (i ≫ biprod.snd).app W z.1 + (j ≫ biprod.snd).app W z.2 = z.2
    dsimp only [i,j]
    rw [biprod.inl_snd,biprod.inr_snd]
    exact zero_add _

theorem two_shrink (j : V ⟶ W) (z : Γ(M ⊞ N,W)) :
    two M N V (shrink _ j z) =
      (shrink M j (two M N W z).1, shrink N j (two M N W z).2) :=
  Prod.ext (Hom.naturality_apply biprod.fst j z) (Hom.naturality_apply biprod.snd j z)
end

section
/-! I, §7.5. The elementary shear of the direct sum, with no triviality assumption. -/
open CategoryTheory.Limits

def tilt {R A B : Type u} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (u : B →ₗ[R] A) : (A × B) ≃ₗ[R] A × B where
  toFun z := (z.1 + u z.2,z.2)
  invFun z := (z.1 - u z.2,z.2)
  left_inv z := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv z := Prod.ext (sub_add_cancel _ _) rfl
  map_add' z t := Prod.ext (by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel) rfl
  map_smul' r z := Prod.ext (by simp only [Prod.smul_fst,Prod.smul_snd,_root_.map_smul,
    smul_add,RingHom.id_apply]) rfl

def triangular (u : MapOn N M U) : IsoOn (M ⊞ N) (M ⊞ N) U where
  app {W} h := (two M N W).trans ((tilt (u.app h)).trans (two M N W).symm)
  natural {V W} h j z := by
    apply (two M N V).injective
    simp only [LinearEquiv.trans_apply,two_shrink,LinearEquiv.apply_symm_apply]
    erw [two_shrink (M:=M) (N:=N) j ((two M N W).symm (tilt (u.app h) (two M N W z))),
      LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ rfl
    exact (congrArg ((shrink M j (two M N W z).1) + ·)
      (u.natural h j (two M N W z).2)).trans ((shrink M j).map_add _ _).symm

theorem triangular_apply (u : MapOn N M U) (h : W ≤ U) (z : Γ(M ⊞ N,W)) :
    two M N W ((triangular u).app h z) =
      ((two M N W z).1 + u.app h (two M N W z).2,(two M N W z).2) :=
  (two M N W).apply_symm_apply _
end

section
/-! I, §7.5. A splitting on an open gives pointwise injections and surjections. -/
open CategoryTheory.Limits
variable {i : M ⟶ P} {p : P ⟶ N} {e : IsoOn P (M ⊞ N) U}

/-- Splittings are recorded on sections rather than just up to
an unspecified isomorphism of the middle term. -/
structure SplitAt (i : M ⟶ P) (p : P ⟶ N) (e : IsoOn P (M ⊞ N) U) : Prop where
  into : ∀ (W : X.Opens) (h : W ≤ U) (x : Γ(M,W)),
    e.app h (i.app W x) = (biprod.inl : M ⟶ M ⊞ N).app W x
  out : ∀ (W : X.Opens) (h : W ≤ U) (y : Γ(P,W)),
    p.app W y = (biprod.snd : M ⊞ N ⟶ N).app W (e.app h y)

theorem SplitAt.inj (s : SplitAt i p e) (h : W ≤ U) : Function.Injective (i.app W) := by
  intro a b k
  have v := (s.into W h a).symm.trans ((congrArg (e.app h) k).trans (s.into W h b))
  have q := congrArg ((biprod.fst : M ⊞ N ⟶ M).app W) v
  change (biprod.inl ≫ (biprod.fst : M ⊞ N ⟶ M)).app W a =
    (biprod.inl ≫ (biprod.fst : M ⊞ N ⟶ M)).app W b at q
  rw [biprod.inl_fst] at q
  exact q

theorem SplitAt.surj (s : SplitAt i p e) (h : W ≤ U) : Function.Surjective (p.app W) := by
  intro b
  let z := (biprod.inr : N ⟶ M ⊞ N).app W b
  refine ⟨(e.app h).symm z, (s.out _ h _).trans ?_⟩
  refine (congrArg ((biprod.snd : M ⊞ N ⟶ N).app W) ((e.app h).apply_symm_apply z)).trans ?_
  change (biprod.inr ≫ (biprod.snd : M ⊞ N ⟶ N)).app W b = _
  rw [biprod.inr_snd]
  rfl

theorem SplitAt.zero (s : SplitAt i p e) (h : W ≤ U) (a : Γ(M,W)) :
    p.app W (i.app W a) = 0 := by
  rw [s.out W h,s.into W h]
  change (biprod.inl ≫ (biprod.snd : M ⊞ N ⟶ N)).app W a = _
  rw [biprod.inl_snd]
  rfl
end

section
/-! I, §7.5. Gluing the kernel factorization of an arbitrary morphism. -/
open CategoryTheory.Limits
variable {i : M ⟶ P} {p : P ⟶ N} {e : IsoOn P (M ⊞ N) U}
variable {d : IsoOn P (M ⊞ N) O} {A : X.Modules}

def retractOn (e : IsoOn P (M ⊞ N) U) : MapOn P M U :=
  (MapOn.ofHom biprod.fst U).comp e.toMap

theorem SplitAt.retract (s : SplitAt i p e) (h : W ≤ U) (y : Γ(P,W)) (a : p.app W y = 0) :
    i.app W ((retractOn e).app h y) = y := by
  apply (e.app h).injective
  refine (s.into W h ((retractOn e).app h y)).trans ?_
  let z := e.app h y
  have k : (biprod.snd : M ⊞ N ⟶ N).app W z = 0 := (s.out W h y).symm.trans a
  have t : (biprod.inl : M ⟶ M ⊞ N).app W ((biprod.fst : M ⊞ N ⟶ M).app W z) +
      (biprod.inr : N ⟶ M ⊞ N).app W ((biprod.snd : M ⊞ N ⟶ N).app W z) = z :=
    congrArg (fun f : M ⊞ N ⟶ M ⊞ N => f.app W z) biprod.total
  rw [k,map_zero,add_zero] at t
  exact t

theorem SplitAt.lift (s : SplitAt i p e) (t : SplitAt i p d) (c : U ⊔ O = ⊤)
    (k : A ⟶ P) (a : k ≫ p = 0) : ∃ b : A ⟶ M, b ≫ i = k := by
  have z (W : X.Opens) (x : Γ(A,W)) : p.app W (k.app W x) = 0 :=
    congrArg (fun f : A ⟶ N => f.app W x) a
  obtain ⟨b,⟨u,v⟩,_⟩ := MapOn.glue c
    ((retractOn e).comp (MapOn.ofHom k U)) ((retractOn d).comp (MapOn.ofHom k O))
    (fun W h g x => s.inj h ((s.retract h _ (z W x)).trans (t.retract g _ (z W x)).symm))
  exact ⟨b,ext_two c
    (fun W h x => (congrArg (i.app W) (u W h x)).trans (s.retract h _ (z W x)))
    (fun W g x => (congrArg (i.app W) (v W g x)).trans (t.retract g _ (z W x)))⟩
end

section
/-! I, §7.5. A pair of local splittings implies short exactness on the family. -/
open CategoryTheory.Limits
variable {i : M ⟶ P} {p : P ⟶ N} {e : IsoOn P (M ⊞ N) U}
variable {d : IsoOn P (M ⊞ N) O} {A : X.Modules}

theorem SplitAt.composite (s : SplitAt i p e) (t : SplitAt i p d) (c : U ⊔ O = ⊤) :
    i ≫ p = 0 := ext_two c (fun _ h => s.zero h) (fun _ h => t.zero h)

theorem SplitAt.mono (s : SplitAt i p e) (t : SplitAt i p d) (c : U ⊔ O = ⊤) :
    Mono i where
  right_cancellation _ _ a := ext_two c
    (fun W h x => s.inj h (congrArg (fun k => k.app W x) a))
    (fun W h x => t.inj h (congrArg (fun k => k.app W x) a))

theorem SplitAt.epi (s : SplitAt i p e) (t : SplitAt i p d) (c : U ⊔ O = ⊤) :
    Epi p where
  left_cancellation _ _ a := by
    apply ext_two c
    · intro W h x
      obtain ⟨y,rfl⟩ := s.surj h x
      exact congrArg (fun k => k.app W y) a
    intro W h x
    obtain ⟨y,rfl⟩ := t.surj h x
    exact congrArg (fun k => k.app W y) a

theorem SplitAt.short (s : SplitAt i p e) (t : SplitAt i p d) (c : U ⊔ O = ⊤) :
    (ShortComplex.mk i p (s.composite t c)).ShortExact := by
  have := s.mono t c
  have m := KernelFork.IsLimit.ofι' i (s.composite t c)
    (fun k a => ⟨(s.lift t c k a).choose,(s.lift t c k a).choose_spec⟩)
  exact @ShortComplex.ShortExact.mk _ _ _ _ (ShortComplex.exact_of_f_is_kernel (ShortComplex.mk i p _) m)
    (s.mono t c) (s.epi t c)
end

end
end EPI.FastChain.Overlap
