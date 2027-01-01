import EPIPaperICommonOverlapScalarExtension
import EPIPaperICommonSymmetricTriangularGraph
import EPIPaperICommonSymmetricAdapted

/-! I, §7.5. The split row determines adapted pairs. Their twisted binary forms obey the same diagonal and triangular formulas as the corrected columns. -/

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
/-! I, §7.5. The actual splitting fixes a specific adapted pair on every framed affine open. -/
open CategoryTheory.Limits
variable {D : EPI.ExtRow M N} {e : IsoOn D.E (M ⊞ N) U}
    (s : SplitAt D.i D.p e) (h : W ≤ U) (m : LineFrame M W) (n : LineFrame N W)

def liftSecond (e : IsoOn P (M ⊞ N) U) (h : W ≤ U) (n : LineFrame N W) : Γ(P,W) :=
  (e.app h).symm ((biprod.inr : N ⟶ M ⊞ N).app W n.section₀)

theorem liftSecond_app (e : IsoOn P (M ⊞ N) U) :
    e.app h (liftSecond e h n) = (biprod.inr : N ⟶ M ⊞ N).app W n.section₀ :=
  (e.app h).apply_symm_apply _

include s in
theorem second_projects : D.p.app W (liftSecond e h n) = n.section₀ := by
  refine (s.out W h _).trans ((congrArg ((biprod.snd : M ⊞ N ⟶ N).app W)
    (liftSecond_app h n e)).trans ?_)
  exact congrArg (fun f : N ⟶ N => f.app W n.section₀) biprod.inr_snd

variable [M.IsQuasicoherent] [N.IsQuasicoherent] (w : IsAffineOpen W)

include s w in
theorem split_pair : ∃ b : Pair D.E W, Adapted D.i D.p m b ∧ b true = liftSecond e h n :=
  adapted D.short w m n _ (second_projects s h n)

def splitPair (s : SplitAt D.i D.p e) (h : W ≤ U) (w : IsAffineOpen W)
    (m : LineFrame M W) (n : LineFrame N W) : Pair D.E W :=
  (split_pair s h m n w).choose

theorem split_adapted : Adapted D.i D.p m (splitPair s h w m n) :=
  (split_pair s h m n w).choose_spec.1

theorem first_term : D.i.app W m.section₀ = splitPair s h w m n false :=
  (split_adapted s h m n w).includes

theorem second_term : splitPair s h w m n true = liftSecond e h n :=
  (split_pair s h m n w).choose_spec.2
end

section
/-! I, §7.5. Two coordinates and their independent diagonal rescalings on restriction. -/
open CategoryTheory.Limits
variable {D : EPI.ExtRow M N} {e : IsoOn D.E (M ⊞ N) U}
    (s : SplitAt D.i D.p e) (h : W ≤ U) (m : LineFrame M W) (n : LineFrame N W)
variable [M.IsQuasicoherent] [N.IsQuasicoherent] (w : IsAffineOpen W)

omit [N.IsQuasicoherent] in
theorem two_inr (M : X.Modules) (z : Γ(N,W)) :
    two M N W ((biprod.inr : N ⟶ M ⊞ N).app W z) = (0,z) :=
  Prod.ext (congrArg (fun f : N ⟶ M => f.app W z) biprod.inr_fst)
    (congrArg (fun f : N ⟶ N => f.app W z) (biprod.inr_snd (X:=M)))

theorem split_first :
    two M N W (e.app h (splitPair s h w m n false)) = (m.section₀,0) :=
  (congrArg (fun y => two M N W (e.app h y)) (first_term s h m n w).symm).trans
    ((congrArg (two M N W) (s.into W h _)).trans (two_inl _ _))

theorem split_second :
    two M N W (e.app h (splitPair s h w m n true)) = (0,n.section₀) :=
  (congrArg (fun y => two M N W (e.app h y)) (second_term s h m n w)).trans
    ((congrArg (two M N W) (liftSecond_app h n e)).trans (two_inr _ _))

theorem pair_left (i : V ⟶ W) (v : IsAffineOpen V)
    {m' : LineFrame M V} (n' : LineFrame N V) (a : Γ(X,V))
    (k : (m.restrict i).section₀ = a • m'.section₀) :
    shrink D.E i (splitPair s h w m n false) =
      a • splitPair s (i.le.trans h) v m' n' false := by
  rw [← first_term,← first_term]
  exact (Hom.naturality_apply D.i i m.section₀).symm.trans
    ((congrArg (D.i.app V) k).trans (D.i.app_smul a _))

theorem pair_right (i : V ⟶ W) (v : IsAffineOpen V)
    (m' : LineFrame M V) {n' : LineFrame N V} (a : Γ(X,V))
    (k : (n.restrict i).section₀ = a • n'.section₀) :
    shrink D.E i (splitPair s h w m n true) =
      a • splitPair s (i.le.trans h) v m' n' true := by
  apply (e.app (i.le.trans h)).injective
  rw [second_term,second_term]
  let j : N ⟶ M ⊞ N := biprod.inr
  refine (e.natural h i _).trans ((congrArg (shrink (M ⊞ N) i) (liftSecond_app h n e)).trans ?_)
  refine (Hom.naturality_apply j i n.section₀).symm.trans ((congrArg (j.app V) k).trans ?_)
  exact (j.app_smul a _).trans
    ((congrArg (a • ·) (liftSecond_app (i.le.trans h) n' e).symm).trans
      ((e.app (i.le.trans h)).map_smul a _).symm)
end

section
/-! I, §7.5. The generator of the lifted quotient on the far chart acquires exactly the prescribed first component. -/
open CategoryTheory.Limits
variable {D : EPI.ExtRow M N} [M.IsQuasicoherent] [N.IsQuasicoherent]
    {m : LineFrame M U} {n : LineFrame N U} {c : Γ(X,U ⊓ O)}
    (R : Realization D (entry m n c)) (w : IsAffineOpen W) (h : W ≤ U) (v : W ≤ O)

omit [M.IsQuasicoherent] [N.IsQuasicoherent] in
theorem entry_gen (m : LineFrame M U) (n : LineFrame N U) (c : Γ(X,U ⊓ O)) :
    (entry m n c).app (le_inf h v) (gen n h) =
      res (le_inf h v) c • gen m h := by
  let i := (inf_le_left : U ⊓ O ≤ U)
  let j := homOfLE (le_inf h v)
  exact (congrArg ((entry m n c).app j.le) (gen_shrink n i j).symm).trans
    ((coefficient_gen (n.restrict (homOfLE i)) (m.restrict (homOfLE i)) c j.le).trans
      (congrArg (res j.le c • ·) (gen_shrink m i j)))

theorem Realization.second_change :
    let l := m.restrict (homOfLE h)
    let r := n.restrict (homOfLE h)
    splitPair R.outside v w l r true =
      splitPair R.inside h w l r true +
        res (le_inf h v) c • splitPair R.inside h w l r false := by
  intro l r
  let x := splitPair R.outside v w l r true
  let B := splitPair R.inside h w l r
  let e := (R.near.app h).trans (two M N W)
  let a := res (le_inf h v) c
  apply e.injective
  refine (congrArg (two M N W) (R.change W h v x)).trans
    ((triangular_apply (entry m n c) (le_inf h v) _).trans ?_)
  have k := split_second R.outside v l r w
  have p : e (B false) = (l.section₀,0) := split_first R.inside h l r w
  have q : e (B true) = (0,r.section₀) := split_second R.inside h l r w
  refine Eq.trans ?_ (e.map_add (B true) (a • B false)).symm
  rw [e.map_smul,p,q]
  dsimp only [x]
  rw [k]
  refine Prod.ext ?_ ?_
  · exact congrArg (0 + ·) (entry_gen h v m n c)
  change r.section₀ = r.section₀ + a • (0:Γ(N,W))
  rw [smul_zero,add_zero]
end

section
/-! I, §7.5. Diagonal rescaling and elementary shear of binary forms, including degree zero. -/
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)
variable {A B : Type u} [CommRing A] [CommRing B] {d : ℕ}
    {E : Type u} [AddCommGroup E] [Module A E]
    {G : Type u} [AddCommGroup G] [Module B G] {φ : A →+* B}

theorem transfer_diagonal (j : E →ₛₗ[φ] G) (b : Module.Basis Bool A E)
    (t : Module.Basis Bool B G) (x y : B)
    (h : j (b false) = x • t false) (k : j (b true) = y • t true)
    (v : Fin (d+1) → A) :
    homogeneousSubmoduleMapₛₗ j d (write b d v) =
      write t d (fun i => (x^(d-i.val) * y^i.val) * φ (v i)) := by
  apply Subtype.ext
  rw [map_val,h,k,_root_.map_smul,_root_.map_smul,write_val]
  simp only [Algebra.smul_def,form]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul,map_pow,mul_pow,Function.comp_apply]
  ring

theorem write_shear (b t : Module.Basis Bool A E) (z : A)
    (h : b false = t false) (k : b true = t true + z • t false)
    (v : Fin (d+1) → A) :
    write b d v = write t d (AffineParameters.shear z d v) := by
  apply Subtype.ext
  rw [write_val,write_val,h,k,map_add,_root_.map_smul,Algebra.smul_def]
  let g := algebraMap A (SymmetricAlgebra A E)
  have b₀ := form_change g (SymmetricAlgebra.ι A E (t false))
    (SymmetricAlgebra.ι A E (t true)) 1 z v
  rw [map_one,one_mul,mul_comm _ (g z)] at b₀
  exact b₀
end

section
/-! I, §7.5. Twisted binary frames have exactly the same diagonal and triangular laws as the corrected columns. -/
open MonoidalCategory TauCeti EPI.NativeSymmetricLineSheaf
variable {d : ℕ} [P.IsQuasicoherent] (i : V ⟶ W)
    (w : IsAffineOpen W) (v : IsAffineOpen V)

theorem res_form (b : Pair P W) (r : Pair P V) (l : LineFrame M W)
    (t : LineFrame M V) (x y z : Γ(X,V))
    (a : shrink P i (b false) = x • r false)
    (f : shrink P i (b true) = y • r true)
    (k : (l.restrict i).section₀ = z • t.section₀)
    (q : Fin (d+1) → Γ(X,W)) :
    shrink (symPow P d ⊗ M) i (localForm w b l d q) =
      localForm v r t d (fun j => x^(d-j.val) * (y^j.val*z) * res i.le (q j)) := by
  refine (restrict_frame (V:=P) i w v l d (write b d q)).trans ?_
  refine (congrArg (frame P v (l.restrict i) d)
    (transfer_diagonal (shrink P i) b r x y a f q)).trans ?_
  refine (twisted_scale (m:=d) v (l.restrict i) t z k r
    (fun j => x^(d-j.val) * y^j.val * baseMap i (q j))).trans ?_
  apply congrArg (localForm v r t d)
  funext j
  change z * (x^(d-j.val) * y^j.val * res i.le (q j)) = _
  ring

theorem form_shear (b r : Pair P W) (t : LineFrame M W) (z : Γ(X,W))
    (a : b false = r false) (k : b true = r true + z • r false)
    (q : Fin (d+1) → Γ(X,W)) :
    localForm w b t d q = localForm w r t d (AffineParameters.shear z d q) :=
  congrArg (frame P w t d) (write_shear b r z a k q)
end

end
end EPI.FastChain.Overlap
