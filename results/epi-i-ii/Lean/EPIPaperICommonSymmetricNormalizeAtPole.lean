import EPIPaperICommonSymmetricCanonicalPoleChart

/-! A common fibre frame for all the directions in the first motion -/

namespace EPI.Incidence.Coble.TwoWeights.BinaryFrame
noncomputable section
set_option autoImplicit false
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti EPI.NativeSymmetricLineSheaf EPI.NativeSymmetricLineQuotient
open EPI.NativeSymmetricLineGlobalFilteredDivision
open scoped TensorProduct AlgebraicGeometry
variable {X : Scheme.{u}} {V W T : X.Modules}
variable {U O : X.Opens} {m : ℕ}

open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open TopologicalSpace
open CategoryTheory.Limits
open Branch Scheme.IdealSheafData IsLocalRing
variable {K : Type u} [Field K] [X.Over (Spec (.of K))] {J : X.IdealSheafData}
variable (τ : AtTrace (K:=K) J K) (h : τ.g (closedPoint (PowerSeries K)) ∈ U)
attribute [local instance] openAlgebra
variable {M : InvertibleSheaf X} {i : 𝟙_ X.Modules ⟶ V} {q : V ⟶ M.obj} {z : i ≫ q = 0}
variable (d : (ShortComplex.mk _ _ z).ShortExact)

section
/-! A common choice of sign for the initial direction on each affine neighborhood -/
include d in
theorem signed_pair (g : IsAffineOpen U) (e : LineFrame M.obj U)
    (s : Γ(V,U)) (k : q.app U s = e.section₀) :
    ∃ c : Pair V U, i.app U (1 : Γ(X,U)) = -c false ∧ c true = s := by
  let a := (unitFrame U).rescaled (isUnit_one (M:=Γ(X,U))).neg
  obtain ⟨c,y,w⟩ := adapted d g a e s k
  refine ⟨c,?_,w⟩
  have u : a.section₀ = -(1 : Γ(X,U)) := neg_one_smul _ _
  rw [← y.includes,u]
  erw [map_neg,neg_neg]

include d in
theorem signed_exists (g : IsAffineOpen U) (e : LineFrame M.obj U) :
    ∃ b : Pair V U, i.app U (1 : Γ(X,U)) = -b false ∧ q.app U (b true) = e.section₀ := by
  obtain ⟨x,t⟩ := (shortExact_map_sectionsFunctor d g).moduleCat_surjective_g e.section₀
  obtain ⟨b,w,r⟩ := signed_pair d g e x t
  exact ⟨b,w,r.symm ▸ t⟩

theorem included_smaller (b : Pair V U) (w : i.app U (1 : Γ(X,U)) = -b false)
    (f : O ⟶ U) : i.app O (1 : Γ(X,O)) = -(shrink V f (b false)) := by
  have e : (𝟙_ X.Modules).presheaf.map f.op (1 : Γ(X,U)) = (1 : Γ(X,O)) :=
    map_one (baseMap f)
  refine (congrArg (i.app O) e.symm).trans ((i.naturality_apply f _).trans ?_)
  rw [w]
  exact map_neg (shrink V f) _
end

section
/-! Renormalizing the second basis vector by a local unit of residue one -/
theorem same_scaled (b : Pair V U) (f : O ⟶ U) (c : Pair V O)
    (p : τ.g (closedPoint (PowerSeries K)) ∈ O) (a : Γ(X,O))
    (t : PowerSeries.constantCoeff (τ.read p a) = 1)
    (y : c false = shrink V f (b false))
    (v : c true = a • shrink V f (b true)) :
    SameAtPole τ b p c f := by
  intro k j
  cases k
  · rw [y,sub_self,map_zero,Finsupp.zero_apply,map_zero,map_zero]
  have w : shrink V f (b true) - c true = (1 - a) • shrink V f (b true) := by
    rw [v,sub_smul,one_smul]
  rw [w,_root_.map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,map_mul,map_sub,map_one,
    map_sub,map_one,t,sub_self,zero_mul]

include d in
theorem signed_on_chart (b : Pair V U) (e : LineFrame M.obj U)
    (w : i.app U (1 : Γ(X,U)) = -b false) (v : q.app U (b true) = e.section₀)
    (f : O ⟶ U) (g : IsAffineOpen O) (a : Γ(X,O)) (s : IsUnit a) :
    ∃ c : Pair V O, i.app O (1 : Γ(X,O)) = -c false ∧
      c false = shrink V f (b false) ∧ c true = a • shrink V f (b true) := by
  have k : q.app O (a • shrink V f (b true)) = ((e.restrict f).rescaled s).section₀ := by
    refine (q.app_smul _ _).trans ?_
    exact congrArg (fun r => a • r) ((q.naturality_apply f (b true)).trans
      (congrArg (M.obj.presheaf.map f.op) v))
  obtain ⟨c,r,t⟩ := signed_pair d g _ _ k
  exact ⟨c,r,neg_injective (r.symm.trans (included_smaller b w f)),t⟩
end

section
/-! The local form of the first motion follows just from its two fibre coordinates -/
include h d in
theorem first_coordinates (b : Pair V U) (g : IsAffineOpen U) (e : LineFrame M.obj U)
    (w : i.app U (1 : Γ(X,U)) = -b false) (v : q.app U (b true) = e.section₀)
    (x : (sectionsFunctor U).obj V) (y : K)
    (n : PowerSeries.constantCoeff (τ.read h (b.repr x false)) = -y)
    (m : PowerSeries.constantCoeff (τ.read h (b.repr x true)) = 1) :
    ∃ (O : X.Opens) (f : O ⟶ U) (_ : IsAffineOpen O) (p : τ.g (closedPoint (PowerSeries K)) ∈ O)
      (c : Pair V O) (r : Γ(X,O)), SameAtPole τ b p c f ∧
      PowerSeries.constantCoeff (τ.read p r) = y ∧ i.app O (1 : Γ(X,O)) = -c false ∧
      shrink V f x = c true - r • c false := by
  let a := b.repr x true
  let r := b.repr x false
  let O := X.basicOpen a
  let f : O ⟶ U := homOfLE (X.basicOpen_le a)
  have p := on_basic_of_residue τ h a (m.symm ▸ one_ne_zero)
  have u : IsUnit (baseMap f a) := X.toRingedSpace.isUnit_res_basicOpen a
  have k (z : Γ(X,U)) : τ.read p (baseMap f z) = τ.read h z := τ.shrink p (X.basicOpen_le a) h z
  obtain ⟨c,w',l,t⟩ := signed_on_chart d b e w v f (g.basicOpen _) _ u
  refine ⟨O,f,g.basicOpen _,p,c,-baseMap f r,
    same_scaled τ b f c p _ ((congrArg PowerSeries.constantCoeff (k a)).trans m) l t,?_,w',?_⟩
  · rw [map_neg,k,map_neg,show PowerSeries.constantCoeff (τ.read h r) = -y from n,neg_neg]
  conv_lhs => rw [pair_split b x]
  rw [map_add,map_smulₛₗ,map_smulₛₗ,t,l,neg_smul,sub_neg_eq_add,add_comm]
end

section
/-! The first motion retains the very same canonical pole section on the smaller chart -/
theorem pole_on_subopen (k : 𝟙_ X.Modules ⟶ T) (e : LineFrame T U)
    (u : Γ(X,U)) (v : k.app U (1 : Γ(X,U)) = u • e.section₀) (f : O ⟶ U) :
    k.app O (1 : Γ(X,O)) = baseMap f u • (e.restrict f).section₀ := by
  have b : (𝟙_ X.Modules).presheaf.map f.op (1 : Γ(X,U)) = (1 : Γ(X,O)) :=
    map_one (baseMap f)
  refine (congrArg (k.app O) b.symm).trans ((k.naturality_apply f _).trans ?_)
  rw [v,Scheme.Modules.map_smul]
  rfl

include h d in
theorem first_at_pole (b : Pair V U) (g : IsAffineOpen U) (e : LineFrame M.obj U)
    (w : i.app U (1 : Γ(X,U)) = -b false) (v : q.app U (b true) = e.section₀)
    (t : LineFrame T U) (u : Γ(X,U)) (l : τ.read h u = PowerSeries.X)
    (k : 𝟙_ X.Modules ⟶ T) (s : k.app U (1 : Γ(X,U)) = u • t.section₀)
    (j : T ⟶ V) (y : K)
    (n : PowerSeries.constantCoeff (τ.read h (b.repr (j.app U t.section₀) false)) = -y)
    (m : PowerSeries.constantCoeff (τ.read h (b.repr (j.app U t.section₀) true)) = 1) :
    ∃ (O : X.Opens) (f : O ⟶ U) (_ : IsAffineOpen O) (p : τ.g (closedPoint (PowerSeries K)) ∈ O)
      (c : Pair V O) (_ : LineFrame M.obj O) (u r : Γ(X,O)),
      SameAtPole τ b p c f ∧ τ.read p u = PowerSeries.X ∧
      PowerSeries.constantCoeff (τ.read p r) = y ∧ i.app O (1 : Γ(X,O)) = -c false ∧
      k.app O (1 : Γ(X,O)) = u • (t.restrict f).section₀ ∧
      j.app O (t.restrict f).section₀ = c true - r • c false := by
  obtain ⟨O,f,a,p,c,r,l₀,r₀,i₀,z₀⟩ := first_coordinates τ h d b g e w v _ y n m
  refine ⟨O,f,a,p,c,e.restrict f,baseMap f u,r,l₀,?_,r₀,i₀,pole_on_subopen k t u s f,
    (j.naturality_apply f _).trans z₀⟩
  exact (τ.shrink p (leOfHom f) h u).trans l
end

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
