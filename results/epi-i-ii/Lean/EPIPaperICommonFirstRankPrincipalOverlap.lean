import EPIPaperICommonFirstRankLocalGenerators

/-! I, §7.1. Read the regular frames on a principal overlap by affine base change. Check only the functions X and constants and the transition on the open basis. -/

namespace EPI.FastChain.FirstRank
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §7.1. Extend each actual power-series branch across a principal localization. Only the coordinate and constants need to be compared. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}

theorem punctured_branch (n : IsAffineOpen N) (k : W ⟶ N) (e : W = X.basicOpen p)
    (h : ρ p ≠ 0) :
    ∃ γ : Γ(X,W) →+* LaurentSeries K, ∀ f, γ (baseMap k f) = seriesIn K (ρ f) := by
  let : Algebra Γ(X,N) Γ(X,W) := (baseMap k).toAlgebra
  let : IsLocalization.Away p Γ(X,W) := n.isLocalization_of_eq_basicOpen p k e
  have u : IsUnit (((seriesIn K).comp ρ) p) :=
    isUnit_iff_ne_zero.mpr (fun q => h (seriesIn_injective K
      (q.trans (map_zero (seriesIn K)).symm)))
  exact ⟨IsLocalization.Away.lift p u,fun r => IsLocalization.Away.lift_eq p u r⟩

theorem on_coordinate (j : W ⟶ O) {γ : Γ(X,W) →+* LaurentSeries K}
    (constants : ∀ c : K, γ (toMark j α (algebraMap (Polynomial K) (OpenLine z)
      (Polynomial.C c))) = σ (rat (Polynomial.C c)))
    (x : γ (toMark j α (algebraMap (Polynomial K) (OpenLine z) Polynomial.X)) =
      σ (rat Polynomial.X)) :
    ∀ f, γ (toMark j α (algebraMap (Polynomial K) (OpenLine z) f)) = σ (rat f) := by
  have t : γ.comp (coordinate (toMark j α)) =
      σ.comp (algebraMap (Polynomial K) (RatFunc K)) :=
    Polynomial.ringHom_ext constants x
  exact DFunLike.congr_fun t
end

section
/-! I, §7.1. Restrict the power-series functional of a regular generator by affine base change. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}

theorem restrict_laurent [M.IsQuasicoherent] (k : W ⟶ N)
    (n : IsAffineOpen N) (w : IsAffineOpen W)
    {γ : Γ(X,W) →+* LaurentSeries K} (r : ∀ f, γ (baseMap k f) = seriesIn K (ρ f))
    (v : ((sectionsFunctor N).obj M) →ₛₗ[ρ] PowerSeries K) :
    ∃ u : ((sectionsFunctor W).obj M) →ₛₗ[γ] LaurentSeries K,
      ∀ t : Γ(M,N), u (shrink M k t) = seriesIn K (v t) := by
  let : Algebra Γ(X,N) Γ(X,W) := (baseMap k).toAlgebra
  let : Module Γ(X,N) Γ(M,W) := Module.compHom _ (baseMap k)
  have : IsScalarTower Γ(X,N) Γ(X,W) Γ(M,W) := .of_algebraMap_smul fun _ _ => rfl
  have e := M.isBaseChange_sectionsRestrictionLinearMap n w k.le (fun _ => rfl)
  let : Module Γ(X,W) (LaurentSeries K) := Module.compHom _ γ
  let : Module Γ(X,N) (LaurentSeries K) := Module.compHom _ (baseMap k)
  have : IsScalarTower Γ(X,N) Γ(X,W) (LaurentSeries K) := .of_algebraMap_smul fun _ _ => rfl
  let f : Γ(M,N) →ₗ[Γ(X,N)] LaurentSeries K :=
    { toFun := fun t => seriesIn K (v t)
      map_add' := fun a b => by erw [map_add,map_add]
      map_smul' := fun a b => by
        change seriesIn K (v (a • b)) = γ (baseMap k a) * seriesIn K (v b)
        erw [map_smulₛₗ,smul_eq_mul,map_mul,r] }
  exact ⟨{ toFun := e.lift f
           map_add' := map_add _
           map_smul' := _root_.map_smul _ }, e.lift_eq f⟩
end

section
/-! I, §7.1. A single regular generator reads the expected coefficient by testing the punctured basis, even after multiplication by local equations. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal {S : Type u} [CommRing S] {A : Type u} [AddCommGroup A] [Module S A]
    {γ : S →+* LaurentSeries K} (u : A →ₛₗ[γ] LaurentSeries K)
    (b : Module.Basis ι S A) (i : ι) (l : ℤ)
    (h : ∀ r, u (b r) = if r = i then seriesIn K PowerSeries.X ^ l else 0) (t : A) :
    u t = seriesIn K PowerSeries.X ^ l * γ (b.equivFun t i) := by
  have e := congrArg u (b.sum_equivFun t)
  rw [← e,map_sum]
  simp only [map_smulₛₗ,smul_eq_mul,h,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  exact mul_comm _ _

theorem cleared_value {S : Type u} [CommRing S] {A : Type u} [AddCommGroup A] [Module S A]
    {γ : S →+* LaurentSeries K} (u : A →ₛₗ[γ] LaurentSeries K)
    (y : A) {a : S} (ha : γ a ≠ 0) (t : A) (h : t = a • y) (l : LaurentSeries K)
    (q : u t = γ a * l) : u y = l := by
  rw [h,map_smulₛₗ,smul_eq_mul] at q
  exact mul_left_cancel₀ ha q
end

section
/-! I, §7.1. After clearing the open basis near a node, test the actual regular functionals and deduce all section inequalities. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}

def Transition (j : W ⟶ O) (k : W ⟶ N) (F : Frame M O (Fin (m+1)))
    (ρ : Γ(X,N) →+* PowerSeries K) (l : ℕ → ℤ) : Prop :=
  ∀ i : Fin (m+1), ∃ v : ((sectionsFunctor N).obj M) →ₛₗ[ρ] PowerSeries K,
    ∀ r, ∃ (a : Γ(X,N)) (t : Γ(M,N)), ρ a ≠ 0 ∧
      shrink M k t = baseMap k a • shrink M j (F r) ∧
      seriesIn K (v t) =
        seriesIn K (ρ a) * (if r = i then seriesIn K PowerSeries.X ^ l i.val else 0)

theorem Transition.tests [M.IsQuasicoherent] {c : BranchChart F α σ} {l : ℕ → ℤ}
    {η : Γ(X,c.N) →+* PowerSeries K}
    (h : Transition c.j c.k F η l) (n : IsAffineOpen c.N) (w : IsAffineOpen c.W)
    (e : ∀ f, c.γ (baseMap c.k f) = seriesIn K (η f)) :
    c.Tests l := by
  refine ⟨Set.univ,Submodule.span_univ,?_⟩
  intro x _ i
  obtain ⟨v,hv⟩ := h i
  obtain ⟨u,r⟩ := restrict_laurent c.k n w e v
  have z (j) : u (c.basis j) =
      if j = i then seriesIn K PowerSeries.X ^ l i.val else 0 := by
    obtain ⟨a,t,p,q,s⟩ := hv j
    have ha : c.γ (baseMap c.k a) ≠ 0 := by
      rw [e]
      exact fun y => p (seriesIn_injective K (y.trans (map_zero _).symm))
    rw [c.restrict] at q
    apply cleared_value u _ ha _ q
    rw [r,e]
    exact s
  refine ⟨v x,?_⟩
  exact (r x).symm.trans (diagonal u c.basis i _ z (shrink M c.k x))
end

section
/-! I, §7.1. A principal overlap needs only fractions for X and constants and the transition of the basis in regular frames. -/
open Pole
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap shrink semilinear_coordinates)
variable {z : Fin 3 → K} {O N W : X.Opens}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {D : Frame M U (Fin (m+1))} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)}
variable {σ : RatFunc K →+* LaurentSeries K}
variable {p : Γ(X,N)} {ρ : Γ(X,N) →+* PowerSeries K}

def FractionAt (k : W ⟶ N) (ρ : Γ(X,N) →+* PowerSeries K)
    (x : Γ(X,W)) (y : LaurentSeries K) : Prop :=
  ∃ a f, ρ a ≠ 0 ∧ baseMap k a * x = baseMap k f ∧ seriesIn K (ρ a) * y = seriesIn K (ρ f)

theorem FractionAt.value {k : W ⟶ N} {x : Γ(X,W)} {y : LaurentSeries K}
    (h : FractionAt k ρ x y)
    {γ : Γ(X,W) →+* LaurentSeries K} (r : ∀ f, γ (baseMap k f) = seriesIn K (ρ f)) :
    γ x = y := by
  obtain ⟨a,f,z,e,t⟩ := h
  have u := congrArg γ e
  rw [map_mul,r,r,← t] at u
  exact mul_left_cancel₀ (fun q => z (seriesIn_injective K (q.trans (map_zero _).symm))) u

theorem principal_tests [M.IsQuasicoherent] {l : ℕ → ℤ}
    (o : IsAffineOpen O) (n : IsAffineOpen N) (j : W ⟶ O) (k : W ⟶ N)
    (e : W = X.basicOpen p) (h : ρ p ≠ 0)
    (a : ∀ t : K, FractionAt k ρ (coordinate (toMark j α) (Polynomial.C t))
        (σ (rat (Polynomial.C t))))
    (b : FractionAt k ρ (coordinate (toMark j α) Polynomial.X) (σ (rat Polynomial.X)))
    (f : Transition j k F ρ l) :
    ∃ c : BranchChart F α σ, c.Tests l := by
  obtain ⟨γ,r⟩ := punctured_branch n k e h
  have w : IsAffineOpen W := e.symm ▸ n.basicOpen p
  obtain ⟨B,v⟩ := frame_subopen j o w F
  have q := on_coordinate (σ:=σ) (α:=α) (γ:=γ) j (fun t => (a t).value r) (b.value r)
  let c : BranchChart F α σ :=
    ⟨N,W,j,k,γ,q,fun t => ⟨ρ t,(r t).symm⟩,B,v⟩
  exact ⟨c,Transition.tests (c:=c) f n w r⟩
end

end
end EPI.FastChain.FirstRank
