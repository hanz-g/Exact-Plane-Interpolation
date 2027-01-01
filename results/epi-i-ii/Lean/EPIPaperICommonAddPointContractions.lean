import EPIPaperICommonSecondRankPointedUpper
import EPIPaperICommonLineCoverAdditionalLine

/-! I, §8.1. Cut the pointed sheaf by local equations of the point. Cross multiplication on overlaps and cancellation of the unit near each node give precisely one extra coarse power at infinity. -/

namespace EPI.FastChain.AddPoint
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag nested)
open FirstRank SecondRank LineCover EPI.Moment
open MonoidalCategory
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {U : X.Opens}
  {M : X.Modules} {m : ℕ} {w : ℕ → ℕ}
attribute [local instance] openAlgebra

section
/-! I, §8.1. Contract the pointed sheaf with a local equation of the point. This works even where neither of the chosen equations is invertible. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)

def contract (a : Γ(J.sheaf,U)) (v : Γ(T,U)) : Γ(M,U) :=
  δ.hom.app U (tmulRight T a v)

def equation (J : X.IdealSheafData) (a : Γ(J.sheaf,U)) : Γ(X,U) :=
  J.sheafι.app U a

theorem contract_restrict (j : W ⟶ U) (a : Γ(J.sheaf,U)) (v : Γ(T,U)) :
    shrink M j (contract δ a v) = contract δ (shrink J.sheaf j a) (shrink T j v) := by
  unfold contract
  change M.presheaf.map j.op _ = _
  rw [← Hom.naturality_apply]
  exact congrArg (δ.hom.app W) (map_tmulRight T j _ _)

theorem contract_smul (f : Γ(X,U)) (a : Γ(J.sheaf,U)) (v : Γ(T,U)) :
    contract δ (f • a) v = f • contract δ a v := by
  unfold contract
  erw [tmulRight_smul T (L:=J.sheaf) (U:=U),Hom.app_smul]

theorem contract_swap (a b : Γ(J.sheaf,U)) (v : Γ(T,U)) :
    equation J a • contract δ b v = equation J b • contract δ a v := by
  rw [← contract_smul,← contract_smul]
  have h : equation J a • b = equation J b • a := by
    apply J.sheafι_app_injective U
    erw [Hom.app_smul,Hom.app_smul]
    exact mul_comm (equation J a) (equation J b)
  rw [h]
end

section
/-! I, §8.1. Compare the two contractions on an overlap by cross multiplication inside the original coherent sheaf. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)

theorem equation_restrict (j : W ⟶ U) (a : Γ(J.sheaf,U)) :
    equation J (shrink J.sheaf j a) = baseMap j (equation J a) :=
  Hom.naturality_apply J.sheafι j a

def localSection (s : Γ(T,⊤)) (a : Γ(J.sheaf,U)) : Γ(M,U) :=
  contract δ a (T.presheaf.map U.leTop.op s)

theorem local_restrict (s : Γ(T,⊤)) (j : W ⟶ U) (a : Γ(J.sheaf,U)) :
    shrink M j (localSection δ s a) = localSection δ s (shrink J.sheaf j a) := by
  rw [localSection,contract_restrict]
  exact congrArg (contract δ (shrink J.sheaf j a)) (nested T s U.leTop j W.leTop)

theorem on_overlap (s : Γ(T,⊤)) (j : W ⟶ O) (k : W ⟶ N)
    (a : Γ(J.sheaf,O)) (b : Γ(J.sheaf,N)) :
    baseMap k (equation J b) • shrink M j (localSection δ s a) =
      baseMap j (equation J a) • shrink M k (localSection δ s b) := by
  erw [local_restrict,local_restrict,← equation_restrict,← equation_restrict]
  exact contract_swap δ _ _ _

theorem contract_bijective (e : LineFrame J.sheaf U) :
    Function.Bijective (contract δ e.section₀) :=
  ((sectionsFunctor U).mapIso δ).toLinearEquiv.bijective.comp (tensorSections T e).bijective
end

section
/-! I, §8.1. The local equation can be chosen invertible at either node. Detection on the marked open persists after the twist. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)

theorem equation_unit (n : IsAffineOpen N) {x : X} (h : x ∈ N)
    (q : x ∉ J.support) :
    ∃ a : Γ(J.sheaf,N), IsUnit (X.presheaf.germ N x h (equation J a)) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U:=⟨N,n⟩) h,Scheme.mem_zeroLocus_iff] at q
  push Not at q
  obtain ⟨f,hf,v⟩ := q
  have t : f ∈ J.sections N := (J.sections_eq_ideal ⟨N,n⟩).symm ▸ hf
  refine ⟨J.sectionMk f t,?_⟩
  rw [equation,J.sheafι_app_sectionMk]
  exact (X.mem_basicOpen f x h).mp v

include δ in
theorem dense (d : J.IsEffectiveCartier) (h : Specialization.DenseDetection M U) :
    Specialization.DenseDetection T U := by
  intro V s t q
  apply TopCat.Presheaf.IsSheaf.section_ext T.isSheaf
  intro x hx
  obtain ⟨B,_,y,k,⟨l⟩⟩ := line_affine d.toInvertibleSheaf hx
  rw [d.toInvertibleSheaf_obj] at l
  refine ⟨B,k,y,?_⟩
  apply (contract_bijective δ l).injective
  apply h B
  let j : U ⊓ B ⟶ B := homOfLE inf_le_right
  let i : U ⊓ B ⟶ U ⊓ V := homOfLE (inf_le_inf_left U k)
  have v : shrink T j (T.presheaf.map (homOfLE k).op s) =
      shrink T j (T.presheaf.map (homOfLE k).op t) := by
    let g : U ⊓ V ⟶ V := homOfLE inf_le_right
    exact (nested T s (homOfLE k) j (i ≫ g)).trans ((nested T s g i (i ≫ g)).symm.trans
      ((congrArg (T.presheaf.map i.op) q).trans ((nested T t g i (i ≫ g)).trans
        (nested T t (homOfLE k) j (i ≫ g)).symm)))
  exact (contract_restrict δ j _ _).trans ((congrArg (contract δ (shrink J.sheaf j l.section₀)) v).trans
    (contract_restrict δ j _ _).symm)
end

section
/-! I, §8.1. The extra linear factor costs zero powers at the first three ends and one coarse power at infinity. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)
open Pole
variable {n : ℕ} {l d : ℤ}

theorem upstairs_product {f g : LaurentSeries K} (h : Upstairs l f) (v : Upstairs d g) :
    Upstairs (d+l) (g*f) := by
  have x : seriesIn K PowerSeries.X ≠ 0 :=
    fun e => PowerSeries.X_ne_zero (seriesIn_injective K (e.trans (map_zero _).symm))
  rw [Upstairs,zpow_add₀ x,mul_mul_mul_comm]
  exact mul_mem v h

theorem upstairs_cancel {f : LaurentSeries K} {a : PowerSeries K} (u : IsUnit a)
    (h : Upstairs l (seriesIn K a * f)) : Upstairs l f := by
  obtain ⟨c,r⟩ := u.exists_left_inv
  have g := mul_mem (show seriesIn K c ∈ (seriesIn K).range from ⟨c,rfl⟩) h
  rw [mul_left_comm,← mul_assoc (seriesIn K c),← map_mul,r,map_one,one_mul] at g
  exact g

theorem linear_finite (hn : n ≠ 0) (a t : K) :
    Upstairs 0 (finiteSeries hn a (rat (Polynomial.X - Polynomial.C t))) := by
  rw [Upstairs,zpow_zero,one_mul,finite_polynomial]
  exact ⟨_,rfl⟩

theorem linear_infinity (hn : n ≠ 0) (t : K) :
    Upstairs (n:ℤ) (infinitySeries K hn (rat (Polynomial.X - Polynomial.C t))) := by
  let p := Polynomial.X - Polynomial.C t
  refine ⟨finiteMap hn (0:K) p.reverse,?_⟩
  have w := reverse_chart (infinity_chart hn K) p
  rw [origin_param,map_pow,show p.natDegree = 1 from Polynomial.natDegree_X_sub_C t,pow_one] at w
  rw [zpow_natCast]
  exact w.symm
end

section
/-! I, §8.1. Compute the Laurent coefficient on the four-punctured line by contraction with the linear equation of the point. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)
open Pole
variable {n : ℕ} {l d : ℤ}
variable {z : Fin 3 → K} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)} {σ : RatFunc K →+* LaurentSeries K}
    {c : BranchChart F α σ} {a : Γ(J.sheaf,O)} {t : K}

def factor (α : OpenLine z ≃+* Γ(X,O)) (t : K) : Γ(X,O) :=
  α (algebraMap (Polynomial K) (OpenLine z) (Polynomial.X - Polynomial.C t))

def column (F : Frame M O (Fin (m+1))) (α : OpenLine z ≃+* Γ(X,O))
    (a : Γ(J.sheaf,O)) (s : Γ(T,⊤)) (i : ℕ) : OpenLine z :=
  if h : i < m+1 then α.symm (F.equivFun (localSection δ s a) ⟨i,h⟩) else 0

theorem read_column (s : Γ(T,⊤)) (c : BranchChart F α σ) (a : Γ(J.sheaf,O))
    (i : Fin (m+1)) :
    c.γ (c.basis.equivFun (shrink M c.j (localSection δ s a)) i) =
      σ (rational z (column δ F α a s i.val)) := by
  rw [← c.compare,column,dite_eq_left i.isLt,α.apply_symm_apply]
  exact congrArg c.γ (congrFun (semilinear_coordinates (shrink M c.j) F c.basis
    c.restrict (localSection δ s a)) i)

theorem compare_column (s : Γ(T,⊤)) (c : BranchChart F α σ)
    (e : equation J a = factor α t) (b : Γ(J.sheaf,c.N)) (i : Fin (m+1)) :
    c.γ (baseMap c.k (equation J b)) * σ (rational z (column δ F α a s i.val)) =
      σ (rat (Polynomial.X - Polynomial.C t)) * c.read (localSection δ s b) i := by
  have v := congrArg c.basis.equivFun (on_overlap δ s c.j c.k a b)
  rw [_root_.map_smul,_root_.map_smul] at v
  have q := congrArg c.γ (congrFun v i)
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_mul,e,factor,
    c.compatible,read_column] at q
  exact q
end

section
/-! I, §8.1. Cancel the nodal unit in the two local contractions. The degree increment is exactly the exponent of the linear factor. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)
open Pole
variable {n : ℕ} {l d : ℤ}
variable {z : Fin 3 → K} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)} {σ : RatFunc K →+* LaurentSeries K}
    {c : BranchChart F α σ} {a : Γ(J.sheaf,O)} {t : K}

def UnitAt (J : X.IdealSheafData) (c : BranchChart F α σ) :=
  ∃ (b : Γ(J.sheaf,c.N)) (u : PowerSeries K), IsUnit u ∧
    c.γ (baseMap c.k (equation J b)) = seriesIn K u

theorem column_regular {v : ℕ → ℤ} (s : Γ(T,⊤))
    (e : equation J a = factor α t)
    (h : c.Tests v) (q : UnitAt J c)
    (f : Upstairs d (σ (rat (Polynomial.X - Polynomial.C t)))) (i : Fin (m+1)) :
    Upstairs (d+v i.val) (σ (rational z (column δ F α a s i.val))) := by
  obtain ⟨b,u,hu,y⟩ := q
  apply upstairs_cancel hu
  rw [← y,compare_column δ s c e b i]
  exact upstairs_product (h.section _ _) f

theorem branch_tests [M.IsQuasicoherent] {p : Γ(X,N)} {v : ℕ → ℤ}
    {ρ : Γ(X,N) →+* PowerSeries K}
    (o : IsAffineOpen O) (q : ∃ b : Γ(J.sheaf,N), IsUnit (ρ (equation J b)))
    (n : IsAffineOpen N) (j : W ⟶ O) (k : W ⟶ N)
    (e : W = X.basicOpen p) (h : ρ p ≠ 0)
    (sc : ∀ t : K, FractionAt k ρ (coordinate (toMark j α) (Polynomial.C t))
        (σ (rat (Polynomial.C t))))
    (x : FractionAt k ρ (coordinate (toMark j α) Polynomial.X) (σ (rat Polynomial.X)))
    (f : Transition j k F ρ v) :
    ∃ g : BranchChart F α σ, g.Tests v ∧ UnitAt J g := by
  obtain ⟨γ,r⟩ := punctured_branch n k e h
  have w : IsAffineOpen W := e.symm ▸ n.basicOpen p
  obtain ⟨B,u⟩ := frame_subopen j o w F
  have a := on_coordinate (σ:=σ) (α:=α) (γ:=γ) j (fun t => (sc t).value r) (x.value r)
  let g : BranchChart F α σ :=
    ⟨N,W,j,k,γ,a,fun t => ⟨ρ t,(r t).symm⟩,B,u⟩
  obtain ⟨b,t⟩ := q
  exact ⟨g,Transition.tests (c:=g) f n w r,b,_,t,r _⟩
end

end
end EPI.FastChain.AddPoint
