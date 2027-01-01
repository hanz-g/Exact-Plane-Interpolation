import EPIPaperICommonAddPointContractions

/-! I, §8.1. Use the unpointed node frames unchanged for the two bounds. The marked direction survives the contraction up to a unit. -/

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
/-! I, §8.1. The fixed node models for the unpointed bound supply the required units after adding any point off the nodes. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)
open Pole
variable {n : ℕ} {l d : ℤ}
variable {z : Fin 3 → K} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)} {σ : RatFunc K →+* LaurentSeries K}
    {c : BranchChart F α σ} {a : Γ(J.sheaf,O)} {t : K}
variable {x : X} {A : CompletedNode K M x m} {b : Fin 2} {v : ℕ → ℤ}

theorem unit_end (w : Side F α A b v) (q : x ∉ J.support) :
    ∃ f : Γ(J.sheaf,w.N), IsUnit (A.branch w.hx b (equation J f)) := by
  obtain ⟨f,h⟩ := equation_unit w.n w.hx q
  have e : IsUnit (A.germs w.hx (equation J f)) :=
    h.map (A.e.toRingHom.comp (algebraMap _ (Specialization.formalRing (X.presheaf.stalk x))))
  exact ⟨f,e.map ((EPI.Incidence.Coble.TwistedNode.nodeBranch K b).toRingHom.comp
    (EPI.Incidence.Coble.TwistedNode.nodeCover K A.s.hm).toRingHom)⟩

theorem finite_side [M.IsQuasicoherent] {w : Side F α A b v} {y : K}
    (o : IsAffineOpen O) (q : x ∉ J.support) (h : w.finite y)
    (hn : n ≠ 0) (e : A.s.m = n) :
    ∃ g : BranchChart F α (finiteSeries hn y), g.Tests v ∧ UnitAt J g := by
  subst n
  refine branch_tests o (unit_end w q) w.n w.j w.k w.e w.nonzero (fun r => ?_)
    (CompletedNode.at_finite y h) w.frame.transition
  apply CompletedNode.at_finite
  rw [point_constant]
  exact w.constants r

theorem infinity_side [M.IsQuasicoherent] {w : Side F α A b v}
    (o : IsAffineOpen O) (q : x ∉ J.support) (h : w.infinite)
    (hn : n ≠ 0) (e : A.s.m = n) :
    ∃ g : BranchChart F α (infinitySeries K hn), g.Tests v ∧ UnitAt J g := by
  subst n
  obtain ⟨y,r,h'⟩ := h
  refine branch_tests o (unit_end w q) w.n w.j w.k w.e w.nonzero (fun r => ?_)
    (CompletedNode.at_infinity h' r) w.frame.transition
  apply CompletedNode.at_constant
  rw [point_constant]
  exact w.constants r
end

section
/-! I, §8.1. Contract actual sections of the pointed sheaf. All four weights of the first test work unchanged and only the scalar degree increases. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)
open Pole
variable {n : ℕ} {l d : ℤ}
variable {z : Fin 3 → K} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)} {σ : RatFunc K →+* LaurentSeries K}
    {c : BranchChart F α σ} {a : Γ(J.sheaf,O)} {t : K}
variable {H : Pole.Branches} {E : ℤ}

theorem new_orders [M.IsQuasicoherent] (s : Γ(T,⊤)) (h : equation J a = factor α t)
    (D : FourEnds F α H E) (q : D.x ∉ J.support) (p : D.y ∉ J.support)
    (r : m+1 = n) :
    Extends H (E+1) n (column δ F α a s) := by
  have v (j) : ∃ g : BranchChart F α (finiteSeries (H.pos j) (z j)),
      g.Tests (H.left j) ∧ UnitAt J g := by
    fin_cases j
    · exact finite_side D.aff q D.first.choose_spec _ D.index.1
    · exact finite_side D.aff q D.second.choose_spec _ D.index.2.1
    exact finite_side D.aff p D.third.choose_spec _ D.index.2.2
  obtain ⟨g,hg,zg⟩ := infinity_side D.aff p D.last.choose_spec (H.pos 2) D.index.2.2
  intro i hi
  have w : i < m+1 := hi.trans_eq r.symm
  constructor
  · intro j
    obtain ⟨c,hc,hj⟩ := v j
    simpa only [zero_add] using
      column_regular δ s h hc hj (linear_finite (H.pos j) (z j) t) ⟨i,w⟩
  rw [mul_add,mul_one,add_right_comm,add_comm _ (H.index 2:ℤ)]
  exact column_regular δ s h hg zg (linear_infinity (H.pos 2) t) ⟨i,w⟩
end

section
/-! I, §8.1. Read the pointed section in the original frame after contraction with the linear equation. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)
open Pole
variable {n : ℕ} {l d : ℤ}
variable {z : Fin 3 → K} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)} {σ : RatFunc K →+* LaurentSeries K}
    {c : BranchChart F α σ} {a : Γ(J.sheaf,O)} {t : K}
variable {H : Pole.Branches} {E : ℤ}
variable {D : Frame M U (Fin (m+1))} {D' : Frame T U (Fin (m+1))}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {r : Γ(X,U)ˣ} {u : IsAffineOpen U} {I : X.IdealSheafData}

def move (e : LineFrame J.sheaf U) :
    ((sectionsFunctor U).obj T) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj M :=
  (tensorSections T e).trans ((sectionsFunctor U).mapIso δ).toLinearEquiv

def raised (e : LineFrame J.sheaf U) (D : Frame M U (Fin (m+1))) :
    Frame T U (Fin (m+1)) := D.map (move δ e).symm

theorem raised_read (e : LineFrame J.sheaf U) (s : Γ(T,⊤)) :
    inFrame (raised δ e D) s = D.equivFun (localSection δ s e.section₀) := by
  erw [inFrame,raised,Module.Basis.equivFun_apply,Module.Basis.map_repr]

theorem pointed_mark (e : LineFrame J.sheaf O) (j : U ⟶ O)
    (eq : ∀ r, shrink M j (F r) = reframe D P Q r) (s : Γ(T,⊤)) :
    write P m (fun i => toMark j α (column δ F α e.section₀ s i.val)) =
      write Q m (inFrame (raised δ (e.restrict j) D) s) := by
  have z : (reframe D P Q).equivFun (localSection δ s (e.restrict j).section₀) =
      (fun i : Fin (m+1) => toMark j α (column δ F α e.section₀ s i.val)) := by
    have v := semilinear_coordinates (shrink M j) F (reframe D P Q) eq
      (localSection δ s e.section₀)
    erw [local_restrict] at v
    refine v.trans ?_
    funext i
    rw [column,dite_eq_left i.isLt]
    exact (congrArg (baseMap j)
      (α.apply_symm_apply (F.equivFun (localSection δ s e.section₀) i))).symm
  rw [← z,raised_read,reframe,Module.Basis.equivFun_ofEquivFun]
  exact (write P m).apply_symm_apply _
end

section
/-! I, §8.1. The pointed normalization and the marked comparison follow on the original charts, up to one common unit. -/
variable {T : X.Modules} {J : X.IdealSheafData} {O N W : X.Opens}
    (δ : T ⊗ J.sheaf ≅ M)
open Pole
variable {n : ℕ} {l d : ℤ}
variable {z : Fin 3 → K} {F : Frame M O (Fin (m+1))}
    {α : OpenLine z ≃+* Γ(X,O)} {σ : RatFunc K →+* LaurentSeries K}
    {c : BranchChart F α σ} {a : Γ(J.sheaf,O)} {t : K}
variable {H : Pole.Branches} {E : ℤ}
variable {D : Frame M U (Fin (m+1))} {D' : Frame T U (Fin (m+1))}
    {V : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) V}
    {r : Γ(X,U)ˣ} {u : IsAffineOpen U} {I : X.IdealSheafData}

theorem pointed_expansion [M.IsQuasicoherent]
    (Z : Marked D u I z H E) (q : Z.ends.x ∉ J.support) (p : Z.ends.y ∉ J.support)
    (e : LineFrame J.sheaf Z.O) (g : equation J e.section₀ = factor Z.α t) (h : m+1 = n) :
    OnBranches (raised δ (e.restrict Z.j) D) Z.P Z.Q Z.ψ n H (E+1) :=
  fun s => ⟨column δ Z.F Z.α e.section₀ s,new_orders δ s g Z.ends q p h,
    pointed_mark δ e Z.j Z.changes s⟩

theorem raised_scale (e : LineFrame J.sheaf U)
    (k : ∀ i, contract δ e.section₀ (D' i) = (r:Γ(X,U)) • D i) (s : Γ(T,⊤)) :
    inFrame D' s = (↑(r⁻¹):Γ(X,U)) • inFrame (raised δ e D) s := by
  let f := (↑(r⁻¹):Γ(X,U)) • (move δ e).toLinearMap
  have h (i) : f (D' i) = D i := by
    change (↑(r⁻¹):Γ(X,U)) • contract δ e.section₀ (D' i) = _
    erw [k,smul_smul,Units.inv_mul,one_smul]
  have a := semilinear_coordinates f D' D h (T.presheaf.map U.leTop.op s)
  rw [raised_read]
  refine a.symm.trans ?_
  exact D.equivFun.map_smul _ _

theorem displays_raised (e : LineFrame J.sheaf U)
    (k : ∀ i, contract δ e.section₀ (D' i) = (r:Γ(X,U)) • D i)
    {φ : Polynomial K →+* Γ(X,U)} {c : Γ(X,U)ˣ} {s : Γ(T,⊤)} {p : ℕ → Polynomial K}
    (h : displays (raised δ e D) P Q φ c s p) :
    displays D' P Q φ (r⁻¹*c) s p := by
  unfold displays at *
  rw [raised_scale δ e k,_root_.map_smul,← h,← _root_.map_smul]
  apply congrArg (write P m)
  funext i
  rw [Pi.smul_apply,smul_eq_mul,Units.val_mul,mul_assoc]
end

end
end EPI.FastChain.AddPoint
