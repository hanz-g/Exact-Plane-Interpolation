import EPIPaperICommonSymmetricThreePMotion
import EPIPaperICommonSymmetricLast
import EPIPaperICommonGermAlgebra

/-! I §6. From the actual moving quotient to the fixed filtered row -/

/-! Evaluation at the moving zero is homogeneous substitution -/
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

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra

theorem projected_form (q : V ⟶ M.obj) (e : LineFrame M.obj U)
    (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    topRead h e l ((project q m L.obj).app ⊤ s) =
      form (.id _) (e.synthesis.symm (q.app U (b false)))
        (e.synthesis.symm (q.app U (b true))) (coords h b l s) := by
  unfold topRead
  rw [project_at h b l s,LinearEquiv.symm_apply_apply,ModuleCat.symmetricPower.coe_map_apply_eq_mapₛₗ]
  have r := map_val ((sectionsFunctor U).map q).hom b (coords h b l s)
  change SymmetricAlgebra.mapₛₗ ((sectionsFunctor U).map q).hom _ = _ at r
  rw [r]
  simp only [evalFrame,form,map_sum,map_mul,map_pow,AlgHom.commutes,
    RingHom.id_apply,Algebra.algebraMap_self_apply]
  rfl

theorem read_projected_form (q : V ⟶ M.obj) (e : LineFrame M.obj U)
    (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    τ.read hQ (topRead h e l ((project q m L.obj).app ⊤ s)) =
      form (τ.read hQ) (τ.read hQ (e.synthesis.symm (q.app U (b false))))
        (τ.read hQ (e.synthesis.symm (q.app U (b true)))) (coords h b l s) := by
  rw [projected_form h b l q e s,form_push]
  rfl

theorem scale_form {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (a x y : B) (v : Fin (m+1) → A) :
    form φ (a*x) (a*y) v = a^m * form φ x y v := by
  simp only [form,Finset.mul_sum,mul_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have w : a^i.val * a^(m-i.val) = a^m := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.isLt)]
  rw [← w]
  ring

theorem native_read_quotient (q : V ⟶ M.obj) (e : LineFrame M.obj U)
    (r : Γ(X,U)) (t : K) (a : PowerSeries K)
    (x : τ.read hQ (e.synthesis.symm (q.app U (b false))) = a*PowerSeries.X)
    (y : τ.read hQ (e.synthesis.symm (q.app U (b true))) =
      a*(PowerSeries.X * τ.read hQ r + PowerSeries.C t))
    (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    τ.read hQ (topRead h e l ((project q m L.obj).app ⊤ s)) =
      a^m * Binary.read (τ.read hQ r) m t (actualNativeFormalBinary τ hQ h b l m s) := by
  rw [read_projected_form τ hQ h b l q e s,x,y,scale_form,native_read]

variable (ω : (sectionsFunctor U).obj V →ₗ[Γ(X,U)] (sectionsFunctor U).obj V →ₗ[Γ(X,U)] Γ(X,U))
  (alt : ∀ v, ω v v = 0)

omit [V.IsQuasicoherent] in
def movingVector (u₀ r t : Γ(X,U)) : (sectionsFunctor U).obj V :=
  u₀ • (b true - r • b false) - t • b false

omit [V.IsQuasicoherent] in
include alt in
theorem determinant_moving (u₀ r t : Γ(X,U)) :
    ω (b false) (movingVector b u₀ r t) = ω (b false) (b true)*u₀ ∧
    ω (b true) (movingVector b u₀ r t) = ω (b false) (b true)*(u₀*r + t) := by
  have d := alt (b false + b true)
  rw [map_add ω,LinearMap.add_apply,map_add,map_add,alt,alt,zero_add,add_zero] at d
  have k : ω (b true) (b false) = -ω (b false) (b true) := neg_eq_of_add_eq_zero_right d |>.symm
  simp only [movingVector,map_sub,_root_.map_smul,smul_eq_mul,alt,k]
  constructor <;> ring

include alt in
theorem native_wedge (q : V ⟶ M.obj) (e : LineFrame M.obj U)
    (u₀ r : Γ(X,U)) (t : K) (x : τ.read hQ u₀ = PowerSeries.X)
    (w : ∀ v, e.synthesis.symm (q.app U v) =
      ω v (movingVector b u₀ r (algebraMap K Γ(X,U) t)))
    (s : Γ(symPow V m ⊗ L.obj,⊤)) :
    τ.read hQ (topRead h e l ((project q m L.obj).app ⊤ s)) =
      (τ.read hQ (ω (b false) (b true)))^m *
        Binary.read (τ.read hQ r) m t (actualNativeFormalBinary τ hQ h b l m s) := by
  obtain ⟨f,g⟩ := determinant_moving b ω alt u₀ r (algebraMap K Γ(X,U) t)
  apply native_read_quotient
  · erw [w (b false),f,map_mul,x]
  · erw [w (b true),g,map_mul,map_add,map_mul,τ.constant,x]
    rfl

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame

/-! Compare extension representatives and transport to the reference line -/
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

variable {D M L : InvertibleSheaf X} {j : D.obj ⟶ V} {q : V ⟶ M.obj} {z : j ≫ q = 0}

variable [V.IsQuasicoherent]

open Branch EPI.MovingZero
open scoped Polynomial
variable {K : Type u} [Field K] [X.Over (Spec (.of K))]
variable {I I₀ : X.IdealSheafData} {u₀ : ℕ → ℕ}
variable (τ : AtTrace (K:=K) I₀ K)
  (hQ : τ.g (IsLocalRing.closedPoint (PowerSeries K)) ∈ U)
  (h : IsAffineOpen U) (b : Pair V U) (l : LineFrame L.obj U)
attribute [local instance] openAlgebra
open EPI.Mixed Module
variable {D₀ M₀ : InvertibleSheaf X} {j₀ : D₀.obj ⟶ V} {q₀ : V ⟶ M₀.obj}
  {z₀ : j₀ ≫ q₀ = 0} {P : Powers} {s : ℚ}
  [IsSeparated (X ↘ Spec (.of K))]
variable [W.IsQuasicoherent] {a : D.obj ⟶ W} {c : W ⟶ M.obj} {r : a ≫ c = 0}


theorem compare_motion (P₀ : RationalSection K I) (t : Contact P s)
    (h₀ : (ShortComplex.mk _ _ z₀).ShortExact) (h : (ShortComplex.mk _ _ z).ShortExact)
    (k : (ShortComplex.mk _ _ r).ShortExact) (g : W ≅ V)
    (i : a ≫ g.hom = j) (l : g.hom ≫ q = c)
    (p : (pullback (I^3).subschemeι).map (j₀ ≫ q) = 0)
    (u : Γ(symPow W m ⊗ L.obj,⊤))
    (hu : u ∈ weighted a c I (order s.den s.num.toNat P.a.toNat P.b.toNat) m L.obj) :
    ∃ w : actualSaturatedWeightedSections (K:=K) j₀ q₀ I
        (order s.den s.num.toNat P.a.toNat P.b.toNat) m L.obj,
      (project q m L.obj).app ⊤ w.val = (project c m L.obj).app ⊤ u ∧
        (w.val = 0 → u = 0) := by
  have e : g.inv ≫ c = q := by rw [← l,Iso.inv_hom_id_assoc]
  refine ⟨⟨(project g.hom m L.obj).app ⊤ u,?_⟩,?_,?_⟩
  · change (project g.hom m L.obj).app ⊤ u ∈ weighted j₀ q₀ I _ _ L.obj
    rw [weighted_by_direction P₀ L h₀ h p (mono_order _ _ _ _) (order_step (contact_three t).le _ _)]
    exact match_weighted k g i e hu
  · change (project g.hom m L.obj ≫ project q m L.obj).app ⊤ u = _
    rw [project_comp,l]
  intro m₀
  let T := ((sectionsFunctor (⊤ : X.Opens)).mapIso ((symTwist X m L.obj).mapIso g)).toLinearEquiv
  exact T.injective (m₀.trans T.map_zero.symm)

variable (ω : (sectionsFunctor U).obj V →ₗ[Γ(X,U)] (sectionsFunctor U).obj V →ₗ[Γ(X,U)] Γ(X,U))

theorem read_motion [IsIntegral X] [QuasiSeparatedSpace X]
    (P₀ : RationalSection K I) (v : Contact P s)
    (d : (ShortComplex.mk _ _ z₀).ShortExact) (n : (ShortComplex.mk _ _ z).ShortExact)
    (k : (ShortComplex.mk _ _ r).ShortExact) (g : W ≅ V)
    (i : a ≫ g.hom = j) (l' : g.hom ≫ q = c)
    (p : (pullback (I^3).subschemeι).map (j₀ ≫ q) = 0)
    (e : LineFrame M.obj U) (u₀ x : Γ(X,U)) (t : K)
    (a₀ : τ.read hQ u₀ = PowerSeries.X)
    (alt : ∀ w, ω w w = 0)
    (w : ∀ v, e.synthesis.symm (q.app U v) =
      ω v (movingVector b u₀ x (algebraMap K Γ(X,U) t)))
    (u : Γ(symPow W m ⊗ L.obj,⊤))
    (hu : u ∈ weighted a c I (order s.den s.num.toNat P.a.toNat P.b.toNat) m L.obj) :
    ∃ F : (actualSaturatedWeightedSections (K:=K) j₀ q₀ I
        (order s.den s.num.toNat P.a.toNat P.b.toNat) m L.obj).map
        (actualNativeFormalBinary τ hQ h b l m),
      τ.read hQ (topRead h e l ((project c m L.obj).app ⊤ u)) =
        (τ.read hQ (ω (b false) (b true)))^m * Binary.read (τ.read hQ x) m t F.val ∧
        (F = 0 → u = 0) := by
  obtain ⟨f,e₀,hf⟩ := compare_motion P₀ v d n k g i l' p u hu
  refine ⟨⟨_,f.val,f.property,rfl⟩,?_,fun q₀ => hf ?_⟩
  · rw [← e₀]
    exact native_wedge τ hQ h b l ω alt q e u₀ x t a₀ w f.val
  apply native_injective τ hQ h b l d m
  rw [map_zero]
  exact congrArg Subtype.val q₀

end
end EPI.Incidence.Coble.TwoWeights.BinaryFrame
