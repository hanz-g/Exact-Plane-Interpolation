import EPIPaperICommonLineCoverGeometricSpecialization

/-! I, §§7–8. A tensor factor with a signed transition translates every column. Construct the two frames for a Cartier pole from its equations on the normalization. -/

namespace EPI.FastChain.LineCover
noncomputable section
set_option autoImplicit false
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame
open TauCeti TauCeti.AlgebraicGeometry EPI.NativeSymmetricLineSheaf
open EPI.Incidence.Coble.TwoWeights.BinaryFrame.Presented
open scoped AlgebraicGeometry TensorProduct
universe u
variable {X : Scheme.{u}} {U O W : X.Opens} {M T : X.Modules} {ι : Type} {K : Type u} [Field K]
attribute [local instance] openAlgebra

section
/-! I, §§7–8. Twist each column on the normalization by any signed line transition, even across the vanishing threshold. -/
theorem power_add {x y : Γ(X,W)} (h : x*y = 1) (p q : ℤ) :
    power x y (p+q) = power x y p * power x y q := by
  let u : Γ(X,W)ˣ := ⟨x,y,h,(mul_comm _ _).trans h⟩
  have e (n : ℤ) : power x y n = (↑(u^n) : Γ(X,W)) := by
    have k : u^n = u^n.toNat * (u⁻¹)^(-n).toNat := by
      rw [← zpow_natCast,← zpow_natCast,inv_zpow,← zpow_sub]
      congr 1
      omega
    rw [k, Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
    rfl
  rw [e,e,e,zpow_add,Units.val_mul]

variable [X.Over (Spec (.of K))] {a : AffineFrame K ι M U}
    {b : AffineFrame K ι M O} {d : ι → ℤ}

def AffineFrame.tensor (a : AffineFrame K ι M U) (e : LineFrame T U) :
    AffineFrame K ι (M ⊗ T) U := ⟨a.poly,a.basis.map (twistFrame M e)⟩

theorem AffineFrame.tensor_basis (a : AffineFrame K ι M U) (e : LineFrame T U) (i : ι) :
    (a.tensor e).basis i = tmulRight M e.section₀ (a.basis i) := by
  exact a.basis.map_apply (twistFrame M e) i

theorem AffineFrame.tensor_shrink (a : AffineFrame K ι M U) (e : LineFrame T U)
    (j : W ⟶ U) (i : ι) :
    shrink (M ⊗ T) j ((a.tensor e).basis i) =
      tmulRight M (shrink T j e.section₀) (shrink M j (a.basis i)) := by
  rw [a.tensor_basis]
  exact map_tmulRight M j _ _
end

section
/-! The two sides of the transition use the same rank-one factor in each column. -/
variable [X.Over (Spec (.of K))] {a : AffineFrame K ι M U}
    {b : AffineFrame K ι M O} {d : ι → ℤ}
variable {e : LineFrame T U} {f : LineFrame T O}
    {r : ℤ}

theorem Diagonal.tensor (h : Diagonal a b d) (p : shrink T (SplitChart.right U O) f.section₀ =
      power (a.onOverlap (SplitChart.left U O) Polynomial.X)
        (b.onOverlap (SplitChart.right U O) Polynomial.X) r •
      shrink T (SplitChart.left U O) e.section₀) :
    Diagonal (a.tensor e) (b.tensor f) (fun i => d i + r) := by
  refine ⟨h.cover,h.chart,?_⟩
  obtain ⟨c,u,v⟩ := h.frame
  let g := e.restrict (SplitChart.left U O)
  let l : ((sectionsFunctor (U ⊓ O)).obj M) ≃ₗ[Γ(X,U ⊓ O)]
        ((sectionsFunctor (U ⊓ O)).obj (M ⊗ T)) := twistFrame M g
  refine ⟨c.map l,fun i => ?_,fun i => ?_⟩
  · rw [AffineFrame.tensor_shrink,u,c.map_apply]
    rfl
  rw [AffineFrame.tensor_shrink,v,p,c.map_apply]
  erw [tmulRight_smul M (L:=T) (U:=U ⊓ O),LinearMap.map_smul]
  change _ = power (a.onOverlap (SplitChart.left U O) Polynomial.X)
      (b.onOverlap (SplitChart.right U O) Polynomial.X) (d i + r) • l (c i)
  rw [power_add h.chart.inverse, mul_comm, mul_smul]
  rfl

theorem Diagonal.one_more (h : Diagonal a b d)
    (p : shrink T (SplitChart.right U O) f.section₀ =
      a.onOverlap (SplitChart.left U O) Polynomial.X • shrink T (SplitChart.left U O) e.section₀) :
    Diagonal (a.tensor e) (b.tensor f) (fun i => d i + 1) := by
  apply h.tensor
  simpa [power] using p
end

section
/-! For a single pole with finite coordinate q, the same section in the two natural equations forces transition x on the entire overlap. -/
theorem cancel_smul_frame [IsDomain Γ(X,W)] (l : LineFrame T W) {z : Γ(X,W)}
    (hz : z ≠ 0) {a b : Γ(T,W)} (h : z • a = z • b) : a = b := by
  obtain ⟨u,rfl⟩ := l.at_self.2 a
  obtain ⟨v,rfl⟩ := l.at_self.2 b
  change z • (u • l.section₀) = z • (v • l.section₀) at h
  rw [← mul_smul,← mul_smul] at h
  have := mul_left_cancel₀ hz (show z*u=z*v from l.at_self.1 h)
  rw [this]

variable [X.Over (Spec (.of K))] {a : AffineFrame K ι M U}
    {b : AffineFrame K ι M O} {d : ι → ℤ}
variable {e : LineFrame T U} {f : LineFrame T O}
    {r : ℤ}
open Polynomial

theorem Reciprocal.pole {R : Type u} [CommRing R] {φ ψ : Polynomial K →+* R}
    (h : Reciprocal φ ψ) (q : K) :
    ψ (1-C q * Polynomial.X) * φ Polynomial.X = φ (Polynomial.X-C q) ∧
    ψ (1-C q * Polynomial.X) ≠ 0 := by
  have c : ψ (C q) = φ (C q) := DFunLike.congr_fun h.constants q
  have e : ψ (1-C q * Polynomial.X) * φ Polynomial.X = φ (Polynomial.X-C q) := by
    rw [map_sub,map_one,map_mul,sub_mul,one_mul,mul_assoc,h.symm.inverse,mul_one,c,map_sub]
  refine ⟨e,fun w => ?_⟩
  rw [w,zero_mul] at e
  exact Polynomial.X_sub_C_ne_zero q (h.inj (e.symm.trans (map_zero _).symm))

theorem Diagonal.at_point [IsDomain Γ(X,U ⊓ O)] (h : Diagonal a b d)
    (q : K) (s : Γ(T,⊤))
    (u : T.presheaf.map U.leTop.op s = a.poly (Polynomial.X-C q) • e.section₀)
    (v : T.presheaf.map O.leTop.op s = b.poly (1-C q * Polynomial.X) • f.section₀) :
    Diagonal (a.tensor e) (b.tensor f) (fun i => d i + 1) := by
  apply h.one_more
  obtain ⟨w,n⟩ := h.chart.pole q
  apply cancel_smul_frame (e.restrict (SplitChart.left U O)) n
  have j := joint_global (U:=U) (O:=O) s
  rw [u,v] at j
  unfold Joint at j
  rw [Scheme.Modules.map_smul,Scheme.Modules.map_smul] at j
  erw [←mul_smul,w]
  exact j.symm
end

section
/-! The canonical section of a Cartier pole supplies both local frames from the equations of its ideal. -/
open EPI.Incidence.Coble.TwoWeights.Lift (regular_frame)
variable {J : X.IdealSheafData}

theorem pole_chart (c : J.IsEffectiveCartier) (u : IsAffineOpen U)
    {x : Γ(X,U)} (r : J.ideal ⟨U,u⟩ = Ideal.span {x}) :
    ∃ e : LineFrame (withPole c).obj U, (canonicalPole c).app U (1 : Γ(X,U)) = x • e.section₀ := by
  obtain ⟨l,y⟩ := regular_frame c u x r
  obtain ⟨p,v⟩ := pole_dual_frame c l
  exact ⟨p,v.trans (congrArg (fun z : Γ(X,U) => z • p.section₀) y)⟩

theorem canonical_restrict (k : 𝟙_ X.Modules ⟶ T) :
    T.presheaf.map U.leTop.op (k.app ⊤ (1 : Γ(X,⊤))) = k.app U (1 : Γ(X,U)) := by
  have b : (𝟙_ X.Modules).presheaf.map U.leTop.op (1 : Γ(X,⊤)) = (1 : Γ(X,U)) :=
    map_one (baseMap U.leTop)
  exact (k.naturality_apply U.leTop _).symm.trans (congrArg (k.app U) b)

variable [X.Over (Spec (.of K))] {a : AffineFrame K ι M U}
    {b : AffineFrame K ι M O} {d : ι → ℤ}

theorem Diagonal.cartier [IsDomain Γ(X,U ⊓ O)] (h : Diagonal a b d)
    (c : J.IsEffectiveCartier) (u : IsAffineOpen U) (o : IsAffineOpen O)
    (q : K)
    (r₀ : J.ideal ⟨U,u⟩ = Ideal.span {a.poly (Polynomial.X-Polynomial.C q)})
    (r₁ : J.ideal ⟨O,o⟩ = Ideal.span {b.poly (1-Polynomial.C q * Polynomial.X)}) :
    ∃ (e : LineFrame (withPole c).obj U) (f : LineFrame (withPole c).obj O),
      (canonicalPole c).app U (1 : Γ(X,U)) = a.poly (Polynomial.X-Polynomial.C q) • e.section₀ ∧
      Diagonal (a.tensor e) (b.tensor f) (fun i => d i + 1) := by
  obtain ⟨e,he⟩ := pole_chart c u r₀
  obtain ⟨f,hf⟩ := pole_chart c o r₁
  exact ⟨e,f,he,h.at_point q ((canonicalPole c).app ⊤ (1 : Γ(X,⊤)))
    ((canonical_restrict _).trans he) ((canonical_restrict _).trans hf)⟩
end

end
end EPI.FastChain.LineCover
