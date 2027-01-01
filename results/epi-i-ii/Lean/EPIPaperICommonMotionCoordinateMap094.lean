import EPIPaperICommonMotionChartBasis094
import EPIPaperICommonMotionAffineGluing094

/-! I 2.6. The coordinate components of the differential on the entire projective space. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite HomogeneousLocalization TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Classical
universe u

section
/-! Paper I, Proposition 2.6. Affine refinements of the differential and twisting bases. -/
variable {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
  {n : ℕ} (b : Module.Basis (Fin (n+1)) K M)

local notation "𝒮" => homogeneousSubmodule K M
local notation "ℙ" => Proj (homogeneousSubmodule K M)
local notation "ιₛ" => _root_.SymmetricAlgebra.ι K M
local notation "Ω₁" => Scheme.relativeDifferentials K (Proj (homogeneousSubmodule K M))
local notation "𝓛" => Proj.twistingSheaf (homogeneousSubmodule K M) (-1)
local notation "∂ₛ" => exteriorD K (Proj (homogeneousSubmodule K M))
variable (a : Fin (n+1)) {W : (Proj (homogeneousSubmodule K M)).Opens} (w : IsAffineOpen W)
  (h : W ≤ chart b a)

section
variable {X : Scheme.{u}} [X.Over (Spec (.of K))] {U V : X.Opens}

theorem exteriorD_res (f : V ⟶ U) (r : Γ(X,U)) :
    (X.relativeDifferentials K).presheaf.map f.op (exteriorD K X r) =
    exteriorD K X (X.presheaf.map f.op r) :=
  ((X.universalDerivation K).d_map f.op r).symm

theorem exteriorD_mul (r s : Γ(X,U)) :
    exteriorD K X (r*s) = r • exteriorD K X s + s • exteriorD K X r :=
  (X.universalDerivation K).d_mul _ _

theorem exteriorD_one :
    exteriorD K X (1 : Γ(X,U)) = 0 :=
  (X.universalDerivation K).d_one _
end

def openBasis : Module.Basis {j : Fin (n+1) // j ≠ a} Γ(ℙ,W) Γ(Ω₁,W) :=
  BasisMap.onOpen (isAffineOpen_chart b a) w h (chartDifferentialBasis b a)

theorem openBasis_apply (j : {j : Fin (n+1) // j ≠ a}) :
    openBasis b a w h j = ∂ₛ (ratio b a j.val h) := by
  rw [openBasis,BasisMap.onOpen_apply,chartDifferentialBasis_apply]
  rw [exteriorD_res,res_ratio]

def unitSection : Γ(𝓛,W) :=
  Proj.twistingSheaf.chartGenerator (-1) (ιₛ (b a)) (ι_mem b a) W h

theorem change_unit (c : Fin (n+1)) (hc : W ≤ chart b c) :
    unitSection b a h = ratio b a c h • unitSection b c hc := by
  have ht := Proj.twistingSheaf.chartGenerator_neg_transition 1
    (ι_mem b a) (ι_mem b c) W h hc
  rw [← awayLinearMap_apply,pow_one] at ht
  exact ht
end

section
/-! Paper I, Proposition 2.6. The Euler coordinates agree on intersections. -/
variable {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
  {n : ℕ} (b : Module.Basis (Fin (n+1)) K M)

local notation "𝒮" => homogeneousSubmodule K M
local notation "ℙ" => Proj (homogeneousSubmodule K M)
local notation "ιₛ" => _root_.SymmetricAlgebra.ι K M
local notation "Ω₁" => Scheme.relativeDifferentials K (Proj (homogeneousSubmodule K M))
local notation "𝓛" => Proj.twistingSheaf (homogeneousSubmodule K M) (-1)
local notation "∂ₛ" => exteriorD K (Proj (homogeneousSubmodule K M))
variable (a : Fin (n+1)) {W : (Proj (homogeneousSubmodule K M)).Opens} (w : IsAffineOpen W)
  (h : W ≤ chart b a)

def coefficient (a i j : Fin (n+1)) (r : Γ(ℙ,W)) : Γ(ℙ,W) :=
  (if i = j then 1 else 0) - r * (if i = a then 1 else 0)

def axis (i : Fin (n+1)) :
    Γ(Ω₁,W) →ₗ[Γ(ℙ,W)] Γ(𝓛,W) :=
  (openBasis b a w h).constr Γ(ℙ,W) fun j =>
    coefficient a i j.val (ratio b a j.val h) • unitSection b a h

theorem axis_ratio (i j : Fin (n+1)) :
    axis b a w h i (∂ₛ (ratio b a j h)) =
      coefficient a i j (ratio b a j h) • unitSection b a h := by
  by_cases he : j = a
  · subst j
    rw [ratio_self,exteriorD_one,map_zero,coefficient,one_mul,sub_self,zero_smul]
  · rw [← openBasis_apply b a w h ⟨j,he⟩,axis,Module.Basis.constr_basis]

theorem transition (c i j : Fin (n+1)) (hc : W ≤ chart b c) :
    axis b a w h i (∂ₛ (ratio b c j hc)) = axis b c w hc i (∂ₛ (ratio b c j hc)) := by
  have eq := congrArg (axis b a w h i)
    ((congrArg ∂ₛ (ratio_mul b a c j h hc).symm).trans (exteriorD_mul _ _))
  rw [map_add,map_smul,map_smul,axis_ratio,axis_ratio] at eq
  have id : coefficient a i j (ratio b a j h) =
      coefficient c i j (ratio b c j hc) +
      ratio b c j hc * coefficient a i c (ratio b a c h) := by
    unfold coefficient
    rw [← ratio_mul b a c j h hc]
    ring
  have hinv : ratio b c a hc * ratio b a c h = 1 :=
    (ratio_mul b c a c hc h).trans (ratio_self b c hc)
  have eq' : ratio b a c h • axis b a w h i (∂ₛ (ratio b c j hc)) =
      ratio b a c h • axis b c w hc i (∂ₛ (ratio b c j hc)) := by
    rw [axis_ratio,smul_comm (ratio b a c h),← change_unit b a h c hc]
    rw [id,add_smul,mul_smul] at eq
    exact add_right_cancel eq.symm
  have d := congrArg (ratio b c a hc • ·) eq'
  rwa [← mul_smul,← mul_smul,hinv,one_smul,one_smul] at d
end

section
/-! Paper I, Proposition 2.6. Gluing the components of the cotangent Euler map. -/
variable {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
  {n : ℕ} (b : Module.Basis (Fin (n+1)) K M)

local notation "𝒮" => homogeneousSubmodule K M
local notation "ℙ" => Proj (homogeneousSubmodule K M)
local notation "ιₛ" => _root_.SymmetricAlgebra.ι K M
local notation "Ω₁" => Scheme.relativeDifferentials K (Proj (homogeneousSubmodule K M))
local notation "𝓛" => Proj.twistingSheaf (homogeneousSubmodule K M) (-1)
local notation "∂ₛ" => exteriorD K (Proj (homogeneousSubmodule K M))
variable (a : Fin (n+1)) {W : (Proj (homogeneousSubmodule K M)).Opens} (w : IsAffineOpen W)
  (h : W ≤ chart b a)

theorem axis_res (c i : Fin (n+1)) {Z : (ℙ).Opens} (z : IsAffineOpen Z)
    (hc : Z ≤ chart b c) (f : Z ⟶ W) (s : Γ(Ω₁,W)) :
    (𝓛).presheaf.map f.op (axis b a w h i s) =
      axis b c z hc i ((Ω₁).presheaf.map f.op s) := by
  refine BasisMap.restrict_linear f (openBasis b a w h) _ _ (fun j => ?_) s
  rw [openBasis_apply,axis_ratio,exteriorD_res,res_ratio,
    transition b c z hc a i j.val (f.le.trans h),axis_ratio,
    Scheme.Modules.map_smul,unitSection,Proj.twistingSheaf.res_chartGenerator]
  congr 1
  unfold coefficient
  split_ifs <;> simp only [map_sub,map_mul,map_one,map_zero,res_ratio]

/-- The i-th component of the cotangent Euler map. -/
def coordinate (i : Fin (n+1)) : (Ω₁ : (ℙ).Modules) ⟶ 𝓛 :=
  BasisMap.morphism (BasisMap.subcharts (iSup_chart b))
    (fun j => axis b j.1 j.2.2.1 j.2.2.2 i)
    (fun j k => axis_res b j.1 j.2.2.1 j.2.2.2 k.1 i k.2.2.1 k.2.2.2)

include w in
theorem coordinate_app (i : Fin (n+1)) (s : Γ(Ω₁,W)) :
    (coordinate b i).app W s = axis b a w h i s :=
  BasisMap.morphism_app (BasisMap.subcharts (iSup_chart b))
    (fun j => axis b j.1 j.2.2.1 j.2.2.2 i)
    (fun j k => axis_res b j.1 j.2.2.1 j.2.2.2 k.1 i k.2.2.1 k.2.2.2) ⟨a,W,w,h⟩ s
end

end
end EPI.Incidence.PlaneMotion
