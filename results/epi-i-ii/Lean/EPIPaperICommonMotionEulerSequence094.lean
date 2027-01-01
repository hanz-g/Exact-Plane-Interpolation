import EPIPaperICommonMotionCoordinateMap094
import EPIPaperICommonMotionTautological094
import EPIPaperICommonMotionRowCriterion094

/-! I 2.6. The exact cotangent Euler sequence in all dimensions. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite HomogeneousLocalization TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Classical
universe u

section
/-! Paper I, Proposition 2.6. All the other affine coordinates are free. -/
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

local notation "𝓤" => trivial (Proj (homogeneousSubmodule K M))

include w h in
theorem axes_off :
    Function.Bijective (fun s : Γ(Ω₁,W) => fun i : {j // j ≠ a} =>
      (coordinate b i.val).app W s) := by
  let e := openBasis b a w h
  let l := localFrame b a h
  have he : ∀ i : {j // j ≠ a},
      axis b a w h i.val = l.toLinearMap.comp (e.coord i) := by
    intro i
    apply e.ext
    intro j
    rw [LinearMap.comp_apply,Module.Basis.coord_apply,Module.Basis.repr_self,
      Finsupp.single_apply,LinearEquiv.coe_toLinearMap]
    dsimp only [e,l]
    rw [openBasis_apply,axis_ratio,localFrame_apply]
    simp only [coefficient,ite_eq_right i.property,mul_zero,sub_zero,Subtype.ext_iff,eq_comm (a:=j.val)]
  have eq : (fun s : Γ(Ω₁,W) => fun i : {j // j ≠ a} => (coordinate b i.val).app W s) =
      (fun v => fun i => l (v i)) ∘ e.equivFun := by
    funext s i
    rw [coordinate_app b a w h,he i]
    rfl
  rw [eq]
  exact (Function.Bijective.piMap (fun _ => l.bijective)).comp e.equivFun.bijective
end

section
/-! Paper I, Proposition 2.6. The global Euler relation on all affine refinements. -/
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

local notation "𝓤" => trivial (Proj (homogeneousSubmodule K M))

theorem euler_relation (s : Γ(Ω₁,W)) :
    ∑ i, taut b a h i (axis b a w h i s) = 0 := by
  have q : (∑ i, (taut b a h i).comp (axis b a w h i)) = 0 := by
    apply (openBasis b a w h).ext
    intro j
    rw [openBasis_apply,LinearMap.sum_apply,LinearMap.zero_apply]
    simp only [LinearMap.comp_apply,axis_ratio,taut_apply,coefficient,sub_mul,
      mul_ite,ite_mul,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,ratio_self,mul_one,sub_self]
  have t := LinearMap.congr_fun q s
  rwa [LinearMap.sum_apply,LinearMap.zero_apply] at t

include w h in
theorem coordinate_relation (s : Γ(Ω₁,W)) :
    ∑ i : Fin (n+1), (evaluation b i).app W ((coordinate b i).app W s) = 0 := by
  refine Eq.trans ?_ (show (∑ i, taut b a h i (axis b a w h i s)) = 0 from euler_relation b a w h s)
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [coordinate_app b a w h, evaluation_app b a w h]
end

section
/-! Paper I, Proposition 2.6. The cotangent Euler sequence in all dimensions. -/
variable {K : Type u} [CommRing K] {M : Type u} [AddCommGroup M] [Module K M]
  {n : ℕ} (b : Module.Basis (Fin (n+1)) K M)

local notation "𝒮" => homogeneousSubmodule K M
local notation "ℙ" => Proj (homogeneousSubmodule K M)
local notation "ιₛ" => _root_.SymmetricAlgebra.ι K M
local notation "Ω₁" => Scheme.relativeDifferentials K (Proj (homogeneousSubmodule K M))
local notation "𝓛" => Proj.twistingSheaf (homogeneousSubmodule K M) (-1)
local notation "∂ₛ" => exteriorD K (Proj (homogeneousSubmodule K M))
local notation "𝓤" => trivial (Proj (homogeneousSubmodule K M))
open CategoryTheory.Limits

def eulerI : (Ω₁ : (ℙ).Modules) ⟶ ⨁ (fun _ : Fin (n+1) => (𝓛 : (ℙ).Modules)) :=
  biproduct.lift (coordinate b)

def eulerP : (⨁ (fun _ : Fin (n+1) => (𝓛 : (ℙ).Modules))) ⟶ 𝓤 :=
  biproduct.desc (evaluation b)

/-- The Euler sequence on projective space, before any pullback. -/
theorem euler_exact :
    ∃ z : eulerI b ≫ eulerP b = 0, (ShortComplex.mk (eulerI b) (eulerP b) z).ShortExact := by
  have h (a : Fin (n+1)) (W : (ℙ).Opens) (w : IsAffineOpen W) (ha : W ≤ chart b a) :=
    BasisMap.local_row (F:=fun _ : Fin (n+1) => (𝓛 : (ℙ).Modules)) W
      (coordinate b) (evaluation b) a (axes_off b a w ha)
      (pivot_bijective b a w ha) (coordinate_relation b a w ha)
  exact BasisMap.exact_basis (BasisMap.subcharts (iSup_chart b)) (eulerI b) (eulerP b)
    (fun ⟨a,W,w,ha⟩ => (h a W w ha).1)
    (fun ⟨a,W,w,ha⟩ => (h a W w ha).2.1)
    (fun ⟨a,W,w,ha⟩ => (h a W w ha).2.2)
end

end
end EPI.Incidence.PlaneMotion
