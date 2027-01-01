import EPIPaperICommonMotionCoordinateMap094

/-! I 2.6. Tautological evaluation and the invertible pivot on each chart. -/

namespace EPI.Incidence.PlaneMotion
noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite HomogeneousLocalization TauCeti.SymmetricAlgebra
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Classical
universe u

section
/-! Paper I, Proposition 2.6. Tautological evaluations on the standard charts. -/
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

abbrev trivial (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
local notation "𝓤" => trivial (Proj (homogeneousSubmodule K M))

def localFrame : Γ(ℙ,W) ≃ₗ[Γ(ℙ,W)] Γ(𝓛,W) :=
  Proj.twistingSheaf.chartSectionsLinearEquiv (-1) (ιₛ (b a)) (ι_mem b a) W h

theorem localFrame_apply (r : Γ(ℙ,W)) :
    localFrame b a h r = r • unitSection b a h :=
  Proj.twistingSheaf.chartSectionsLinearEquiv_apply _ _ _ _ _ r

def taut (i : Fin (n+1)) : Γ(𝓛,W) →ₗ[Γ(ℙ,W)] Γ(ℙ,W) where
  toFun t := (localFrame b a h).symm t * ratio b a i h
  map_add' r s := by
    rw [map_add,add_mul]
  map_smul' v r := by
    rw [RingHom.id_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem taut_apply (i : Fin (n+1)) (r : Γ(ℙ,W)) :
    (taut b a h i (r • unitSection b a h) : Γ(ℙ,W)) = r * ratio b a i h := by
  unfold taut
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [← localFrame_apply,LinearEquiv.symm_apply_apply]

theorem taut_transition (c i : Fin (n+1)) (hc : W ≤ chart b c) (t : Γ(𝓛,W)) :
    taut b a h i t = taut b c hc i t := by
  obtain ⟨r,rfl⟩ := (localFrame b a h).surjective t
  rw [localFrame_apply,taut_apply,change_unit b a h c hc,← mul_smul,taut_apply,
    mul_assoc,ratio_mul]

theorem taut_res (c i : Fin (n+1)) {Z : (ℙ).Opens}
    (hc : Z ≤ chart b c) (f : Z ⟶ W) (t : Γ(𝓛,W)) :
    (ℙ).presheaf.map f.op (taut b a h i t) =
      taut b c hc i ((𝓛).presheaf.map f.op t) := by
  obtain ⟨r,rfl⟩ := (localFrame b a h).surjective t
  rw [localFrame_apply,taut_transition b c hc a i (f.le.trans h),Scheme.Modules.map_smul,
    unitSection,Proj.twistingSheaf.res_chartGenerator]
  change (ℙ).presheaf.map f.op (taut b a h i (r • unitSection b a h)) =
    taut b a (f.le.trans h) i (_ • unitSection b a (f.le.trans h))
  rw [taut_apply,map_mul,res_ratio,taut_apply]
end

section
/-! Paper I, Proposition 2.6. Global linear evaluations on the tautological bundle. -/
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

def evaluation (i : Fin (n+1)) : (𝓛 : (ℙ).Modules) ⟶ 𝓤 :=
  BasisMap.morphism (M:=𝓛) (N:=𝓤) (BasisMap.subcharts (iSup_chart b))
    (fun j => taut b j.1 j.2.2.2 i)
    (fun j k => taut_res b j.1 j.2.2.2 k.1 i k.2.2.2)

include w in
theorem evaluation_app (i : Fin (n+1)) (s : Γ(𝓛,W)) :
    (evaluation b i).app W s = taut b a h i s :=
  BasisMap.morphism_app (M:=𝓛) (N:=𝓤) (BasisMap.subcharts (iSup_chart b))
    (fun j => taut b j.1 j.2.2.2 i)
    (fun j k => taut_res b j.1 j.2.2.2 k.1 i k.2.2.2) ⟨a,W,w,h⟩ s

include w in
theorem evaluation_unit (i : Fin (n+1)) (r : Γ(ℙ,W)) :
    (evaluation b i).app W (r • unitSection b a h) = r * ratio b a i h :=
  (evaluation_app b a w h i _).trans (taut_apply b a h i r)

include w h in
theorem pivot_bijective : Function.Bijective ((evaluation b a).app W) := by
  have e : ∀ s : Γ(𝓛,W), (evaluation b a).app W s = (localFrame b a h).symm s := by
    intro s
    obtain ⟨r,rfl⟩ := (localFrame b a h).surjective s
    rw [LinearEquiv.symm_apply_apply,localFrame_apply,evaluation_unit b a w,ratio_self,mul_one]
  change Function.Bijective (fun s => ((evaluation b a).app W s : Γ(ℙ,W)))
  rw [funext e]
  exact (localFrame b a h).symm.bijective
end

end
end EPI.Incidence.PlaneMotion
