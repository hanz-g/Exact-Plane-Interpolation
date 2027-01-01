import EPIPaperICommonCompletionPairedNodes

/-! I, §7.1. Evaluating the ordinary coordinate and clearing Laurent identities on a principal open. -/

namespace EPI.FastChain.Coordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open IsLocalRing Polynomial
universe u
variable {K : Type u} [Field K] {R Z : Scheme.{u}}
    {ρ : R ⟶ Spec (.of K)} {p : Spec (.of K) ⟶ R}

section
/-! I, §7.1. The evaluation on a scheme open in its given affine presentation. -/
variable {S : Type u} [CommRing S] [IsLocalRing S] {U : Z.Opens} {B : CommRingCat.{u}}

theorem read_through (e : Spec B ≅ U.toScheme) (l : B →+* S)
    (y : Spec (.of S) ⟶ Z)
    (k : (Spec.map (CommRingCat.ofHom l) ≫ e.hom) ≫ U.ι = y) :
    ∃ h : y (closedPoint S) ∈ U, ∀ a : B, Completion.read y h (functions e a) = l a := by
  subst y
  refine ⟨((Spec.map (CommRingCat.ofHom l) ≫ e.hom) (closedPoint S)).property,fun a => ?_⟩
  let m := Spec.map (CommRingCat.ofHom l)
  have h : ⊤ ≤ ((m ≫ e.hom) ≫ U.ι) ⁻¹ᵁ U := fun x _ => ((m ≫ e.hom) x).property
  change (Scheme.ΓSpecIso (.of S)).hom (((m ≫ e.hom) ≫ U.ι).appLE U ⊤ h
    (functions e a)) = _
  erw [through_open,Scheme.Hom.comp_appTop,ConcreteCategory.comp_apply,pull_functions,
    ← ConcreteCategory.comp_apply,Scheme.ΓSpecIso_naturality,
    ← ConcreteCategory.comp_apply,Iso.inv_hom_id_assoc]
  rfl
end

section
/-! I, §7.1. The Laurent point lies in the ordinary open, with its exact polynomial evaluation. -/
open Pole EPI.Incidence.Coble.AlgebraicGerm.FastModel
variable {b : Z ⟶ Spec (.of K)} {D : FourPoint ρ p b}
namespace Chart
variable (A : Chart D)
variable {F : Type u} [Field F] {φ : K[X] →+* F} {y : Spec (.of F) ⟶ Z}

theorem on_generic (u : Function.Injective φ) (v : y =
    Spec.map (CommRingCat.ofHom φ) ≫ A.j ≫ D.ν) :
    ∃ h : y (closedPoint F) ∈ D.O, ∀ a : K[X], Completion.read y h (A.poly a) = φ a := by
  have m : IsUnit (φ (punctures A.z)) :=
    isUnit_iff_ne_zero.mpr fun e => punctures_ne A.z (u (e.trans (map_zero φ).symm))
  let l := Spec.map (CommRingCat.ofHom (transfer m))
  have w : l ≫ punctured A.z = Spec.map (CommRingCat.ofHom φ) := by
    unfold l punctured
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (transfer_eq m))
  have t : (l ≫ A.toOpen.hom) ≫ D.O.ι = y := by
    rw [Category.assoc,A.toOpen_ι,← Category.assoc,w,v]
  obtain ⟨h,d⟩ := read_through A.toOpen (transfer m) y t
  exact ⟨h,fun a => (d _).trans (transfer_eq m a)⟩

end Chart
end

section
/-! I, §7.1. Evaluation and principal restrictions at the generic point of a branch. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
variable {N W : Z.Opens} {F : Type u} [Field F] {y : Spec (.of F) ⟶ Z}

theorem read_res (j : W ⟶ N) (h : y (closedPoint F) ∈ W)
    (t : Γ(Z,N)) :
    Completion.read y h (baseMap j t) = Completion.read y (V:=N) (j.le h) t := by
  rw [← Completion.read_germ,← Completion.read_germ]
  change Scheme.stalkClosedPointTo y (Z.presheaf.germ W _ h (Z.presheaf.map j.op t)) = _
  erw [← ConcreteCategory.comp_apply (f:=Z.presheaf.map j.op),TopCat.Presheaf.germ_res]

theorem unit_res (j : W ⟶ N) (t : Γ(Z,N)) (h : W ≤ Z.basicOpen t) :
    IsUnit (baseMap j t) := by
  have a := Z.toRingedSpace.isUnit_res_basicOpen t
  have d := a.map (baseMap (homOfLE h))
  change IsUnit (Z.presheaf.map (homOfLE h).op
    (Z.presheaf.map (homOfLE (Z.basicOpen_le t)).op t)) at d
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp] at d
  exact d

theorem read_mem (h : y (closedPoint F) ∈ N) (t : Γ(Z,N)) :
    y (closedPoint F) ∈ Z.basicOpen t ↔ Completion.read y h t ≠ 0 := by
  rw [Scheme.mem_basicOpen _ _ _ h,← Completion.read_germ,← isUnit_iff_ne_zero]
  exact ⟨fun a => a.map (Scheme.stalkClosedPointTo y).hom,
    IsLocalHom.map_nonunit (f:=(Scheme.stalkClosedPointTo y).hom) _⟩
end

section
/-! I, §7.1. On a principal overlap the Laurent identity clears denominators at the actual germ. -/
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (baseMap)
open Pole FirstRank
variable {N W : Z.Opens} {p₀ : Γ(Z,N)} {β : Γ(Z,N) →+* PowerSeries K}
  {γ : Γ(Z,W) →+* LaurentSeries K}

theorem of_laurent (n : IsAffineOpen N) (k : W ⟶ N)
    (e : W = Z.basicOpen p₀) (r : β p₀ ≠ 0)
    (b : ∀ a, γ (baseMap k a) = seriesIn K (β a))
    {x : Γ(Z,W)} {v : PowerSeries K} (h : γ x = seriesIn K v) :
    Bare k β x v := by
  let : Algebra Γ(Z,N) Γ(Z,W) := (baseMap k).toAlgebra
  let : IsLocalization.Away p₀ Γ(Z,W) := n.isLocalization_of_eq_basicOpen p₀ k e
  obtain ⟨i,f,t⟩ := IsLocalization.Away.surj p₀ x
  have a : baseMap k (p₀^i) * x = baseMap k f := by
    rw [map_pow,mul_comm]
    exact t
  refine ⟨p₀^i,f,by rw [map_pow];exact pow_ne_zero _ r,a,seriesIn_injective K ?_⟩
  rw [map_mul,← b,← h,← map_mul,a,b]
end

end
end EPI.FastChain.Coordinate
