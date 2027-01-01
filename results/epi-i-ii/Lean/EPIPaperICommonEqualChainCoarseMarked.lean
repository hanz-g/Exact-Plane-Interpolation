import EPIPaperICommonLineCoverMarkedCoherent
import EPIPaperICommonEqualChainSectionKernelEquivalence

/-! I, §§7–8. A single direct-image comparison on a rescaled frame identifies the closed jet subspace. Monomorphisms give bounds and isomorphisms identify the whole kernel. -/

namespace EPI.FastChain.EqualRay
noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open EPI.Incidence.Coble.TwoWeights.BinaryFrame (openAlgebra write flag)
open LineCover EPI.Moment
open scoped AlgebraicGeometry
universe u v
variable {Y : Scheme.{u}} {U O : Y.Opens} {M : Y.Modules}
  {K : Type u} [Field K] [Y.Over (Spec (.of K))] {d n : ℕ}
  {t : EPI.Moment.Rotation.Model d n} {b : Fin 3 → K} {E : ℤ}
attribute [local instance] openAlgebra

section
/-! Compare the rank-a frame on the marked open with the two binary bases. The binary presentation is local and requires no binary bundle off this open. -/
variable {C : Scheme.{u}} {W : C.Opens} {F : C.Modules}
    {V : ModuleCat.{u} Γ(C,W)} {P Q : Module.Basis Bool Γ(C,W) V}
    {D : Frame F W (Fin (t.r.n+1))}

def columnIndex (t : EPI.Moment.Rotation.Model d n) : Fin (t.r.n+1) ≃ Fin t.a :=
  finCongr (by have h := positive t; change t.a-1+1 = t.a;omega)

def markedFrame (t : EPI.Moment.Rotation.Model d n)
    (D : Frame F W (Fin (t.r.n+1))) (P Q : Module.Basis Bool Γ(C,W) V) :
    (Fin t.a → Γ(C,W)) ≃ₗ[Γ(C,W)] (sectionsFunctor W).obj F :=
  (LinearEquiv.funCongrLeft Γ(C,W) Γ(C,W) (columnIndex t)).trans
    ((write P t.r.n).trans ((write Q t.r.n).symm.trans D.equivFun.symm))

theorem markedFrame_apply {s : Γ(F,⊤)} {x : Fin t.a → Γ(C,W)}
    (h : markedFrame t D P Q x = F.presheaf.map W.leTop.op s) :
    write P t.r.n (fun i => x (columnIndex t i)) = write Q t.r.n (inFrame D s) := by
  change D.equivFun.symm ((write Q t.r.n).symm
    (write P t.r.n (fun i => x (columnIndex t i)))) = _ at h
  exact (write Q t.r.n).symm_apply_eq.mp (D.equivFun.symm_apply_eq.mp h)
end

section
/-! The finite list of comparisons on the basis vectors gives the coefficient formula for all the sections on the coarse special fibre. -/
variable {C : Scheme.{u}} {W : C.Opens} {F : C.Modules}
    {V : ModuleCat.{u} Γ(C,W)} {P Q : Module.Basis Bool Γ(C,W) V}
    {D : Frame F W (Fin (t.r.n+1))}
variable {ν : Y ⟶ C} {ρ : F ⟶ (pushforward ν).obj M}
    {j : ν ⁻¹ᵁ W ⟶ U} {A : AffineFrame K (Fin t.a) M U}
    {B : AffineFrame K (Fin t.a) M O} {φ : Polynomial K →+* Γ(C,W)} {c : Γ(C,W)ˣ}

theorem image_coefficients [Mono ρ] (r : ScaledBasis ρ j A (markedFrame t D P Q) φ
        (fun i => (c:Γ(C,W)) * φ (Line.clear t.a t.P b i.val))) (s : Γ(F,⊤)) :
    write P t.r.n (fun i => (c:Γ(C,W)) * φ (coefficients (t:=t) A b (topImage ρ s) i.val)) =
    write Q t.r.n (inFrame D s) := by
  have e := markedFrame_apply (t:=t) (s:=s) (r.display s)
  refine Eq.trans (congrArg (write P t.r.n) ?_) e
  funext i
  change (c:Γ(C,W)) * φ (coefficients (t:=t) A b (topImage ρ s) (columnIndex t i).val) = _
  rw [coefficients_at,map_mul,mul_assoc]
end

section
/-! The genuine local flag on the special sheaf is precisely the inverse image of the jet subspace on its normalization. -/
variable {C : Scheme.{u}} {W : C.Opens} {F : C.Modules}
    {V : ModuleCat.{u} Γ(C,W)} {P Q : Module.Basis Bool Γ(C,W) V}
    {D : Frame F W (Fin (t.r.n+1))}
variable {ν : Y ⟶ C} {ρ : F ⟶ (pushforward ν).obj M}
    {j : ν ⁻¹ᵁ W ⟶ U} {A : AffineFrame K (Fin t.a) M U}
    {B : AffineFrame K (Fin t.a) M O} {φ : Polynomial K →+* Γ(C,W)} {c : Γ(C,W)ˣ}
variable [Mono ρ] [IsDomain Γ(C,W)]

theorem image_flag_iff (h : Diagonal A B (orderDegree t E))
    (r : ScaledBasis ρ j A (markedFrame t D P Q) φ
        (fun i => (c:Γ(C,W)) * φ (Line.clear t.a t.P b i.val)))
    (hx : φ Polynomial.X ≠ 0) (hu : ¬ IsUnit (φ Polynomial.X))
    (hd : Q.repr (P true - P false) true ∈ Ideal.span {φ Polynomial.X} ^ 3)
    (s : Γ(F,⊤)) :
    topImage ρ s ∈ sectionJets h b ↔
      inFrame D s ∈ flag (Ideal.span {φ Polynomial.X}) (weight t) t.r.n :=
  section_flag_iff h _ hx hu (image_coefficients r s) hd
end

section
/-! Finite dimensionality and exact comparison for an isomorphism with the normalization pushforward. A monomorphism gives the upper bound needed for specialization. -/
variable {C : Scheme.{u}} {W : C.Opens} {F : C.Modules}
    {V : ModuleCat.{u} Γ(C,W)} {P Q : Module.Basis Bool Γ(C,W) V}
    {D : Frame F W (Fin (t.r.n+1))}
variable {ν : Y ⟶ C} {ρ : F ⟶ (pushforward ν).obj M}
    {j : ν ⁻¹ᵁ W ⟶ U} {A : AffineFrame K (Fin t.a) M U}
    {B : AffineFrame K (Fin t.a) M O} {φ : Polynomial K →+* Γ(C,W)} {c : Γ(C,W)ˣ}
variable [C.Over (Spec (.of K))] [ν.IsOver (Spec (.of K))]

theorem finite_sections (h : Diagonal A B (orderDegree t E)) (b : Fin 3 → K) :
    Module.Finite K (sectionJets h b) :=
  Module.Finite.equiv (sectionKernel h b).symm

def fromImage (h : Diagonal A B (orderDegree t E)) (b : Fin 3 → K)
    (ρ : F ⟶ (pushforward ν).obj M) : Submodule K Γ(F,⊤) :=
  (sectionJets h b).comap (topLinear K ρ)

theorem image_bound [Mono ρ] (h : Diagonal A B (orderDegree t E)) (b : Fin 3 → K) :
    Module.finrank K (fromImage h b ρ) ≤ Module.finrank K (Space t b E) := by
  have := finite_sections h b
  rw [← sectionJets_dim (h:=h)]
  apply LinearMap.finrank_le_finrank_of_injective
    (f:=(topLinear K ρ).submoduleComap (sectionJets h b))
  intro s t e
  have z := congrArg Subtype.val e
  exact Subtype.ext (topLinear_injective K ρ z)

def imageEquiv [IsIso ρ] (h : Diagonal A B (orderDegree t E)) (b : Fin 3 → K) :
    fromImage h b ρ ≃ₗ[K] Space t b E :=
  (LinearEquiv.ofBijective ((topLinear K ρ).submoduleComap (sectionJets h b)) (by
    constructor
    · intro s t e
      have z := congrArg Subtype.val e
      exact Subtype.ext (topLinear_injective K ρ z)
    · exact LinearMap.submoduleComap_surjective_of_surjective _ _ (topEquiv K (asIso ρ)).surjective
  )).trans (sectionKernel h b)
end

end
end EPI.FastChain.EqualRay
