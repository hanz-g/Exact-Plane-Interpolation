import EPIPaperICommonLineCoverRestrictGeneric

/-! I, §§7–8. Restrict the marked special comparison, the cubic congruence, denominator factors and uniformizer. Integrality is only used upstairs on the normalization. -/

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
variable {X Y C : Scheme.{u}} {U : X.Opens} {V : X.Modules}
    {m : ℕ} {w : ℕ → ℕ} {g : Y ⟶ X} {i : C ⟶ X}
variable {O : X.Opens} {ι : Type} {T : X.Modules}
open TauCeti.SymmetricAlgebra (homogeneousSubmoduleMapₛₗ)

section
/-! An arbitrary change of rings carries the two sets of binary vectors and the cubic congruence between them. -/
variable {R S : Type u} [CommRing R] [CommRing S]
    {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    {P Q : Module.Basis Bool R M} {P' Q' : Module.Basis Bool S N}

theorem extend_pair (φ : R →+* S) (P Q : Module.Basis Bool R M) :
    ∃ (N : ModuleCat.{u} S) (P' Q' : Module.Basis Bool S N) (f : M →ₛₗ[φ] N),
      (∀ i, f (P i) = P' i) ∧ ∀ i, f (Q i) = Q' i := by
  let : Algebra R S := φ.toAlgebra
  let f : M →ₛₗ[φ] S ⊗[R] M :=
    { toFun := fun x => (1:S) ⊗ₜ[R] x
      map_add' := TensorProduct.tmul_add _
      map_smul' := by
        intro r x
        change (1:S) ⊗ₜ[R] (r • x) = algebraMap R S r • ((1:S) ⊗ₜ[R] x)
        rw [TensorProduct.tmul_smul,algebraMap_smul] }
  exact ⟨ModuleCat.of S (S ⊗[R] M),P.baseChange S,Q.baseChange S,f,
    fun i => (P.baseChange_apply S i).symm,fun i => (Q.baseChange_apply S i).symm⟩

theorem change_congruence {φ : R →+* S} (f : M →ₛₗ[φ] N)
    (p : ∀ i, f (P i) = P' i) (q : ∀ i, f (Q i) = Q' i)
    {I : Ideal R} {J : Ideal S} (e : I.map φ = J)
    (h : Q.repr (P true - P false) true ∈ I^3) :
    Q'.repr (P' true - P' false) true ∈ J^3 := by
  have y := congrFun (semilinear_coordinates f Q Q' q (P true - P false)) true
  rw [map_sub,p,p,Module.Basis.equivFun_apply] at y
  rw [y,←e,←Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h
end

section
/-! A smaller special chart inherits both binary frames, the change of variables in every column and the order-three congruence. -/
open EqualRay
variable {d n : ℕ} {t : EPI.Moment.Rotation.Model d n}
    {M : ModuleCat.{u} Γ(X,U)} {N : ModuleCat.{u} Γ(X,O)}
    {P Q : Module.Basis Bool Γ(X,U) M} {P' Q' : Module.Basis Bool Γ(X,O) N}
    {A : Frame V U (Fin (t.r.n+1))} {B : Frame V O (Fin (t.r.n+1))}

theorem marked_subopen (j : O ⟶ U) (r : ∀ i, shrink V j (A i) = B i)
    (f : M →ₛₗ[baseMap j] N)
    (p : ∀ i, f (P i) = P' i) (q : ∀ i, f (Q i) = Q' i)
    (x : Fin t.a → Γ(X,U)) :
    shrink V j (markedFrame t A P Q x) = markedFrame t B P' Q' (baseMap j ∘ x) := by
  change shrink V j (A.equivFun.symm ((write Q t.r.n).symm
    (write P t.r.n (x ∘ columnIndex t)))) = B.equivFun.symm ((write Q' t.r.n).symm
    (write P' t.r.n (baseMap j ∘ (x ∘ columnIndex t))))
  rw [synthesize_natural _ r,transition_natural f p q]

theorem extend_marked (j : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    (r : ∀ i, shrink V j (A i) = B i) (I : X.IdealSheafData)
    (a : Q.repr (P true - P false) true ∈ (I.ideal ⟨U,h⟩)^3) :
    ∃ (N : ModuleCat.{u} Γ(X,O)) (P' Q' : Module.Basis Bool Γ(X,O) N),
      Q'.repr (P' true - P' false) true ∈ (I.ideal ⟨O,k⟩)^3 ∧
      ∀ x, shrink V j (markedFrame t A P Q x) = markedFrame t B P' Q' (baseMap j ∘ x) := by
  obtain ⟨N,P',Q',f,p,q⟩ := extend_pair (baseMap j) P Q
  exact ⟨N,P',Q',change_congruence f p q (I.map_ideal' (U:=⟨O,k⟩) (V:=⟨U,h⟩) j.op) a,
    marked_subopen j r f p q⟩
end

section
/-! The marked chart comparison is stable under shrinking, with exactly the restricted clearing factors. -/
variable {M : Y.Modules} {B : Y.Opens} {ν : Y ⟶ X}
    {ρ : V ⟶ (pushforward ν).obj M} {K : Type u} [Field K] [Y.Over (Spec (.of K))]
    [DecidableEq ι] {A : AffineFrame K ι M B} {j : ν ⁻¹ᵁ U ⟶ B}
    {L : (ι → Γ(X,U)) ≃ₗ[Γ(X,U)] (sectionsFunctor U).obj V}
    {L' : (ι → Γ(X,O)) ≃ₗ[Γ(X,O)] (sectionsFunctor O).obj V}
    {φ : Polynomial K →+* Γ(X,U)} {D : ι → Γ(X,U)}
attribute [local instance] openAlgebra

theorem ScaledBasis.subopen (h : ScaledBasis ρ j A L φ D) (f : O ⟶ U)
    (e : ∀ x, shrink V f (L x) = L' (baseMap f ∘ x)) :
    ScaledBasis ρ (subchart ν f ≫ j) A L' ((baseMap f).comp φ) (baseMap f ∘ D) := by
  let p := subchart ν f
  constructor
  · apply RingHom.ext
    intro v
    change (ν.app O) (baseMap f (φ v)) = baseMap (p ≫ j) (A.poly v)
    refine (ConcreteCategory.congr_hom (ν.naturality f.op) (φ v)).trans ?_
    change baseMap p (ν.app U (φ v)) = _
    have t : ν.app U (φ v) = baseMap j (A.poly v) := DFunLike.congr_fun h.parameter v
    rw [t]
    exact (ConcreteCategory.congr_hom (Y.presheaf.map_comp j.op p.op) (A.poly v)).symm
  intro r
  have y : Pi.single r ((baseMap f ∘ D) r) = baseMap f ∘ Pi.single r (D r) := by
    funext a
    by_cases k : a = r
    · subst a; simp
    simp [k]
  rw [y,←e]
  refine (ρ.naturality_apply f _).trans ?_
  change shrink M p (onImage ρ U (L (Pi.single r (D r)))) = _
  rw [h.vectors]
  exact nested M _ j p _
end

section
/-! Shrink the actual marked comparison on the closed fibre together with the cubic change of basis. The same polynomial clearing factors work on every such subchart. -/
variable {M : Y.Modules} {B : Y.Opens} {ν : Y ⟶ X}
    {ρ : V ⟶ (pushforward ν).obj M} {K : Type u} [Field K] [Y.Over (Spec (.of K))]

    {d n : ℕ} {t : EPI.Moment.Rotation.Model d n}
    {A : AffineFrame K (Fin t.a) M B} {j : ν ⁻¹ᵁ U ⟶ B}
    {φ : Polynomial K →+* Γ(X,U)} {c : Γ(X,U)ˣ}
    {D : Fin t.a → Polynomial K}
    {W : ModuleCat.{u} Γ(X,U)} {P Q : Module.Basis Bool Γ(X,U) W}
    {R : Frame V U (Fin (t.r.n+1))} {R' : Frame V O (Fin (t.r.n+1))}
attribute [local instance] openAlgebra
open EqualRay

theorem ScaledBasis.smaller_mark (s : ScaledBasis ρ j A (markedFrame t R P Q) φ
      (fun i => (c:Γ(X,U)) * φ (D i))) (f : O ⟶ U)
    (h : IsAffineOpen U) (k : IsAffineOpen O)
    (r : ∀ i, shrink V f (R i) = R' i) (I : X.IdealSheafData)
    (hd : Q.repr (P true - P false) true ∈ (I.ideal ⟨U,h⟩)^3) :
    ∃ (N : ModuleCat.{u} Γ(X,O)) (P' Q' : Module.Basis Bool Γ(X,O) N) (u : Γ(X,O)ˣ),
      Q'.repr (P' true - P' false) true ∈ (I.ideal ⟨O,k⟩)^3 ∧
      ScaledBasis ρ (subchart ν f ≫ j) A (markedFrame t R' P' Q') ((baseMap f).comp φ)
        (fun i => (u:Γ(X,O)) * (baseMap f).comp φ (D i)) := by
  obtain ⟨N,P',Q',q,b⟩ := extend_marked f h k r I hd
  refine ⟨N,P',Q',Units.map (baseMap f).toMonoidHom c,q,?_⟩
  have a := s.subopen f b
  simp only [Function.comp_def,map_mul] at a
  exact a
end

section
/-! The new base ring is a domain because a smaller marked open is isomorphic to an open of the normalization. The entire coarse special curve may be singular. -/
open Scheme.IdealSheafData

theorem restrict_parameter {I : X.IdealSheafData} {x : Γ(X,U)}
    (j : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    (e : I.ideal ⟨U,h⟩ = Ideal.span {x}) :
    I.ideal ⟨O,k⟩ = Ideal.span {baseMap j x} :=
  I.ideal_eq_span_singleton_of_le (V:=⟨O,k⟩) (U:=⟨U,h⟩) j.le e

theorem shrink_parameter [IsIntegral Y] (g : Y ⟶ X) [IsIso (g ∣_ U)]
    (j : O ⟶ U) (h : IsAffineOpen U) (k : IsAffineOpen O)
    {x : Γ(X,U)} (n : x ≠ 0) {I : X.IdealSheafData}
    (e : I.ideal ⟨U,h⟩ = Ideal.span {x}) {y : X} (v : y ∈ O) (s : y ∈ I.support) :
    IsDomain Γ(X,O) ∧ baseMap j x ≠ 0 ∧ ¬ IsUnit (baseMap j x) ∧
    I.ideal ⟨O,k⟩ = Ideal.span {baseMap j x} := by
  have m : Nonempty (g ⁻¹ᵁ O) := by
    let p : (g ⁻¹ᵁ U).toScheme := inv (g ∣_ U) ⟨y,j.le v⟩
    have f : (g ∣_ U) p = (⟨y,j.le v⟩ : U) := by
      change (inv (g ∣_ U) ≫ (g ∣_ U)) _ = _
      rw [IsIso.inv_hom_id];rfl
    have t : g p.val = y := by
      change ((g ⁻¹ᵁ U).ι ≫ g) p = y
      rw [← morphismRestrict_ι]
      exact congrArg U.ι f
    exact ⟨⟨p.val,show g p.val ∈ O from t.symm ▸ v⟩⟩
  have a₀ := (functions_on_iso g (le_refl U)).1
  have a₁ := (functions_on_iso g j.le).1
  have z := restrict_parameter j h k e
  refine ⟨Function.Injective.isDomain (g.app O).hom a₁,?_,?_,z⟩
  · intro q
    have b : g.app O (baseMap j x) = baseMap (subchart g j) (g.app U x) :=
      ConcreteCategory.congr_hom (g.naturality j.op) x
    rw [q,map_zero] at b
    apply n
    apply a₀
    apply map_injective_of_isIntegral Y (subchart g j)
    exact b.symm.trans (by rw [map_zero,map_zero])
  intro u
  have t := mem_support_iff.mp s ⟨O,k⟩
  have l := (Scheme.mem_zeroLocus_iff _ _ _).mp t (baseMap j x)
    (by rw [z];exact Ideal.subset_span (Set.mem_singleton _))
  exact l ((X.basicOpen_of_isUnit u).symm ▸ v)
end

end
end EPI.FastChain.LineCover
