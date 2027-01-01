import EPIPaperIActualInitialWeightPulledPowerPolynomialEquiv
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Intrinsic coefficients on the literal closed-curve affine open.
The change of coefficients is the quotient map of the actual immersion,
and the native polynomial chart keeps its original pulled numerator. -/
namespace EPIPaperI.ActualInitialWeightIdeals
open AlgebraicGeometry CategoryTheory Limits Opposite MvPolynomial RingTheory.Sequence
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X G : Scheme.{u}}

/-- On the actual preimage open, the degree-m polynomial chart is
linear over its actual structure ring. Every reduced coefficient is
the pullback via j.app, and every evaluated form is the same native
pulled numerator. -/
theorem actual_native_weighted_pulled_power_intrinsic_polynomial_equiv
    (j : G ⟶ X) [IsClosedImmersion j] (K : X.IdealSheafData) (U : X.affineOpens)
    (x t : Γ(X,U.val)) (ν m : ℕ) (hν : 0 < ν)
    (hreg : IsWeaklyRegular Γ(X,U.val) [x,t])
    (hK : K.ideal U = Ideal.span ({x,t^ν} : Set Γ(X,U.val)))
    (hJ : j.ker.ideal U = Ideal.span ({x,t} : Set Γ(X,U.val))) :
    let R := Γ(X,U.val)
    let S := Γ(G,j ⁻¹ᵁ U.val)
    ∃ e : homogeneousSubmodule (Fin 2) S m ≃ₗ[S]
      Γ((Scheme.Modules.pullback j).obj (K^m).sheaf,j ⁻¹ᵁ U.val),
      ∀ (F : homogeneousSubmodule (Fin 2) R m)
        (P : homogeneousSubmodule (Fin 2) S m)
        (a : Γ((K^m).sheaf,U.val)),
        (P : MvPolynomial (Fin 2) S) = F.val.map (j.app U.val).hom →
        (K^m).sheafι.app U.val a = F.val.eval (initialWeightPair x t ν) →
        e P = j.pullbackSections (K^m).sheaf U.val a := by
  let R := Γ(X,U.val)
  let S := Γ(G,j ⁻¹ᵁ U.val)
  let J := Ideal.span ({x,t} : Set R)
  let q : R →+* S := (j.app U.val).hom
  let M : G.Modules := (Scheme.Modules.pullback j).obj (K^m).sheaf
  let N : X.Modules := (Scheme.Modules.pushforward j).obj M
  let P0 := homogeneousSubmodule (Fin 2) (R ⧸ J) m
  let P1 := homogeneousSubmodule (Fin 2) S m
  have hq : Function.Surjective q := j.app_surjective U.val U.property
  have hker : J = RingHom.ker q := hJ.symm.trans (j.ker_apply U)
  let d : R ⧸ J ≃+* S :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hq)
  have hd (a : R) : d (Ideal.Quotient.mk J a) = q a := rfl
  let f := TauCeti.mapHomogeneousSubmodule (σ := Fin 2) d.symm.toRingHom m
  let g := TauCeti.mapHomogeneousSubmodule (σ := Fin 2) d.toRingHom m
  have hfg (p : P0) : f (g p) = p := by
    dsimp only [f,g]
    rw [TauCeti.mapHomogeneousSubmodule_mapHomogeneousSubmodule]
    have hcomp : d.symm.toRingHom.comp d.toRingHom = RingHom.id (R ⧸ J) := by
      exact RingHom.ext fun z => d.symm_apply_apply z
    rw [hcomp,TauCeti.mapHomogeneousSubmodule_id_apply]
  have hgf (p : P1) : g (f p) = p := by
    dsimp only [f,g]
    rw [TauCeti.mapHomogeneousSubmodule_mapHomogeneousSubmodule]
    have hcomp : d.toRingHom.comp d.symm.toRingHom = RingHom.id S := by
      exact RingHom.ext fun z => d.apply_symm_apply z
    rw [hcomp,TauCeti.mapHomogeneousSubmodule_id_apply]
  obtain ⟨e,he⟩ := actual_native_weighted_pulled_power_polynomial_equiv j K U x t ν m hν hreg hK hJ
  let P0R := P0.restrictScalars R
  let eR : P0R ≃ₗ[R] Γ(N,U.val) := e
  -- These carrier maps are the identities on the very same elements;
  -- type the two scalar structures before composing equalities.
  let toR : P0 → P0R := fun p => p
  let ofR : P0R → P0 := fun p => p
  let toV : Γ(N,U.val) → Γ(M,j ⁻¹ᵁ U.val) := fun a => a
  let ofV : Γ(M,j ⁻¹ᵁ U.val) → Γ(N,U.val) := fun a => a
  have hRadd (p p' : P0) : toR (p+p') = toR p+toR p' := rfl
  have hVadd (a a' : Γ(N,U.val)) : toV (a+a') = toV a+toV a' := rfl
  have hRsmul (b : R) (p : P0) :
      toR ((Ideal.Quotient.mk J b) • p) = b • toR p := by
    change (algebraMap R (R ⧸ J) b) • (toR p) = b • toR p
    exact IsScalarTower.algebraMap_smul (R ⧸ J) b (toR p)
  have hVsmul (b : R) (a : Γ(N,U.val)) : toV (b • a) = q b • toV a := rfl
  let E : P1 ≃ₗ[S] Γ(M,j ⁻¹ᵁ U.val) :=
    { toFun := fun p => toV (eR (toR (f p)))
      invFun := fun a => g (ofR (eR.symm (ofV a)))
      left_inv := by
        intro p
        have h : eR.symm (eR (toR (f p))) = toR (f p) :=
          eR.symm_apply_apply (toR (f p))
        exact (congrArg (fun z : P0R => g (ofR z)) h).trans (hgf p)
      right_inv := by
        intro a
        have h : f (g (ofR (eR.symm (ofV a)))) = ofR (eR.symm (ofV a)) :=
          hfg (ofR (eR.symm (ofV a)))
        exact (congrArg (fun z : P0 => toV (eR (toR z))) h).trans
          (congrArg toV (eR.apply_symm_apply (ofV a)))
      map_add' := by
        intro p p'
        have h : f (p+p') = f p + f p' := f.map_add p p'
        exact (congrArg (fun z : P0 => toV (eR (toR z))) h).trans
          ((congrArg (fun z : P0R => toV (eR z)) (hRadd (f p) (f p'))).trans
            ((congrArg toV (eR.map_add (toR (f p)) (toR (f p')))).trans
              (hVadd (eR (toR (f p))) (eR (toR (f p'))))))
      map_smul' := by
        intro c p
        obtain ⟨b,rfl⟩ := hq c
        have hdb : d.symm.toRingHom (q b) = Ideal.Quotient.mk J b :=
          d.symm_apply_eq.mpr (hd b).symm
        have h : f (q b • p) = (Ideal.Quotient.mk J b) • f p :=
          (f.map_smulₛₗ (q b) p).trans (congrArg (fun c : R ⧸ J => c • f p) hdb)
        exact (congrArg (fun z : P0 => toV (eR (toR z))) h).trans
          ((congrArg (fun z : P0R => toV (eR z)) (hRsmul b (f p))).trans
            ((congrArg toV (eR.map_smul b (toR (f p)))).trans
              (hVsmul b (eR (toR (f p)))))) }
  refine ⟨E,?_⟩
  intro F P a hP ha
  have hmap : d.symm.toRingHom.comp q = Ideal.Quotient.mk J := by
    exact RingHom.ext fun b => d.symm_apply_eq.mpr (hd b).symm
  have hFP : f P = initialWeightPolynomialReduction J m F := by
    apply Subtype.ext
    change (P.val.map d.symm.toRingHom) =
      (initialWeightPolynomialReduction J m F : MvPolynomial (Fin 2) (R ⧸ J))
    rw [hP,MvPolynomial.map_map,hmap,initialWeightPolynomialReduction_apply]
  exact (congrArg (fun z : P0 => toV (eR (toR z))) hFP).trans (congrArg toV (he F a ha))

end
end EPIPaperI.ActualInitialWeightIdeals
