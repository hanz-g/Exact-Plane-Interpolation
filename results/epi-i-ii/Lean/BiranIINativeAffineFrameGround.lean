import BiranIINativeIsoGroundGlobalSections

/-! The actual ΓSpecIso on a selected affine k-scheme carries a
genuine Γ-linear native frame to k-linear coordinates, with the
same ground morphism and explicit value readback. -/
namespace BiranII.NativeAffineFrameGround
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem actual_affine_native_ground_coefficient
    (k C : Type u) [CommRing k] [CommRing C] [Algebra k C] :
    let X := Spec (CommRingCat.of C)
    let _ : X.Over (Spec (CommRingCat.of k)) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap k C))⟩
    ∀ r : k, (Scheme.ΓSpecIso (CommRingCat.of C)).hom
      (baseRingToGlobalSections k X r) = algebraMap k C r := by
  intro X overX r
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k C))
  have h := congrArg (fun t : Γ(Spec (CommRingCat.of k),⊤) ⟶ CommRingCat.of C =>
    t ((Scheme.ΓSpecIso (CommRingCat.of k)).inv r)) hn
  let z := (Scheme.ΓSpecIso (CommRingCat.of k)).inv r
  change (Scheme.ΓSpecIso (CommRingCat.of C)).hom (baseRingToGlobalSections k X r) =
    algebraMap k C ((Scheme.ΓSpecIso (CommRingCat.of k)).hom z) at h
  have hz : (Scheme.ΓSpecIso (CommRingCat.of k)).hom z = r :=
    congrArg (fun t : CommRingCat.of k ⟶ CommRingCat.of k => t r)
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv_hom_id
  exact h.trans (congrArg (algebraMap k C) hz)

def nativeActualAffineFrameGroundEquiv
    (k C : Type u) [CommRing k] [CommRing C] [Algebra k C]
    (M : (Spec (CommRingCat.of C)).Modules)
    (e : Γ(M,⊤) ≃ₗ[Γ(Spec (CommRingCat.of C),⊤)] Γ(Spec (CommRingCat.of C),⊤)) :
    let _ : (Spec (CommRingCat.of C)).Over (Spec (CommRingCat.of k)) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap k C))⟩
    Γ(M,⊤) ≃ₗ[k] C := by
  intro overX
  let _ : (Spec (CommRingCat.of C)).Over (Spec (CommRingCat.of k)) := overX
  let E := (Scheme.ΓSpecIso (CommRingCat.of C)).commRingCatIsoToRingEquiv
  refine { toEquiv := e.toEquiv.trans E.toEquiv
           map_add' := ?_
           map_smul' := ?_ }
  · intro s t
    change E (e (s+t)) = E (e s) + E (e t)
    rw [map_add,map_add]
  · intro r s
    change E (e (r • s)) = r • E (e s)
    rw [base_smul_globalSections,e.map_smul]
    rw [smul_eq_mul, Algebra.smul_def, map_mul]
    exact congrArg (· * E (e s)) (actual_affine_native_ground_coefficient k C r)

theorem actual_native_affine_frame_ground_equiv_apply
    (k C : Type u) [CommRing k] [CommRing C] [Algebra k C]
    (M : (Spec (CommRingCat.of C)).Modules)
    (e : Γ(M,⊤) ≃ₗ[Γ(Spec (CommRingCat.of C),⊤)] Γ(Spec (CommRingCat.of C),⊤))
    (s : Γ(M,⊤)) :
    (nativeActualAffineFrameGroundEquiv k C M e) s =
      (Scheme.ΓSpecIso (CommRingCat.of C)).hom (e s) := rfl

end
end BiranII.NativeAffineFrameGround
