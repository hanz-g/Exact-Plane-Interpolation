import BiranIIFormalBaseChangeSameSelectedFibre
/-! The actual closed fibre of the SAME chosen formal branch, identified
with the original Z, yields a genuine k-linear Γ equivalence, including
the original line. This is the precise comparator for the residue bound. -/
namespace BiranII.NativeFormalSameClosedGroundSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules
open BiranII.FormalBaseChangeSameSelectedFibre BiranII.NativeIsoGroundGlobalSections
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "A" => (PowerSeries k)
local notation "c" => (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k)))
local notation "bK" => (Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* A)))
theorem actual_native_formal_same_closed_ground_sections
    {G E Z : Scheme.{u}} (p : G ⟶ E) (l : Spec (CommRingCat.of A) ⟶ E)
    (s : Spec (CommRingCat.of k) ⟶ E) (hl : c ≫ l = s)
    (z : Z ⟶ G) (r : Z ⟶ Spec (CommRingCat.of k)) (hZ : IsPullback z r p s)
    [Flat p] [IsProper p] (M : G.Modules) :
    let X := pullback p l
    let j := pullback.fst p l
    let pA := pullback.snd p l
    let i := pullback.fst pA c
    let _b := pullback.snd pA c
    let I := i.ker
    let _ : X.Over (Spec (CommRingCat.of k)) := ⟨pA ≫ bK⟩
    let _ : I.subscheme.Over (Spec (CommRingCat.of k)) := ⟨I.subschemeι ≫ pA ≫ bK⟩
    let _ : Z.Over (Spec (CommRingCat.of k)) := ⟨r⟩
    Nonempty (Γ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback j).obj M),⊤) ≃ₗ[k]
      Γ((Scheme.Modules.pullback z).obj M,⊤)) := by
  intro X j pA i b I overX overI overZ
  let _ : X.Over (Spec (CommRingCat.of k)) := overX
  let _ : I.subscheme.Over (Spec (CommRingCat.of k)) := overI
  let _ : Z.Over (Spec (CommRingCat.of k)) := overZ
  obtain ⟨_hFlat,_hProper,e,_he,heb,a,_ha,hai,⟨eM⟩⟩ :=
    actual_formal_basechange_same_selected_closed_fibre k p l s hl z r hZ M
  have hC : c ≫ bK = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [← Spec.map_comp]
    have h : CommRingCat.ofHom (PowerSeries.C : k →+* A) ≫
        CommRingCat.ofHom (PowerSeries.constantCoeff : A →+* k) = 𝟙 (CommRingCat.of k) :=
      CommRingCat.hom_ext (RingHom.ext fun a => PowerSeries.constantCoeff_C a)
    rw [h,Spec.map_id]
  have ha : a.hom ≫ (I.subschemeι ≫ pA ≫ bK) = r := by
    calc
      a.hom ≫ (I.subschemeι ≫ pA ≫ bK) = (a.hom ≫ I.subschemeι) ≫ pA ≫ bK :=
        (Category.assoc _ _ _).symm
      _ = (e.hom ≫ i) ≫ pA ≫ bK := congrArg (fun f : Z ⟶ X => f ≫ pA ≫ bK) hai
      _ = (e.hom ≫ b) ≫ c ≫ bK := by
        have hPB : i ≫ pA = b ≫ c := pullback.condition
        calc
          _ = e.hom ≫ (i ≫ pA) ≫ bK := by simp only [Category.assoc]
          _ = e.hom ≫ (b ≫ c) ≫ bK := congrArg (fun f => e.hom ≫ f ≫ bK) hPB
          _ = _ := by simp only [Category.assoc]
      _ = r := by rw [heb,hC,Category.comp_id]
  let _ : a.hom.IsOver (Spec (CommRingCat.of k)) := ⟨ha⟩
  exact ⟨(nativeActualIsoPullbackGroundSections k a
    ((Scheme.Modules.pullback I.subschemeι).obj ((Scheme.Modules.pullback j).obj M))).trans (nativeActualModuleIsoGroundSections k eM)⟩

end
end BiranII.NativeFormalSameClosedGroundSections
