import BiranIIOriginalFirstTagOffCartesianGlue

/-! Parameter-preserving isomorphism on the actual zero cut, the actual
off-support preimage open, its inclusion, and the resulting schematic
image kernel. The cut is the literal pullback by the fixed parameter
point; the open is the literal preimage under the cut and blowdown. -/
namespace BiranII.OriginalZeroCutOpenKernelIso
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.OriginalFirstTagOffCartesianGlue
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
private theorem open_eqToHom_ι {X : Scheme.{u}} {U V : X.Opens} (h : U = V) :
    (eqToHom (congrArg (fun W : X.Opens => W.toScheme) h)) ≫ V.ι = U.ι := by
  subst V
  rw [eqToHom_refl,Category.id_comp]

theorem actual_original_zero_cut_open_kernel_iso
    {Z0 Z1 X0 X1 S T : Scheme.{u}}
    (Pu0 : Z0 ⟶ T) (Pu1 : Z1 ⟶ T) (s : S ⟶ T)
    (q0 : Z0 ⟶ X0) (q1 : Z1 ⟶ X1)
    (E : Z0 ≅ Z1) (e : X0 ≅ X1)
    (hP : E.hom ≫ Pu1 = Pu0) (hQ : E.hom ≫ q1 = q0 ≫ e.hom)
    (W0 : X0.Opens) (W1 : X1.Opens) (hW : e.hom ''ᵁ W0 = W1) :
    let m0 := pullback.fst Pu0 s
    let m1 := pullback.fst Pu1 s
    let U0 : (pullback Pu0 s).Opens := (m0 ≫ q0) ⁻¹ᵁ W0
    let U1 : (pullback Pu1 s).Opens := (m1 ≫ q1) ⁻¹ᵁ W1
    let r0 := U0.ι ≫ m0
    let r1 := U1.ι ≫ m1
    ∃ C : pullback Pu0 s ≅ pullback Pu1 s, ∃ d : U0.toScheme ≅ U1.toScheme,
      C.hom ≫ m1 = m0 ≫ E.hom ∧
      C.hom ⁻¹ᵁ U1 = U0 ∧
      d.hom ≫ U1.ι = U0.ι ≫ C.hom ∧
      r0 ≫ E.hom = d.hom ≫ r1 ∧
      r1.ker.comap E.hom = r0.ker := by
  intro m0 m1 U0 U1 r0 r1
  have h1 : Pu0 ≫ 𝟙 T = E.hom ≫ Pu1 := (Category.comp_id Pu0).trans hP.symm
  have h2 : s ≫ 𝟙 T = 𝟙 S ≫ s := (Category.comp_id s).trans (Category.id_comp s).symm
  let f : pullback Pu0 s ⟶ pullback Pu1 s :=
    pullback.map Pu0 s Pu1 s E.hom (𝟙 S) (𝟙 T) h1 h2
  let _ : IsIso f := pullback.map_isIso Pu0 s Pu1 s E.hom (𝟙 S) (𝟙 T) h1 h2
  let C := asIso f
  have hC : C.hom ≫ m1 = m0 ≫ E.hom := by
    change f ≫ m1 = m0 ≫ E.hom
    exact pullback.lift_fst _ _ _
  have hCq : C.hom ≫ (m1 ≫ q1) = (m0 ≫ q0) ≫ e.hom := by
    calc
      _ = (C.hom ≫ m1) ≫ q1 := (Category.assoc _ _ _).symm
      _ = (m0 ≫ E.hom) ≫ q1 := congrArg (fun a => a ≫ q1) hC
      _ = m0 ≫ (E.hom ≫ q1) := Category.assoc _ _ _
      _ = m0 ≫ (q0 ≫ e.hom) := congrArg (fun a => m0 ≫ a) hQ
      _ = _ := (Category.assoc _ _ _).symm
  have hPreW : e.hom ⁻¹ᵁ W1 = W0 := by
    calc
      _ = e.hom ⁻¹ᵁ (e.hom ''ᵁ W0) := congrArg (fun V : X1.Opens => e.hom ⁻¹ᵁ V) hW.symm
      _ = _ := e.hom.preimage_image_eq W0
  have hPre : C.hom ⁻¹ᵁ U1 = U0 := by
    calc
      _ = (C.hom ≫ (m1 ≫ q1)) ⁻¹ᵁ W1 := (Scheme.Hom.comp_preimage _ _ _).symm
      _ = ((m0 ≫ q0) ≫ e.hom) ⁻¹ᵁ W1 :=
        congrArg (fun a : pullback Pu0 s ⟶ X1 => a ⁻¹ᵁ W1) hCq
      _ = (m0 ≫ q0) ⁻¹ᵁ (e.hom ⁻¹ᵁ W1) := Scheme.Hom.comp_preimage _ _ _
      _ = _ := congrArg (fun V : X0.Opens => (m0 ≫ q0) ⁻¹ᵁ V) hPreW
  have hImg : C.hom ''ᵁ U0 = U1 := by
    calc
      _ = C.hom ''ᵁ (C.hom ⁻¹ᵁ U1) :=
        congrArg (fun V : (pullback Pu0 s).Opens => C.hom ''ᵁ V) hPre.symm
      _ = C.hom.opensRange ⊓ U1 := C.hom.image_preimage_eq_opensRange_inf U1
      _ = _ := by rw [Scheme.Hom.opensRange_of_isIso,top_inf_eq]
  let c := C.hom.isoImage U0
  let w : (C.hom ''ᵁ U0).toScheme ≅ U1.toScheme :=
    eqToIso (congrArg (fun V : (pullback Pu1 s).Opens => V.toScheme) hImg)
  let d := c ≪≫ w
  have hw : w.hom ≫ U1.ι = (C.hom ''ᵁ U0).ι := open_eqToHom_ι hImg
  have hd : d.hom ≫ U1.ι = U0.ι ≫ C.hom := by
    calc
      _ = c.hom ≫ (w.hom ≫ U1.ι) := Category.assoc _ _ _
      _ = c.hom ≫ (C.hom ''ᵁ U0).ι := congrArg (fun a => c.hom ≫ a) hw
      _ = _ := C.hom.isoImage_hom_ι U0
  have hDom : r0 ≫ E.hom = d.hom ≫ r1 := by
    calc
      _ = U0.ι ≫ (m0 ≫ E.hom) := Category.assoc _ _ _
      _ = U0.ι ≫ (C.hom ≫ m1) := congrArg (fun a => U0.ι ≫ a) hC.symm
      _ = (U0.ι ≫ C.hom) ≫ m1 := (Category.assoc _ _ _).symm
      _ = (d.hom ≫ U1.ι) ≫ m1 := congrArg (fun a => a ≫ m1) hd.symm
      _ = _ := Category.assoc _ _ _
  exact ⟨C,d,hC,hPre,hd,hDom,actual_kernel_comap_of_isomorphic_arrows E d r0 r1 hDom⟩

end
end BiranII.OriginalZeroCutOpenKernelIso
