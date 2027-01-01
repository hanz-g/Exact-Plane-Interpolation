import BiranIINativeCanonicalAttachingOldSeam
import BiranIINativeCentralSeamToFixedStrict

/-! Same actual central seam and fixed prebase old attaching curve:
canonical plane arrow forces the local/old identification, and the
same ambient projections force the central/old strict triangle. The
result retains the exact canonical line arrow and its ground map,
so both actual restrictions can use ONE fixed target. -/
namespace BiranII.NativeCentralFixedSeamGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open BiranII.NativeCanonicalAttachingOldSeam BiranII.NativeCentralSeamToFixedStrict
open BiranII.ProjectiveLabelledHyperplaneMap
open scoped AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "GP" => (MvPolynomial.homogeneousSubmodule (Option (Fin 2)) k)
local notation "GL" => (MvPolynomial.homogeneousSubmodule {a : Option (Fin 2) // a ≠ none} k)
local notation "jL" => (projectiveLabelledHyperplane (k := k) (none : Option (Fin 2)))

theorem actual_native_central_fixed_seam_geometry
    {X X₀ B E E₀ : Scheme.{u}}
    (I J : X.IdealSheafData) (I₀ : X₀.IdealSheafData) (a : X ⟶ X₀)
    (eX : I.subscheme ≅ I₀.subscheme)
    (hX : eX.hom ≫ I₀.subschemeι = I.subschemeι ≫ a)
    (D : B.IdealSheafData) (D₀ : E₀.IdealSheafData)
    (b : B ⟶ E) (l : E ⟶ E₀) (emb : E₀ ⟶ X₀)
    (eB : B ≅ J.subscheme) (eR : D.subscheme ≅ (I ⊔ J).subscheme)
    (hB : eB.hom ≫ J.subschemeι ≫ a = (b ≫ l) ≫ emb)
    (hTri : D.subschemeι ≫ eB.hom =
      eR.hom ≫ Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right))
    (r₀ : D₀.subscheme ⟶ I₀.subscheme)
    (hOld : D₀.subschemeι ≫ emb = r₀ ≫ I₀.subschemeι)
    (w₀ : E₀ ⟶ Proj GP) [Mono w₀]
    (wLoc : D.subscheme ≅ Proj GL) (wOld : D₀.subscheme ≅ Proj GL)
    (hLoc : wLoc.hom ≫ jL = ((D.subschemeι ≫ b) ≫ l) ≫ w₀)
    (hOldCan : wOld.hom ≫ jL = D₀.subschemeι ≫ w₀)
    (rB : B ⟶ Spec (CommRingCat.of k)) (rX : X ⟶ Spec (CommRingCat.of k))
    (hBGround : eB.hom ≫ J.subschemeι ≫ rX = rB)
    (hLocGround : wLoc.hom ≫ Proj.toSpecCoeff (R := k) GL = D.subschemeι ≫ rB) :
    ∃ e : (I ⊔ J).subscheme ≅ D₀.subscheme,
      Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left) ≫ eX.hom =
        e.hom ≫ r₀ ∧
      (eR ≪≫ (e ≪≫ wOld)).hom = wLoc.hom ∧
      (e ≪≫ wOld).hom ≫ Proj.toSpecCoeff (R := k) GL =
        (I ⊔ J).subschemeι ≫ rX := by
  obtain ⟨loc,hInc,hCan,_hUnique⟩ :=
    actual_native_canonical_attaching_old_seam k b l w₀ D D₀ wLoc wOld hLoc hOldCan
  let j := Scheme.IdealSheafData.inclusion (show J ≤ I ⊔ J from le_sup_right)
  have hj : j ≫ J.subschemeι = (I ⊔ J).subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι (show J ≤ I ⊔ J from le_sup_right)
  have hA : loc.hom ≫ r₀ ≫ I₀.subschemeι =
      eR.hom ≫ (I ⊔ J).subschemeι ≫ a := by
    calc
      _ = loc.hom ≫ D₀.subschemeι ≫ emb := congrArg (loc.hom ≫ ·) hOld.symm
      _ = (loc.hom ≫ D₀.subschemeι) ≫ emb := (Category.assoc _ _ _).symm
      _ = ((D.subschemeι ≫ b) ≫ l) ≫ emb :=
        congrArg (· ≫ emb) hInc
      _ = D.subschemeι ≫ (b ≫ l) ≫ emb := by simp only [Category.assoc]
      _ = D.subschemeι ≫ eB.hom ≫ J.subschemeι ≫ a :=
        congrArg (D.subschemeι ≫ ·) hB.symm
      _ = (D.subschemeι ≫ eB.hom) ≫ J.subschemeι ≫ a :=
        (Category.assoc _ _ _).symm
      _ = (eR.hom ≫ j) ≫ J.subschemeι ≫ a :=
        congrArg (fun f => f ≫ J.subschemeι ≫ a) hTri
      _ = eR.hom ≫ (j ≫ J.subschemeι) ≫ a := by simp only [Category.assoc]
      _ = eR.hom ≫ (I ⊔ J).subschemeι ≫ a :=
        congrArg (fun f => eR.hom ≫ f ≫ a) hj
  let e := eR.symm ≪≫ loc
  have hStrict :
      Scheme.IdealSheafData.inclusion (show I ≤ I ⊔ J from le_sup_left) ≫ eX.hom = e.hom ≫ r₀ :=
    actual_native_central_seam_to_fixed_strict_arrow I J I₀ a eX hX eR loc r₀ hA
  have hCanon : (eR ≪≫ (e ≪≫ wOld)).hom = wLoc.hom := by
    calc
      _ = loc.hom ≫ wOld.hom := by
        simp only [e,Iso.trans_hom,Iso.symm_hom,← Category.assoc,Iso.hom_inv_id,Category.id_comp]
      _ = _ := hCan
  have hRGround : eR.hom ≫ (I ⊔ J).subschemeι ≫ rX = D.subschemeι ≫ rB := by
    calc
      _ = eR.hom ≫ (j ≫ J.subschemeι) ≫ rX :=
        congrArg (fun f => eR.hom ≫ f ≫ rX) hj.symm
      _ = (eR.hom ≫ j) ≫ J.subschemeι ≫ rX := by simp only [Category.assoc]
      _ = (D.subschemeι ≫ eB.hom) ≫ J.subschemeι ≫ rX :=
        congrArg (fun f => f ≫ J.subschemeι ≫ rX) hTri.symm
      _ = D.subschemeι ≫ (eB.hom ≫ J.subschemeι ≫ rX) := Category.assoc _ _ _
      _ = D.subschemeι ≫ rB := congrArg (D.subschemeι ≫ ·) hBGround
  have hGround : (e ≪≫ wOld).hom ≫ Proj.toSpecCoeff (R := k) GL =
      (I ⊔ J).subschemeι ≫ rX := by
    apply (cancel_epi eR.hom).mp
    calc
      _ = (eR ≪≫ (e ≪≫ wOld)).hom ≫ Proj.toSpecCoeff (R := k) GL :=
        (Category.assoc _ _ _).symm
      _ = wLoc.hom ≫ Proj.toSpecCoeff (R := k) GL :=
        congrArg (· ≫ Proj.toSpecCoeff (R := k) GL) hCanon
      _ = D.subschemeι ≫ rB := hLocGround
      _ = _ := hRGround.symm
  exact ⟨e,hStrict,hCanon,hGround⟩

/-- The actual selected vertical-to-old-ambient projection. This is
the paste of the actual second cut Cartesian square, the actual
global/local vertical inclusion identity, and the original selected
vertical physical projection square. Its output supplies hB above. -/
theorem actual_native_central_vertical_old_projection
    {X Z L G X' F B B' V E E₀ X₀ : Scheme.{u}}
    (j : Z ⟶ X) (eB : B ⟶ Z) (a : X ⟶ L)
    (gT : L ⟶ G) (gF : L ⟶ F) (fG : G ⟶ X') (fCut : F ⟶ X')
    (c : X' ⟶ X₀) (gB : B ⟶ B') (jG : B' ⟶ G)
    (bV : B' ⟶ V) (eSel : E ⟶ V) (bSel : B ⟶ E)
    (lE : V ⟶ E₀) (emb : E₀ ⟶ X₀)
    (hCut : gT ≫ fG = gF ≫ fCut)
    (hAmbient : eB ≫ j ≫ a ≫ gT = gB ≫ jG)
    (hRead : jG ≫ fG ≫ c = (bV ≫ lE) ≫ emb)
    (hPB : gB ≫ bV = bSel ≫ eSel) :
    eB ≫ j ≫ a ≫ gF ≫ fCut ≫ c = (bSel ≫ (eSel ≫ lE)) ≫ emb := by
  calc
    _ = eB ≫ j ≫ a ≫ ((gF ≫ fCut) ≫ c) := by simp only [Category.assoc]
    _ = eB ≫ j ≫ a ≫ ((gT ≫ fG) ≫ c) :=
      congrArg (fun q => eB ≫ j ≫ a ≫ q ≫ c) hCut.symm
    _ = (eB ≫ j ≫ a ≫ gT) ≫ fG ≫ c := by simp only [Category.assoc]
    _ = (gB ≫ jG) ≫ fG ≫ c := congrArg (fun q => q ≫ fG ≫ c) hAmbient
    _ = gB ≫ (jG ≫ fG ≫ c) := Category.assoc _ _ _
    _ = gB ≫ ((bV ≫ lE) ≫ emb) := congrArg (gB ≫ ·) hRead
    _ = (gB ≫ bV) ≫ lE ≫ emb := by simp only [Category.assoc]
    _ = (bSel ≫ eSel) ≫ lE ≫ emb := congrArg (fun q => q ≫ lE ≫ emb) hPB
    _ = _ := by simp only [Category.assoc]

end
end BiranII.NativeCentralFixedSeamGeometry
