import EPIClosedSectionImage
import EPIActualOpenNativeCofinalExceptionalFrames

/-! The central equation determines the ambient quotient map.
Direct image is used only on the kernel side. The final epimorphism
follows from the composite, the actual restriction to the closed image. -/
namespace EPI.ExtRow.Thickening
open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open BiranII.NativeClosedLineDiagram BiranII.NativeClosedIdealLineExact
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (i : Y ⟶ X) (j : Z ⟶ Y)
  {ε : Γ(X, ⊤)} (T : Thickening ε (central i)) (p : T.p = quotient i)
  (M : InvertibleSheaf X) (s : line Y ⟶ (pullback i).obj M.obj)

theorem frames_line : HasNativeCofinalFrames M.obj := by
  obtain ⟨ι,V,hV,e⟩ :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp M.property
  intro U x hx
  obtain ⟨a,ha⟩ := Opens.mem_iSup.mp (hV.iSup_eq_top.ge (Set.mem_univ x))
  obtain ⟨b⟩ := e a
  exact ⟨V a ⊓ U,inf_le_right,⟨ha,hx⟩,
    ⟨restrictNativeFrame M.obj (homOfLE inf_le_left) b⟩⟩

abbrev cutInTotal := (j ≫ i).ker

def lift_equation : central i ⟶ M.obj ⊗ central i :=
  (pushforward i).map s ≫ (projection i M).inv

include p in
theorem central_equation [IsClosedImmersion i] [IsClosedImmersion j]
    (z : s ≫ nativePushPullLineUnit j ((pullback i).obj M.obj) = 0)
    (h : (ShortComplex.mk s (nativePushPullLineUnit j ((pullback i).obj M.obj)) z).ShortExact) :
    ∃ q : M.obj ⊗ central i ⟶ nativePushPullLine (cutInTotal i j).subschemeι M.obj,
      (T.overLine M).p ≫ q = nativePushPullLineUnit (cutInTotal i j).subschemeι M.obj ∧
      ∃ w, (ShortComplex.mk (lift_equation i M s) q w).ShortExact := by
  let v := nativePushPullLineUnit j ((pullback i).obj M.obj)
  let l := projection i M
  let u := nativePushPullLineUnit (cutInTotal i j).subschemeι M.obj
  let S := ShortComplex.mk s v z
  have hm : Mono s := h.mono_f
  let G := pushforward i
  have hs : (S.map G).Exact :=
    h.exact.map_of_mono_of_preservesKernel G hm inferInstance
  obtain ⟨e,he⟩ := push_cut i j M.obj
  let q := l.hom ≫ G.map v ≫ e.hom
  have eq : (T.overLine M).p ≫ q = u := by
    unfold q l
    rw [← Category.assoc,line_reduction i M T p]
    exact he
  obtain ⟨_,hE⟩ := actual_native_closed_ideal_line_shortExact (cutInTotal i j) M.obj
    (frames_line M)
  have hu : Epi u := hE.epi_g
  have ep : Epi q := @epi_of_epi_fac _ _ _ _ _ _ _ _ hu eq
  exact ⟨q,eq,exact_transport (G.map s) (G.map v) (S.map G).zero hs l e ep⟩

end
end EPI.ExtRow.Thickening
