import BiranIINativeSelectedLineGroundComparison

namespace BiranII.NativeSelectedMarkAmbientRectangle
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
universe u

theorem actual_native_selected_mark_ambient_rectangle
    {K Q E F X V Z T B W : Scheme.{u}}
    (α : Q ⟶ K) (s : K ⟶ E) (iE : E ⟶ W) (r : Q ⟶ W)
    (mSel : Q ⟶ B) (eS : B ⟶ V) (mOwn : K ⟶ V)
    (vE : V ⟶ F) (mZero : K ⟶ F) (fCut : F ⟶ X)
    (qE : E ⟶ X) (eV : V ⟶ X) (pX : X ⟶ Z) (l : Z ⟶ T)
    (m : W ⟶ Z) (graph : W ⟶ T)
    (c : B ⟶ T)
    (hα : α ≫ (s ≫ iE) = r)
    (hSel : mSel ≫ eS = α ≫ mOwn)
    (hOwn : mOwn ≫ vE = mZero)
    (hZero : mZero ≫ fCut = s ≫ qE)
    (hV : vE ≫ fCut = eV)
    (hQ : qE ≫ pX = iE ≫ m)
    (hG : m ≫ l = graph)
    (hC : c = (eS ≫ eV) ≫ (pX ≫ l)) :
    mSel ≫ c = r ≫ graph := by
  calc
    mSel ≫ c = ((mSel ≫ eS) ≫ eV) ≫ (pX ≫ l) := by
      rw [hC]
      simp only [Category.assoc]
    _ = ((α ≫ mOwn) ≫ (vE ≫ fCut)) ≫ (pX ≫ l) := by rw [hSel, ← hV]
    _ = (α ≫ (mZero ≫ fCut)) ≫ (pX ≫ l) := by
      rw [← hOwn]
      simp only [Category.assoc]
    _ = (α ≫ (s ≫ qE)) ≫ (pX ≫ l) := by rw [hZero]
    _ = (α ≫ s) ≫ ((qE ≫ pX) ≫ l) := by simp only [Category.assoc]
    _ = (α ≫ (s ≫ iE)) ≫ (m ≫ l) := by rw [hQ]; simp only [Category.assoc]
    _ = r ≫ graph := by rw [hα,hG]

end BiranII.NativeSelectedMarkAmbientRectangle
