import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

/-! At an actual spatial double point, the derivative evaluated at the
rational point kills the square of its actual affine kernel by Leibniz.
A nonzero differential of the actual basis ratio therefore proves
linear independence of the two actual line sections on the doubled
point. No supplied jet rank or polynomial approximation. -/
namespace EPI.NativeLinePencilDoubleJet
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

theorem actual_native_double_point_ratio_coefficients_zero
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (p : Spec (.of k) ⟶ X) (U : X.affineOpens) (r : Γ(X,U.val))
    (hd : p.pullbackSections (X.relativeDifferentials k) U.val
      ((X.universalDerivation k).d r) ≠ 0)
    (a b : k)
    (h : (X.baseRingToStructurePresheaf k).app (op U.val) a +
      (X.baseRingToStructurePresheaf k).app (op U.val) b * r ∈ (p.ker^2).ideal U) :
    a = 0 ∧ b = 0 := by
  let I : Ideal Γ(X,U.val) := p.ker.ideal U
  let c : k →+* Γ(X,U.val) := ((X.baseRingToStructurePresheaf k).app (op U.val)).hom
  let f := (p.app U.val).hom
  let ev := p.pullbackSections (X.relativeDifferentials k) U.val
  let d := X.universalDerivation k
  let δ (x : Γ(X,U.val)) := ev (d.d x)
  have hF (x : Γ(X,U.val)) (hx : x ∈ I) : f x = 0 :=
    RingHom.mem_ker.mp ((p.ideal_ker_le U) hx)
  have hAdd (x y : Γ(X,U.val)) : δ (x+y) = δ x+δ y :=
    (congrArg ev (map_add (d.d (X := op U.val)) x y)).trans
      (map_add ev (d.d x) (d.d y))
  have hMul (x y : Γ(X,U.val)) : δ (x*y) = f x • δ y + f y • δ x := by
    change ev (d.d (x*y)) = f x • ev (d.d y) + f y • ev (d.d x)
    calc
      ev (d.d (x*y)) = ev (x • d.d y + y • d.d x) := congrArg ev (d.d_mul x y)
      _ = ev (x • d.d y) + ev (y • d.d x) := map_add ev _ _
      _ = f x • ev (d.d y) + f y • ev (d.d x) :=
        congrArg₂ (· + ·) (ev.map_smulₛₗ x (d.d y)) (ev.map_smulₛₗ y (d.d x))
  have hC (t : k) : δ (c t) = 0 := by
    change ev (d.d ((X.baseRingToStructurePresheaf k).app (op U.val) t)) = 0
    exact (congrArg ev (d.d_app t)).trans (map_zero ev)
  have hkill (x : Γ(X,U.val)) (hx : x ∈ I^2) : δ x = 0 := by
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      rw [hMul,hF u hu,hF v hv,zero_smul,zero_smul,add_zero]
    · intro u v hu hv
      rw [hAdd,hu,hv,add_zero]
  have hz : c a + c b * r ∈ I^2 := by
    rw [pow_two, Scheme.IdealSheafData.ideal_mul] at h
    change c a + c b * r ∈ I * I at h
    rw [pow_two]
    exact h
  have hdiff := hkill (c a+c b*r) hz
  rw [hAdd,hMul,hC a,hC b,smul_zero,add_zero,zero_add] at hdiff
  have hb : b = 0 := by
    by_contra hbn
    have hu : IsUnit (f (c b)) := (isUnit_iff_ne_zero.mpr hbn).map (f.comp c)
    exact hd (hu.smul_eq_zero.mp hdiff)
  have haI : c a ∈ I := by
    have hle : I^2 ≤ I := Ideal.pow_le_self two_ne_zero
    have hh := hle hz
    rwa [hb,map_zero,zero_mul,add_zero] at hh
  have ha : a = 0 := by
    by_contra han
    have hu : IsUnit (f (c a)) := (isUnit_iff_ne_zero.mpr han).map (f.comp c)
    have he : f (c a) • δ r = 0 := by rw [hF (c a) haI,zero_smul]
    exact hd (hu.smul_eq_zero.mp he)
  exact ⟨ha,hb⟩

theorem actual_native_line_pencil_double_jet_coefficients_zero
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (p : Spec (.of k) ⟶ X) (U : X.affineOpens)
    (L : InvertibleSheaf X) (s₀ s₁ : Γ(L.obj,⊤))
    (r : Γ(X,U.val)) (hGen : U.val ≤ L.obj.nonvanishingLocus s₀)
    (hRatio : r • L.obj.presheaf.map U.val.leTop.op s₀ =
      L.obj.presheaf.map U.val.leTop.op s₁)
    (hd : p.pullbackSections (X.relativeDifferentials k) U.val
      ((X.universalDerivation k).d r) ≠ 0) :
    let j := (p.ker^2).subschemeι
    ∀ a b : k, j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge
      (a • s₀ + b • s₁) = 0 → a = 0 ∧ b = 0 := by
  let J := p.ker^2
  let j := J.subschemeι
  let V := j ⁻¹ᵁ U.val
  let s := L.obj.presheaf.map U.val.leTop.op s₀
  let t := L.obj.presheaf.map U.val.leTop.op s₁
  let c : k →+* Γ(X,U.val) := ((X.baseRingToStructurePresheaf k).app (op U.val)).hom
  let ev := j.pullbackSections L.obj U.val
  have hs : U.val ≤ L.obj.nonvanishingLocus s := by
    dsimp only [s]
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact le_inf le_rfl hGen
  let : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible J.subscheme
    ((Scheme.Modules.pullback j).obj L.obj) :=
      inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible J.subscheme
        ((InvertibleSheaf.pullback j).obj L).obj)
  have hs' : V ≤ ((Scheme.Modules.pullback j).obj L.obj).nonvanishingLocus (ev s) := by
    change V ≤ ((Scheme.Modules.pullback j).obj L.obj).nonvanishingLocus
      (j.pullbackSections L.obj U.val s)
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections]
    exact fun x hx => (j.mem_preimage).mpr (hs ((j.mem_preimage).mp hx))
  have hInj := Scheme.Modules.injective_smul_of_le_nonvanishingLocus hs'
  have hRes (a : k) (w : Γ(L.obj,⊤)) :
      L.obj.presheaf.map U.val.leTop.op (a • w) =
        c a • L.obj.presheaf.map U.val.leTop.op w :=
    (congrArg (L.obj.presheaf.map U.val.leTop.op)
      (Scheme.Modules.base_smul_globalSections_eq_baseRingToStructurePresheaf_smul k X L.obj a w)).trans
        (Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul k L.obj U.val.leTop a w)
  change ∀ a b : k, j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge
    (a • s₀ + b • s₁) = 0 → a = 0 ∧ b = 0
  intro a b h
  let x : Γ(L.obj,⊤) := a • s₀ + b • s₁
  have hloc : L.obj.presheaf.map U.val.leTop.op x = (c a + c b*r) • s := by
    calc
      _ = c a • s + c b • t :=
        (map_add (L.obj.presheaf.map U.val.leTop.op).hom (a • s₀) (b • s₁)).trans
          (congrArg₂ (· + ·) (hRes a s₀) (hRes b s₁))
      _ = _ := by rw [show t = r • s from hRatio.symm,← mul_smul,← add_smul]
  have hv : ev (L.obj.presheaf.map U.val.leTop.op x) = 0 := by
    calc
      _ = j.pullbackSectionsLE L.obj U.val V le_rfl (L.obj.presheaf.map U.val.leTop.op x) :=
        (j.pullbackSectionsLE_self L.obj U.val (L.obj.presheaf.map U.val.leTop.op x)).symm
      _ = j.pullbackSectionsLE L.obj ⊤ V (V.leTop.le.trans j.preimage_top.ge) x :=
        j.pullbackSectionsLE_map L.obj ⊤ V (V.leTop.le.trans j.preimage_top.ge) U.val.leTop le_rfl x
      _ = ((Scheme.Modules.pullback j).obj L.obj).presheaf.map V.leTop.op
          (j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge x) :=
        (j.presheaf_map_pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge V.leTop x).symm
      _ = 0 :=
        (congrArg (((Scheme.Modules.pullback j).obj L.obj).presheaf.map V.leTop.op)
          (show j.pullbackSectionsLE L.obj ⊤ ⊤ j.preimage_top.ge x = 0 from h)).trans
          (map_zero (((Scheme.Modules.pullback j).obj L.obj).presheaf.map V.leTop.op).hom)
  have hzm : (j.app U.val).hom (c a+c b*r) • ev s = 0 :=
    ((ev.map_smulₛₗ (c a+c b*r) s).symm.trans ((congrArg ev hloc).symm.trans hv))
  have hz : (j.app U.val).hom (c a+c b*r) = 0 :=
    hInj (hzm.trans (zero_smul _ _).symm)
  have hzI : c a+c b*r ∈ J.ideal U := by
    rw [← J.ker_subschemeι_app U]
    exact RingHom.mem_ker.mpr hz
  exact actual_native_double_point_ratio_coefficients_zero k p U r hd a b hzI

end
end EPI.NativeLinePencilDoubleJet
