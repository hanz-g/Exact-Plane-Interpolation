import EPIActualIdealRegularAffineFrame
import EPIActualNativeModuleCommonImage

/-! Local image comparison for an actual ideal module inside the same
line. Read both arrows at one common generator; if F = C*w and w
generates the ideal, the two actual native images coincide. This
lemma does not require a frame for the ideal to have been glued. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
namespace EPI.ActualNativeIdealSameFraction
universe u
variable {X : Scheme.{u}}
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

private theorem map_unit_value_mul {M : X.Modules} (g : O X ⟶ M)
    (V : X.Opens) (b : Γ(X,V)) :
    g.app V b = b • g.app V (1 : Γ(X,V)) := by
  have h : b • (1 : Γ(X,V)) = b := mul_one b
  exact (congrArg (fun r : Γ(X,V) => g.app V r) h).symm.trans
    (Scheme.Modules.Hom.app_smul g b (1 : Γ(X,V)))

theorem same_fraction_affine_native_images {M : X.Modules} (D : X.IdealSheafData)
    (F C : O X ⟶ M) (V : X.affineOpens) (a w : Γ(X,V.val)) (v : Γ(M,V.val))
    (hv : Function.Injective (fun r : Γ(X,V.val) => r • v))
    (ha : IsRegular a) (hw : IsRegular w)
    (hD : D.ideal V = Ideal.span (Set.singleton w))
    (hF : F.app V.val (1 : Γ(X,V.val)) = (a*w) • v)
    (hC : C.app V.val (1 : Γ(X,V.val)) = a • v) :
    Function.Injective (F.app V.val) ∧
      Function.Injective ((D.sheafι ≫ C).app V.val) ∧
      Set.range (F.app V.val) = Set.range ((D.sheafι ≫ C).app V.val) := by
  let R := Γ(X,V.val)
  let z : Γ(D.sheaf,V.val) := EPI.ActualIdealRegularFrame.generatorSection D V w hD
  let read (s : Γ(D.sheaf,V.val)) : R :=
    Scheme.Modules.Hom.app (X := X) D.sheafι V.val s
  have hz : read z = w := D.sheafι_app_sectionMk w _
  have hs (r : R) : F.app V.val r = ((a*w)*r) • v := by
    rw [map_unit_value_mul F V.val r,hF,smul_smul,mul_comm r (a*w)]
  have ht (r : R) : C.app V.val r = (a*r) • v := by
    rw [map_unit_value_mul C V.val r,hC,smul_smul,mul_comm r a]
  have hgt (s : Γ(D.sheaf,V.val)) :
      (D.sheafι ≫ C).app V.val s = (a*read s) • v :=
    (show (D.sheafι ≫ C).app V.val s = C.app V.val (read s) from rfl).trans (ht (read s))
  refine ⟨?_,?_,?_⟩
  · intro r s hrs
    exact (ha.mul hw).left (hv ((hs r).symm.trans (hrs.trans (hs s))))
  · intro r s hrs
    exact D.sheafι_app_injective V.val
      (ha.left (hv ((hgt r).symm.trans (hrs.trans (hgt s)))))
  · ext s
    constructor
    · rintro ⟨r,rfl⟩
      let r₀ : R := r
      have hr : read (r₀ • z) = w*r₀ :=
        (Scheme.Modules.Hom.app_smul D.sheafι r₀ z).trans
          ((congrArg (fun x : R => r₀*x) hz).trans (mul_comm r₀ w))
      refine ⟨r₀ • z,?_⟩
      exact (hgt _).trans ((congrArg (fun t : R => (a*t) • v) hr).trans
        ((congrArg (fun t : R => t • v) (mul_assoc a w r₀).symm).trans (hs r₀).symm))
    · rintro ⟨s,rfl⟩
      have hm : read s ∈ D.ideal V :=
        (congrArg (fun P : Ideal R => read s ∈ P) (D.sections_eq_ideal V)).mp
          (D.sheafι_app_mem V.val s)
      rw [hD] at hm
      obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hm
      refine ⟨r,(hs r).trans ?_⟩
      have he : (a*w)*r = a*read s := (mul_assoc a w r).trans
        (congrArg (fun t : R => a*t) ((mul_comm w r).trans hr))
      exact (congrArg (fun t : R => t • v) he).trans (hgt s).symm

end EPI.ActualNativeIdealSameFraction
