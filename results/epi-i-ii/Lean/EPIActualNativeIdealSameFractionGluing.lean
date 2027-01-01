import EPIActualNativeIdealSameFractionAffine

/-! If the same two native sections have one common fraction on cofinal
actual affine opens, the fraction is a single global frame of the
actual ideal module. The equality stays inside the original line. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
set_option autoImplicit false
namespace EPI.ActualNativeIdealSameFraction
open EPI.ActualModulePointwiseLift
universe u
variable {X : Scheme.{u}}
private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem native_ideal_frame_of_cofinal_same_fraction {M : X.Modules}
    (D : X.IdealSheafData) (F C : O X ⟶ M)
    (h : ∀ (U : X.Opens) (x : U), ∃ (V : X.affineOpens) (_ : V.val ≤ U), x.val ∈ V.val ∧
      ∃ (a w : Γ(X,V.val)) (v : Γ(M,V.val)),
        Function.Injective (fun r : Γ(X,V.val) => r • v) ∧
        IsRegular a ∧ IsRegular w ∧ D.ideal V = Ideal.span (Set.singleton w) ∧
        F.app V.val (1 : Γ(X,V.val)) = (a*w) • v ∧
        C.app V.val (1 : Γ(X,V.val)) = a • v) :
    ∃ e : O X ≅ D.sheaf, e.hom ≫ D.sheafι ≫ C = F := by
  let g : D.sheaf ⟶ M := D.sheafι ≫ C
  have H (U : X.Opens) (x : U) : ∃ (V : X.Opens) (_ : V ⟶ U), x.val ∈ V ∧
      Function.Injective (F.app V) ∧ Function.Injective (g.app V) ∧
      Set.range (F.app V) = Set.range (g.app V) := by
    obtain ⟨V,hVU,hx,a,w,v,hv,ha,hw,hD,hF,hC⟩ := h U x
    exact ⟨V.val,homOfLE hVU,hx,same_fraction_affine_native_images D F C V a w v hv ha hw hD hF hC⟩
  have hF (U : X.Opens) : Function.Injective (F.app U) :=
    native_app_injective_of_locally_injective F (fun U x => by
      obtain ⟨V,j,hx,hV,_,_⟩ := H U x
      exact ⟨V,j,hx,hV⟩) U
  have hG (U : X.Opens) : Function.Injective (g.app U) :=
    native_app_injective_of_locally_injective g (fun U x => by
      obtain ⟨V,j,hx,_,hV,_⟩ := H U x
      exact ⟨V,j,hx,hV⟩) U
  change ∃ e : O X ≅ D.sheaf, e.hom ≫ g = F
  refine native_iso_of_mutual_local_image F g hF hG ?_ ?_
  · intro U s x
    obtain ⟨V,j,hx,_,_,he⟩ := H U x
    let t : Γ(O X,V) := (O X).presheaf.map j.op s
    have hm : F.app V t ∈ Set.range (g.app V) :=
      (congrArg (fun S : Set Γ(M,V) => F.app V t ∈ S) he).mp ⟨t,rfl⟩
    obtain ⟨w,hw⟩ := hm
    exact ⟨V,j,hx,w,hw.trans (ConcreteCategory.congr_hom (F.mapPresheaf.naturality j.op) s)⟩
  · intro U s x
    obtain ⟨V,j,hx,_,_,he⟩ := H U x
    let t : Γ(D.sheaf,V) := D.sheaf.presheaf.map j.op s
    have hm : g.app V t ∈ Set.range (F.app V) :=
      (congrArg (fun S : Set Γ(M,V) => g.app V t ∈ S) he.symm).mp ⟨t,rfl⟩
    obtain ⟨w,hw⟩ := hm
    exact ⟨V,j,hx,w,hw.trans (ConcreteCategory.congr_hom (g.mapPresheaf.naturality j.op) s)⟩

end EPI.ActualNativeIdealSameFraction
