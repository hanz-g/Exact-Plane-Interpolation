import EPIActualOpenNativeCofinalExceptionalFrames
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

/-! Change the horizontal factor of a true native product frame on the
closed overlap after pullback. This compares the actual frames, not
a proposed lift of a residue unit into the ambient scheme. -/
noncomputable section
namespace EPI.ActualNativeProductFrameReplacement
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open EPI.ActualOpenDualFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
universe u

private abbrev O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def replaceNativeProductHorizontalFrame {X : Scheme.{u}} {A B : X.Modules}
    (a c : O X ≅ A) (b : O X ≅ B) : O X ≅ B :=
  (c ≪≫ a.symm) ≪≫ b

theorem actual_native_product_frame_replacement_transition
    {X : Scheme.{u}} {A B : X.Modules}
    (a₀ a₁ c₀ c₁ : O X ≅ A) (b₀ b₁ : O X ≅ B)
    (z r d : Γ(X,⊤))
    (ha : a₁.hom = (O X).globalSectionsSmul r ≫ a₀.hom)
    (hc : c₁.hom = (O X).globalSectionsSmul d ≫ c₀.hom)
    (hb : b₁.hom = (O X).globalSectionsSmul (z*r) ≫ b₀.hom) :
    (replaceNativeProductHorizontalFrame a₁ c₁ b₁).hom =
      (O X).globalSectionsSmul (z*d) ≫ (replaceNativeProductHorizontalFrame a₀ c₀ b₀).hom := by
  let S : Γ(X,⊤) → (O X ⟶ O X) := (O X).globalSectionsSmul
  let m₀ := (c₀ ≪≫ a₀.symm).hom
  let m₁ := (c₁ ≪≫ a₁.symm).hom
  have h₀ : m₀ ≫ a₀.hom = c₀.hom := by
    change (c₀.hom ≫ a₀.inv) ≫ a₀.hom = c₀.hom
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have h₁ : m₁ ≫ a₁.hom = c₁.hom := by
    change (c₁.hom ≫ a₁.inv) ≫ a₁.hom = c₁.hom
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have hmul (u v : Γ(X,⊤)) : S (u*v) = S u ≫ S v :=
    (congrArg S (mul_comm u v)).trans (globalSectionsSmul_mul (O X) v u)
  have hM : m₁ ≫ S r = S d ≫ m₀ := by
    apply (cancel_mono a₀.hom).mp
    calc
      (m₁ ≫ S r) ≫ a₀.hom = m₁ ≫ a₁.hom :=
        (Category.assoc _ _ _).trans (congrArg (fun f => m₁ ≫ f) ha.symm)
      _ = c₁.hom := h₁
      _ = S d ≫ c₀.hom := hc
      _ = (S d ≫ m₀) ≫ a₀.hom :=
        (congrArg (fun f => S d ≫ f) h₀.symm).trans (Category.assoc _ _ _).symm
  change m₁ ≫ b₁.hom = S (z*d) ≫ (m₀ ≫ b₀.hom)
  calc
    m₁ ≫ b₁.hom = m₁ ≫ S (z*r) ≫ b₀.hom := congrArg (fun f => m₁ ≫ f) hb
    _ = (m₁ ≫ S z) ≫ S r ≫ b₀.hom := by rw [hmul]; simp only [Category.assoc]
    _ = (S z ≫ m₁) ≫ S r ≫ b₀.hom :=
      congrArg (fun k => k ≫ S r ≫ b₀.hom) (globalSectionsSmul_naturality m₁ z).symm
    _ = S z ≫ (m₁ ≫ S r) ≫ b₀.hom := by simp only [Category.assoc]
    _ = S (z*d) ≫ (m₀ ≫ b₀.hom) := by rw [hM,hmul]; simp only [Category.assoc]

universe u₁ u₂ v₁ v₂

private theorem frame_replacement_functorial
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) {O A B : C} {O' A' B' : D} (e : O' ≅ F.obj O)
    (dA : F.obj A ≅ A') (dB : F.obj B ≅ B')
    (a c : O ≅ A) (b : O ≅ B) :
    e ≪≫ F.mapIso ((c ≪≫ a.symm) ≪≫ b) ≪≫ dB =
      (((e ≪≫ F.mapIso c ≪≫ dA) ≪≫ (e ≪≫ F.mapIso a ≪≫ dA).symm) ≪≫
        (e ≪≫ F.mapIso b ≪≫ dB)) := by
  apply Iso.ext
  change e.hom ≫ F.map ((c.hom ≫ a.inv) ≫ b.hom) ≫ dB.hom =
    ((e.hom ≫ F.map c.hom ≫ dA.hom) ≫ ((dA.inv ≫ F.map a.inv) ≫ e.inv)) ≫
      (e.hom ≫ F.map b.hom ≫ dB.hom)
  simp only [Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc]

theorem actual_native_product_frame_replacement_restrict
    {X : Scheme.{u}} {A B : X.Modules} {T U : X.Opens} (f : T ⟶ U)
    (a c : O U.toScheme ≅ A.restrict U.ι) (b : O U.toScheme ≅ B.restrict U.ι) :
    restrictNativeFrame B f (replaceNativeProductHorizontalFrame a c b) =
      replaceNativeProductHorizontalFrame (restrictNativeFrame A f a)
        (restrictNativeFrame A f c) (restrictNativeFrame B f b) := by
  let i := X.homOfLE (leOfHom f)
  exact frame_replacement_functorial (restrictFunctor i) (restrictUnitIso i).symm
    (nativeOpenRestrictComparison A f) (nativeOpenRestrictComparison B f) a c b

end EPI.ActualNativeProductFrameReplacement
