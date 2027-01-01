import BiranIINativeConstantBundlePointFrame

/-! The actual quotient bundle on a parameter scheme is evaluated
on the canonical constant source at its field-valued section. These
maps are compatible both with fixed source linear maps and with
projections between parameter schemes. No equality of kernels or
choice of pointwise trivializations is assumed. -/
namespace BiranII.NativeConstantPointTest
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open BiranII.NativeConstantBundlePointFrame
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u

theorem nativeConstantFibreNatIso_inv_app
    {R : CommRingCat.{u}} {T : Scheme.{u}} {p : T ⟶ Spec R}
    {q : Spec R ⟶ T} (h : q ≫ p = 𝟙 (Spec R)) (V : ModuleCat.{u} R) :
    (nativeConstantFibreNatIso h).inv.app V =
      (tilde.toTildeΓNatIso (R := R)).hom.app V ≫
        (moduleSpecΓFunctor (R := R)).map ((pullbackCompIsoId h).inv.app ((tilde.functor R).obj V)) := by
  let U := (tilde.functor R).obj V
  let G := moduleSpecΓFunctor (R := R)
  let α : V ⟶ G.obj U := (tilde.toTildeΓNatIso (R := R)).hom.app V
  let b := (pullbackCompIsoId h).inv.app U
  change α ≫ G.map (𝟙 U ≫ b) = α ≫ G.map b
  exact congrArg (fun v => α ≫ G.map v) (Category.id_comp b)

/-- Actual linear test on the original ground module. -/
def nativeConstantPointTestHom
    {R : CommRingCat.{u}} {T : Scheme.{u}} {p : T ⟶ Spec R}
    {q : Spec R ⟶ T} (h : q ≫ p = 𝟙 (Spec R))
    {V : ModuleCat.{u} R} {Q : T.Modules}
    (a : (Scheme.Modules.pullback p).obj ((tilde.functor R).obj V) ⟶ Q) :
    V ⟶ (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pullback q).obj Q) :=
  (nativeConstantFibreNatIso h).inv.app V ≫
    (moduleSpecΓFunctor (R := R)).map ((Scheme.Modules.pullback q).map a)

/-- Following a fixed ground map first and then the physical point
test is literally the corresponding composite on ground modules. -/
theorem actual_native_constant_point_test_precompose
    {R : CommRingCat.{u}} {T : Scheme.{u}} {p : T ⟶ Spec R}
    {q : Spec R ⟶ T} (h : q ≫ p = 𝟙 (Spec R))
    {V W : ModuleCat.{u} R} (f : V ⟶ W) {Q : T.Modules}
    (a : (Scheme.Modules.pullback p).obj ((tilde.functor R).obj W) ⟶ Q) :
    nativeConstantPointTestHom h
      ((Scheme.Modules.pullback p).map ((tilde.functor R).map f) ≫ a) =
    f ≫ nativeConstantPointTestHom h a := by
  let P := Scheme.Modules.pullback p
  let H := Scheme.Modules.pullback q ⋙ moduleSpecΓFunctor (R := R)
  let b := P.map ((tilde.functor R).map f)
  let v := (nativeConstantFibreNatIso h).inv.app V
  let w := (nativeConstantFibreNatIso h).inv.app W
  have hNat : f ≫ w = v ≫ H.map b :=
    (nativeConstantFibreNatIso h).inv.naturality f
  have hMap : H.map (b ≫ a) = H.map b ≫ H.map a := H.map_comp b a
  change v ≫ H.map (b ≫ a) = f ≫ (w ≫ H.map a)
  calc
    v ≫ H.map (b ≫ a) = v ≫ (H.map b ≫ H.map a) :=
      congrArg (fun x => v ≫ x) hMap
    _ = (v ≫ H.map b) ≫ H.map a := (Category.assoc _ _ _).symm
    _ = (f ≫ w) ≫ H.map a := congrArg (fun x => x ≫ H.map a) hNat.symm
    _ = f ≫ (w ≫ H.map a) := Category.assoc _ _ _

/-- The actual same test on a pulled-back parameter scheme, with
the canonical constant source. -/
def nativePullbackPointTest
    {R : CommRingCat.{u}} {S T : Scheme.{u}} {p : S ⟶ Spec R}
    {p' : T ⟶ Spec R} {m : T ⟶ S} (hm : m ≫ p = p')
    {V : ModuleCat.{u} R} {Q : S.Modules}
    (a : (Scheme.Modules.pullback p).obj ((tilde.functor R).obj V) ⟶ Q) :
    (Scheme.Modules.pullback p').obj ((tilde.functor R).obj V) ⟶ (Scheme.Modules.pullback m).obj Q :=
  (Scheme.Modules.pullbackComp m p ≪≫ Scheme.Modules.pullbackCongr hm).inv.app ((tilde.functor R).obj V) ≫
    (Scheme.Modules.pullback m).map a

/-- On the same actual point, the test from the total parameter
space equals the corresponding individual test through the actual
pullback comparison on the quotient bundle. -/
theorem actual_native_constant_point_test_pullback
    {R : CommRingCat.{u}} {S T : Scheme.{u}}
    {p : S ⟶ Spec R} {p' : T ⟶ Spec R} {m : T ⟶ S}
    {r : Spec R ⟶ T} (hm : m ≫ p = p') (hr : r ≫ p' = 𝟙 (Spec R))
    (hs : (r ≫ m) ≫ p = 𝟙 (Spec R))
    {V : ModuleCat.{u} R} {Q : S.Modules}
    (a : (Scheme.Modules.pullback p).obj ((tilde.functor R).obj V) ⟶ Q) :
    nativeConstantPointTestHom hr (nativePullbackPointTest hm a) ≫
      (moduleSpecΓFunctor (R := R)).map ((Scheme.Modules.pullbackComp r m).hom.app Q) =
    nativeConstantPointTestHom hs a := by
  have hNat := (Scheme.Modules.pullbackComp r m).hom.naturality a
  simp only [Functor.comp_map] at hNat
  have hEq :
      (pullbackCompIsoId hr).inv.app ((tilde.functor R).obj V) ≫
        (Scheme.Modules.pullback r).map (nativePullbackPointTest hm a) ≫
        (Scheme.Modules.pullbackComp r m).hom.app Q =
      (pullbackCompIsoId hs).inv.app ((tilde.functor R).obj V) ≫
        (Scheme.Modules.pullback (r ≫ m)).map a := by
    simp only [nativePullbackPointTest,Functor.map_comp,Category.assoc]
    rw [hNat]
    simpa only [Category.assoc] using
      (congrArg (fun b => b ≫ (Scheme.Modules.pullback (r ≫ m)).map a)
        (actual_native_constant_fibre_composite_section hm hr hs ((tilde.functor R).obj V)))
  let U := (tilde.functor R).obj V
  let G := moduleSpecΓFunctor (R := R)
  let α : V ⟶ G.obj U := (tilde.toTildeΓNatIso (R := R)).hom.app V
  let b₁ := (pullbackCompIsoId hr).inv.app U
  let b₂ := (Scheme.Modules.pullback r).map (nativePullbackPointTest hm a)
  let b₃ := (Scheme.Modules.pullbackComp r m).hom.app Q
  let b₄ := (pullbackCompIsoId hs).inv.app U
  let b₅ := (Scheme.Modules.pullback (r ≫ m)).map a
  let v := (nativeConstantFibreNatIso hr).inv.app V
  let w := (nativeConstantFibreNatIso hs).inv.app V
  have hv : v = α ≫ G.map b₁ := nativeConstantFibreNatIso_inv_app hr V
  have hw : w = α ≫ G.map b₄ := nativeConstantFibreNatIso_inv_app hs V
  have hb : b₁ ≫ b₂ ≫ b₃ = b₄ ≫ b₅ := hEq
  have h₂₃ : G.map (b₂ ≫ b₃) = G.map b₂ ≫ G.map b₃ := G.map_comp b₂ b₃
  have h₁₂₃ : G.map (b₁ ≫ (b₂ ≫ b₃)) = G.map b₁ ≫ G.map (b₂ ≫ b₃) :=
    G.map_comp b₁ (b₂ ≫ b₃)
  have h₄₅ : G.map (b₄ ≫ b₅) = G.map b₄ ≫ G.map b₅ := G.map_comp b₄ b₅
  change (v ≫ G.map b₂) ≫ G.map b₃ = w ≫ G.map b₅
  calc
    (v ≫ G.map b₂) ≫ G.map b₃ = ((α ≫ G.map b₁) ≫ G.map b₂) ≫ G.map b₃ :=
      congrArg (fun x => (x ≫ G.map b₂) ≫ G.map b₃) hv
    _ = (α ≫ G.map b₁) ≫ (G.map b₂ ≫ G.map b₃) := Category.assoc _ _ _
    _ = α ≫ (G.map b₁ ≫ (G.map b₂ ≫ G.map b₃)) := Category.assoc _ _ _
    _ = α ≫ (G.map b₁ ≫ G.map (b₂ ≫ b₃)) :=
      congrArg (fun x => α ≫ (G.map b₁ ≫ x)) h₂₃.symm
    _ = α ≫ G.map (b₁ ≫ (b₂ ≫ b₃)) := congrArg (fun x => α ≫ x) h₁₂₃.symm
    _ = α ≫ G.map (b₄ ≫ b₅) := congrArg (fun x => α ≫ G.map x) hb
    _ = α ≫ (G.map b₄ ≫ G.map b₅) := congrArg (fun x => α ≫ x) h₄₅
    _ = (α ≫ G.map b₄) ≫ G.map b₅ := (Category.assoc _ _ _).symm
    _ = w ≫ G.map b₅ := congrArg (fun x => x ≫ G.map b₅) hw.symm

end
end BiranII.NativeConstantPointTest
