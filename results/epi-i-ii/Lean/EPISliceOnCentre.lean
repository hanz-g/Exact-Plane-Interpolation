import EPILineSliceNaturality

/-! A direction of the fixed family and the intrinsic obstruction to
lifting a given section in that direction. All identifications of the
central line are induced by the given isomorphism upstairs. -/
namespace EPI.ExtRow
open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf)
open EPI.ActualNormalConnecting Thickening
open scoped AlgebraicGeometry
set_option autoImplicit false
noncomputable section
universe u v w
variable {X Y Z : Scheme.{u}} {i : Z ⟶ X}

def onFibre (f : Y ⟶ X) (j : Z ⟶ Y) (h : j ≫ f = i)
    (M : InvertibleSheaf X) (N : InvertibleSheaf Y) (e : (pullback f).obj M.obj ≅ N.obj) :
    (pullback i).obj M.obj ≅ (pullback j).obj N.obj :=
  eqToIso (congrArg (fun p => (pullback p).obj M.obj) h.symm) ≪≫
    (pullbackComp j f).symm.app M.obj ≪≫ (pullback j).mapIso e

abbrev directionClass (j : Z ⟶ Y) {ε : Γ(Y,⊤)} (T : Thickening ε (central j))
    (N : InvertibleSheaf Y) {L : Z.Modules} (e : L ≅ (pullback j).obj N.obj)
    (a : unitLine Z ⟶ L) :=
  onCentre (T.overLine N) (under j N (a ≫ e.hom)) j (restrictLine j N ≫ e.inv)

variable {k : Type u} [Field k] [Z.Over (Spec (CommRingCat.of k))]
  {V : Type v} [AddCommGroup V] [Module k V] {ι : Type w}
  (M : InvertibleSheaf X) (a : unitLine Z ⟶ (pullback i).obj M.obj)
  {s : ι → Γ(X,⊤)} {t : ι → V →ₗ[k] k}

theorem into_slice [IsClosedImmersion i]
    (gen : i.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range s)))
    {v : V} (f : Y ⟶ X) (j : Z ⟶ Y) (h : j ≫ f = i)
    {ε : Γ(Y,⊤)} (T : Thickening ε (central j)) (hp : T.p = quotient j)
    (N : InvertibleSheaf Y) (e : (pullback f).obj M.obj ≅ N.obj)
    (c : ι → Γ(Y,⊤)) (hs : ∀ l, f.appTop (s l) = c l * ε)
    (hc : ∀ l, j.appTop (c l) = baseRingToGlobalSections k Z (t l v)) :
    InSlice i (lineRow i M) (under i M a) (𝟙 _) s t v
      (directionClass j T N (onFibre f j h M N e) a) := by
  subst i
  obtain ⟨d,gd,hd⟩ := line_generators (j ≫ f) M s gen
  obtain ⟨φ,hφ⟩ := extend_parameter f (lineRow (j ≫ f) M) (T.overLine N) e.hom s d gd hd
    (T.parameter_line N) hs
  let z := onFibre f j rfl M N e
  have hz : fibreMap f j M N φ.τ₂ = z.hom := by
    change fibreMap f j M N (show (pullback f).obj M.obj ⟶ N.obj from φ.τ₂) = _
    erw [hφ]
    unfold z onFibre
    simp only [Iso.trans_hom,eqToIso.hom,eqToHom_refl,Category.id_comp]
    rfl
  refine ⟨Y,f,j,rfl,_,T.overLine N,_,φ,restrictLine j N ≫ z.inv,ε,c,?_,?_,
    T.parameter_line N,hs,hc,rfl⟩
  · exact (under_right f j M N T hp φ a).trans (by rw [hz]; rfl)
  · have hz' := read_projection f j M N T hp φ
    rw [hz] at hz'
    rw [eqToHom_refl,Category.id_comp]
    exact (show alongTower f j _ _ = alongTower f j (restrictLine j N)
      (φ.τ₂ ≫ (T.overLine N).p) ≫ z.inv by unfold alongTower; simp only [Category.assoc]; rfl).trans
        ((congrArg (· ≫ z.inv) hz').trans z.hom_inv_id)

end
end EPI.ExtRow
