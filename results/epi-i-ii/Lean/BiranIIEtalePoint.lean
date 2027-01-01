import BiranIIEtale

/-! The tangent uniqueness on all K-points also follows from the
    infinitesimal lifting criterion. -/
namespace BiranII
noncomputable section
universe u
variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
  (p : A →ₐ[K] K) (δ : A →ₗ[K] K) (h : pointRule p δ)

include h in
theorem point_one : δ 1 = 0 := by
  have e := h 1 1
  rw [one_mul,map_one p,mul_one,one_mul] at e
  exact add_left_cancel ((add_zero (δ 1)).trans e) |>.symm

def jetPoint (h : pointRule p δ) : A →ₐ[K] TrivSqZeroExt K K where
  toFun t := (p t,δ t)
  map_zero' := TrivSqZeroExt.ext (map_zero p) (map_zero δ)
  map_one' := TrivSqZeroExt.ext (map_one p) (point_one p δ h)
  map_add' a b := TrivSqZeroExt.ext (map_add p a b) (map_add δ a b)
  map_mul' a b := TrivSqZeroExt.ext (map_mul p a b) ((h a b).trans (add_comm _ _))
  commutes' c := by
    apply TrivSqZeroExt.ext
    · exact p.commutes c
    · change δ (algebraMap K A c) = 0
      rw [Algebra.algebraMap_eq_smul_one,map_smul,point_one p δ h,smul_zero]

theorem etale_point {x y : A} (e : etaleCoordinates K x y) :
    tangentTest p x y := by
  intro d hd hx hy t
  let f := jetPoint p d hd
  let g := (TrivSqZeroExt.inlAlgHom K K K).comp p
  have eq : f = g := (dual_lift e p 0 0).unique
    ⟨fun _ => rfl, TrivSqZeroExt.ext rfl hx, TrivSqZeroExt.ext rfl hy⟩
    ⟨fun _ => rfl,rfl,rfl⟩
  exact congrArg (fun h : A →ₐ[K] TrivSqZeroExt K K => (h t).snd) eq

theorem chart_of_etale {x y : A} (e : etaleCoordinates K x y) :
    ∃ c : LocalCoordinates K A, c.x = x ∧ c.y = y := by
  obtain ⟨D,hD,hDx,hDy⟩ := etale_derivation e 1 0
  obtain ⟨E,hE,hEx,hEy⟩ := etale_derivation e 0 1
  exact ⟨⟨x,y,D,E,hD,hE,hDx,hDy,hEx,hEy,fun q => etale_point q e⟩,rfl,rfl⟩
end
end BiranII
