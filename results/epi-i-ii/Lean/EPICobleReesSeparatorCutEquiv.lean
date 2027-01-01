import EPICobleReesSeparatorCutComparisons
import EPICobleReesSeparatorCutExt

/-! Both composites on the actual separator-localized degree-zero
charts are identities, by the checked coefficient uniqueness. -/
namespace EPI.CobleReesSeparatorCut
open BiranII
noncomputable section

universe u
variable {R : Type u} [CommRing R] [IsDomain R]
variable {I P : Ideal R} {a : actualReesIndex I} {b : actualReesIndex P} {s : R}
variable (H : Comparison I P a b s)

theorem compareBackward_comp_forward :
    (compareBackward H).comp (compareForward H) = RingHom.id (Cut I a s) :=
  cut_ringHom_unique I a s (coefficient I a s)
    ((compareBackward H).comp (compareForward H)) (RingHom.id (Cut I a s))
    (fun x => (congrArg (compareBackward H) (compareForward_coeff H x)).trans
      (compareBackward_coeff H x))
    (fun _ => rfl) (coefficient_regular I a s a.val H.separator_ne a.property.2)

theorem compareForward_comp_backward :
    (compareForward H).comp (compareBackward H) = RingHom.id (Cut P b s) :=
  cut_ringHom_unique P b s (coefficient P b s)
    ((compareForward H).comp (compareBackward H)) (RingHom.id (Cut P b s))
    (fun x => (congrArg (compareForward H) (compareBackward_coeff H x)).trans
      (compareForward_coeff H x))
    (fun _ => rfl) (coefficient_regular P b s b.val H.separator_ne b.property.2)

def compareEquiv (H : Comparison I P a b s) : Cut I a s ≃+* Cut P b s where
  toFun := compareForward H
  invFun := compareBackward H
  left_inv := RingHom.congr_fun (compareBackward_comp_forward H)
  right_inv := RingHom.congr_fun (compareForward_comp_backward H)
  map_mul' := map_mul (compareForward H)
  map_add' := map_add (compareForward H)

theorem compareEquiv_coeff (x : R) :
    compareEquiv H (coefficient I a s x) = coefficient P b s x :=
  compareForward_coeff H x

theorem compareEquiv_symm_coeff (x : R) :
    (compareEquiv H).symm (coefficient P b s x) = coefficient I a s x :=
  compareBackward_coeff H x

end
end EPI.CobleReesSeparatorCut
