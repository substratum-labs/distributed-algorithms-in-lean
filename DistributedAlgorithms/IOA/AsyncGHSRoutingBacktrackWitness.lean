import DistributedAlgorithms.IOA.AsyncGHSRoutingCharge
import DistributedAlgorithms.IOA.AsyncGHSChangeRootWeight
import DistributedAlgorithms.IOA.AsyncGHSParentOrientation

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Metadata at two observations can differ only across an actual
local installation, including when the later report and earlier
selection are compared in the opposite time order. -/
private theorem differing_parent_has_installation_between
    (run : r.IsExecution (network G)) {i a b}
    (different : (r.stateAt a (.inl i)).parent ≠ (r.stateAt b (.inl i)).parent) :
    ∃ j, min a b ≤ j ∧ j < max a b ∧ ∃ p, InstallsOn r i j p := by
  by_contra! absent
  have none : NoInstallation r i (min a b) (max a b) := by
    intro j after before t q l f mode tail event head
    exact absent j after before q ⟨t,l,f,mode,tail,event,head⟩
  rcases le_total a b with before | after
  · rw [min_eq_left before,max_eq_right before] at none
    exact different (metadata_preserved_without_installation run before none).2.2.symm
  · rw [min_eq_right after,max_eq_left after] at none
    exact different (metadata_preserved_without_installation run after none).2.2

/-- A physical reversal in a single ChangeRoot route needs a direct
Accept on at least one selected port, or actual parent installations
at both endpoints between their relevant Report sends and selected
hops. No stable-suffix assumption is used. -/
theorem physical_changeRoot_backtracking_requires_accept_or_installations
    (run : r.IsExecution (network G)) {b}
    (back : PhysicalChangeRootOrigin G r b)
    (kind : back.input.packet = .changeRoot)
    (opposite : back.input.wire = G.reverse back.port) :
    let a := back.input.sentAt
    let p := back.port
    (∃ j < a, Nonempty (AcceptExchange G r j (G.source (G.reverse p)) (G.reverse p)) ∧
      (r.stateAt a (.inl (G.source (G.reverse p)))).bestWeight = some (G.weight p)) ∨
    (∃ j < b, Nonempty (AcceptExchange G r j (G.source p) p) ∧
      (r.stateAt b (.inl (G.source p))).bestWeight = some (G.weight p)) ∨
    ∃ fromLeft fromRight leftValue rightValue t u,
      r.events.get? fromLeft = some (.send p (.report leftValue),t) ∧
      r.events.get? fromRight = some (.send (G.reverse p) (.report rightValue),u) ∧
      fromLeft < a ∧ fromRight < b ∧
      (∃ j, min fromLeft b ≤ j ∧ j < max fromLeft b ∧
        ∃ q, InstallsOn r (G.source p) j q) ∧
      (∃ j, min fromRight a ≤ j ∧ j < max fromRight a ∧
        ∃ q, InstallsOn r (G.source (G.reverse p)) j q) := by
  dsimp only
  have first : r.events.get? back.input.sentAt =
      some (.send (G.reverse back.port) .changeRoot,back.input.sendState) := by
    simpa only [kind,opposite] using back.input.sent
  have firstBest := (sent_changeRoot_uses_current_best run first).1
  have secondBest := (sent_changeRoot_uses_current_best run back.sent).1
  rcases best_hop_has_probe_or_nonparent_report run firstBest with accepted |
    ⟨fromLeft,leftBefore,leftValue,t,left,leftNonparent,_⟩
  · left
    simpa only [G.weight_reverse] using accepted
  · rcases best_hop_has_probe_or_nonparent_report run secondBest with accepted |
      ⟨fromRight,rightBefore,rightValue,u,right,rightNonparent,_⟩
    · exact Or.inr (Or.inl accepted)
    · rw [G.reverse_reverse] at left
      have facingRight := sent_report_uses_parent run left
      have facingLeft := sent_report_uses_parent run right
      have leftDifferent : (r.stateAt fromLeft (.inl (G.source back.port))).parent ≠
          (r.stateAt b (.inl (G.source back.port))).parent := fun eq =>
        rightNonparent (eq.symm.trans facingRight)
      have rightDifferent :
          (r.stateAt fromRight (.inl (G.source (G.reverse back.port)))).parent ≠
          (r.stateAt back.input.sentAt (.inl (G.source (G.reverse back.port)))).parent := fun eq =>
        leftNonparent (eq.symm.trans facingLeft)
      exact Or.inr (Or.inr ⟨fromLeft,fromRight,some leftValue,some rightValue,t,u,left,right,leftBefore,
        rightBefore,differing_parent_has_installation_between run leftDifferent,
        differing_parent_has_installation_between run rightDifferent⟩)


end DistributedAlgorithms.GHS.Protocol

