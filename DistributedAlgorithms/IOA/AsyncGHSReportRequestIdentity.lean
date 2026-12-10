import DistributedAlgorithms.IOA.AsyncGHSReportDebitIdentity
import DistributedAlgorithms.IOA.AsyncGHSExactReportOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- One actual physical Initiate send can back only one installation
at its receiving endpoint. Matching uses both the wire ordinal and
the consumed position in the service inbox. -/
theorem request_send_has_unique_installation
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G))
    {p a d₁ d₂ j₁ j₂ l f mode t₁ t₂ u₁ u₂ labels₁ labels₂}
    (receive₁ : r.events.get? d₁ = some (.receive p (.initiate l f mode),t₁))
    (receive₂ : r.events.get? d₂ = some (.receive p (.initiate l f mode),t₂))
    (match₁ : WireOccurrenceMatch r p a d₁) (match₂ : WireOccurrenceMatch r p a d₂)
    (service₁ : r.events.get? j₁ = some (.internal (G.target p) (),u₁))
    (service₂ : r.events.get? j₂ = some (.internal (G.target p) (),u₂))
    (head₁ : inboxOccurrences G r (G.target p) j₁ =
      (d₁,G.reverse p,.initiate l f mode) :: labels₁)
    (head₂ : inboxOccurrences G r (G.target p) j₂ =
      (d₂,G.reverse p,.initiate l f mode) :: labels₂) :
    j₁ = j₂ := by
  have oneDelivery : d₁ = d₂ := by
    rcases lt_trichotomy d₁ d₂ with earlier | same | later
    · exact (wire_occurrence_send_ne_of_receive_lt earlier receive₁ match₁ match₂ rfl).elim
    · exact same
    · exact (wire_occurrence_send_ne_of_receive_lt later receive₂ match₂ match₁ rfl).elim
  subst d₂
  rcases lt_trichotomy j₁ j₂ with earlier | same | later
  · have absent := installed_initiate_label_cannot_recur run service₁ head₁ earlier
    exact (absent (by simp [inboxDeliveryLabels,head₂])).elim
  · exact same
  · have absent := installed_initiate_label_cannot_recur run service₂ head₂ later
    exact (absent (by simp [inboxDeliveryLabels,head₁])).elim


end DistributedAlgorithms.GHS.Protocol

