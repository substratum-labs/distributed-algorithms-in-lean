import DistributedAlgorithms
#print axioms DistributedAlgorithms.Intro.identified_safety_and_progress
#print axioms DistributedAlgorithms.Intro.anonymous_no_unique
#check DistributedAlgorithms.Intro.SingleAnnouncer
#check DistributedAlgorithms.Intro.AnnouncedBy
#print axioms DistributedAlgorithms.Intro.duplicate_ids_double_announce
#print axioms DistributedAlgorithms.Intro.self_loop_announces
#eval (List.finRange 2).map (fun i => DistributedAlgorithms.LCR.outgoing (fun _ => 7) 0 (DistributedAlgorithms.Ring.prev i))
#eval (List.finRange 1).map (fun i => DistributedAlgorithms.LCR.outgoing (fun _ => 7) 0 (DistributedAlgorithms.Ring.prev i))
example : ¬ DistributedAlgorithms.Intro.SingleAnnouncer (DistributedAlgorithms.LCR.announces (n := 2) (fun _ => 7)) := by
  intro safe
  have h := safe 1 1 ⟨0, by decide⟩ ⟨1, by decide⟩
    DistributedAlgorithms.Intro.duplicate_ids_double_announce.1
    DistributedAlgorithms.Intro.duplicate_ids_double_announce.2
  have : (0 : Nat) = 1 := congrArg Fin.val h
  contradiction

-- Distinct identifiers on a two-process ring cannot announce before round two.
example :
    ¬ DistributedAlgorithms.Intro.AnnouncedBy
      (DistributedAlgorithms.LCR.announces (n := 2) Fin.val) 1 := by
  rintro ⟨t, ht, i, hi⟩
  have distinct : ∀ ⦃i j : Fin 2⦄, i.val = j.val → i = j := by
    intro i j h
    exact Fin.ext h
  have atTwo := ((DistributedAlgorithms.LCR.announces_iff Fin.val distinct t i).mp hi).1
  omega
