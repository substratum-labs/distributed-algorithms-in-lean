import DistributedAlgorithms
#print axioms DistributedAlgorithms.Intro.identified_safety_and_progress
#print axioms DistributedAlgorithms.Intro.anonymous_no_unique
#check DistributedAlgorithms.Intro.SingleAnnouncer
#check DistributedAlgorithms.Intro.AnnouncedBy
#check DistributedAlgorithms.Intro.duplicate_ids_double_announce
#check DistributedAlgorithms.Intro.self_loop_announces
#eval (List.finRange 2).map (fun i => DistributedAlgorithms.LCR.outgoing (fun _ => 7) 0 (DistributedAlgorithms.Ring.prev i))
#eval (List.finRange 1).map (fun i => DistributedAlgorithms.LCR.outgoing (fun _ => 7) 0 (DistributedAlgorithms.Ring.prev i))
example : ¬ DistributedAlgorithms.Intro.SingleAnnouncer (DistributedAlgorithms.LCR.announces (n := 2) (fun _ => 7)) := by
  intro safe
  have h := safe 1 1 ⟨0, by decide⟩ ⟨1, by decide⟩
    DistributedAlgorithms.Intro.duplicate_ids_double_announce.1
    DistributedAlgorithms.Intro.duplicate_ids_double_announce.2
  have : (0 : Nat) = 1 := congrArg Fin.val h
  contradiction
