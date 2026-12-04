import MertensMicroDefs
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

def tsize : T → Nat
  | .leaf _ => 1
  | .node l r => 1 + tsize l + tsize r

/-- Direct List.rec sum (sequential read shape). -/
noncomputable def recWalk (xs : List Nat) : Nat := List.rec 0 (fun x _ ih => x + ih) xs

/-- Direct Nat.rec drivers with accumulators. -/
def recGets (t : T) (d fuel s a : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a)
    (fun _ ih s a => ih ((s * 7919 + 1) % 1048576) (a + tget t d s)) fuel s a

def recSets (d fuel : Nat) (t : T) (s v : Nat) : T :=
  Nat.rec (motive := fun _ => T → Nat → Nat → T) (fun t _ _ => t)
    (fun _ ih t s v => ih (tset t d s v) ((s * 7919 + 1) % 1048576) (v + 1)) fuel t s v

/-- Grouped-part shape: per step two divisions, one multiply, one list head. -/
def recGroup (n : Nat) (xs : List Nat) (fuel : Nat) : Nat :=
  Nat.rec (motive := fun m => List Nat → Nat → Nat) (fun _ a => a)
    (fun m ih rest a =>
       match rest with
       | [] => a
       | x :: rest' => ih rest' (a + (n / (m + 1) - n / (m + 2)) * x))
    fuel xs 0

#eval tsize (tbuild 20)
#eval recGets (tbuild 20) 20 100000 12345 0
#eval recGroup (10^12) (buildList 7 100000 1 []) 100000
#eval recGets (recSets 20 10000 (tbuild 20) 12345 0) 20 100000 12345 0