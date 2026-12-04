import MertensMicroDefs
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- brecOn-compiled loop without arithmetic. -/
def loop2 : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => loop2 n a

/-- Direct Nat.rec with accumulator, no arithmetic. -/
def recAcc (n a : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ ih x => ih x) n a

/-- Direct Nat.rec with accumulator and +1. -/
def recAccAdd (n a : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun _ ih x => ih (x + 1)) n a

/-- Direct Nat.rec, value recursion. -/
def recLoop (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => ih + 1) n

#eval recAcc 100000 7
#eval recAccAdd 100000 0
#eval loop2 100000 7
#eval loop0 100000 0
#eval recLoop 100000