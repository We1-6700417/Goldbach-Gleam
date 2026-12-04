-- Kernel micro-benchmarks for a Mertens recurrence evaluator (no Mathlib).
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- M0: raw tail loop, one addition per step. -/
def loop0 : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => loop0 n (a + 1)

/-- M1: two small divisions per step. -/
def loop1 : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => loop1 n (a + (n / 3) % 5)

/-- M2: sequential list traversal. -/
def walk : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a => walk xs (a + x)

def rep (v : Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | n + 1, xs => rep v n (v :: xs)

def buildList (v chunk : Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | n + 1, xs => buildList v chunk n (rep v chunk xs)

/-- M3/M4: binary trie keyed by index bits. -/
inductive T where
  | leaf (v : Nat)
  | node (l r : T)

def tbuild : Nat → T
  | 0 => .leaf 1
  | d + 1 => .node (tbuild d) (tbuild d)

def tget : T → Nat → Nat → Nat
  | .leaf v, _, _ => v
  | .node l r, d + 1, i => tget (if i % 2 = 0 then l else r) d (i / 2)
  | _, 0, _ => 0

def tset : T → Nat → Nat → Nat → T
  | .leaf _, _, _, v => .leaf v
  | .node l r, d + 1, i, v =>
      if i % 2 = 0 then .node (tset l d (i / 2) v) r else .node l (tset r d (i / 2) v)
  | t, 0, _, _ => t

/-- M3: `fuel` pseudo-random reads into a trie of depth `d`. -/
def gets : T → Nat → Nat → Nat → Nat → Nat
  | _, _, 0, _, a => a
  | t, d, n + 1, s, a => gets t d n ((s * 7919 + 1) % 1048576) (a + tget t d s)

/-- M4: `fuel` pseudo-random writes into a trie of depth `d`. -/
def sets : T → Nat → Nat → Nat → Nat → T
  | t, _, 0, _, _ => t
  | t, d, n + 1, s, v => sets (tset t d s v) d n ((s * 7919 + 1) % 1048576) (v + 1)

/-- M5: grouped-part shape: two divisions, one multiply, one list element. -/
def groupStep : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, a => a
  | x :: xs, n, m + 1, a => groupStep xs n m (a + (n / (m + 1) - n / (m + 2)) * x)
  | _ :: _, _, 0, a => a