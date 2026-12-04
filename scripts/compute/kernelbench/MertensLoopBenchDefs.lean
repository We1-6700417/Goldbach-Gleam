-- Kernel throughput benchmark for the Mertens quotient recurrence.
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- Build a table by pushes in chunks so the recursion depth stays bounded. -/
def fillChunk (v : Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | n + 1, a => fillChunk v n (a.push v)

def fill (v chunk : Nat) : Nat → Array Nat → Array Nat
  | 0, a => a
  | n + 1, a => fill v chunk n (fillChunk v chunk a)

/-- Workload A: memo hit only, index taken modulo the table size, no division. -/
def innerA (memo : Array Nat) (q : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => innerA memo q k (acc + memo.getD ((q + k) % memo.size) 0)

def runA (width : Nat) : Nat → Array Nat → Array Nat
  | 0, memo => memo
  | q + 1, memo => runA width q (memo.push ((innerA memo (q + 1) width 0) % 1000003))

/-- Workload B: direct part with the memo/base branch and one division on the base path. -/
def innerB (base memo : Array Nat) (n q : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
      let idx := q * (k + 1)
      innerB base memo n q k
        (acc + if idx < memo.size then memo.getD idx 0 else base.getD (n / idx) 0)

def runB (base : Array Nat) (width N : Nat) : Nat → Array Nat → Array Nat
  | 0, memo => memo
  | q + 1, memo =>
      runB base width N q (memo.push ((innerB base memo (N / (q + 1)) (q + 1) width 0) % 1000003))

/-- Workload C: grouped part, two divisions and one multiply per term. -/
def innerC (base : Array Nat) (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | m + 1, acc =>
      innerC base n m
        (acc + (n / (m + 1) - n / (m + 2)) * base.getD (m % base.size) 0)

def runC (base : Array Nat) (width N : Nat) : Nat → Array Nat → Array Nat
  | 0, memo => memo
  | q + 1, memo => runC base width N q (memo.push ((innerC base (N / (q + 1)) width 0) % 1000003))

def checksum (a : Array Nat) : Nat :=
  a.size * 1000003 + a.getD (a.size - 1) 0 + a.getD (a.size / 2) 0