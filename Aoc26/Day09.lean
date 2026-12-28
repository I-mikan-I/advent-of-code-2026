import Aoc26.Basic
import Aoc26.Meta


namespace Day09

inductive Direction
  | left
  | right
  | up
  | down
  deriving Repr

def input := do
  let raw <- read_input "day09.txt"
  return raw.lines.map (λ sl : String.Slice => sl.chars.toArray) |> (λ l : Std.Iter _ => l.toArray)

def meet (x : Std.HashSet Char) (other: Std.HashSet Char) (direction: Direction) : Std.HashSet Char :=
  match direction with
    | .left => x.iter.filter (λ c =>
      match c with
        | '-' | '7' | 'J' => (other.inter {'-', 'F', 'L'}).size > 0
        | _ => (other.inter {'|', '7', 'J', '#'}).size > 0) |> (·.toHashSet)
    | .right => x.iter.filter (λ c =>
      match c with
        | '-' | 'F' | 'L' => (other.inter {'-', '7', 'J'}).size > 0
        | _ =>(other.inter {'|', 'F', 'L', '#'}).size > 0) |> (·.toHashSet)
    | .up => x.iter.filter (λ c =>
      match c with
        | '|' | 'J' | 'L' => (other.inter {'|', 'F', '7'}).size > 0
        | _ =>(other.inter {'-', 'J', 'L', '#'}).size > 0) |> (·.toHashSet)
    | .down => x.iter.filter (λ c =>
      match c with
        | '|' | 'F' | '7' => (other.inter {'|', 'J', 'L'}).size > 0
        | _ =>(other.inter {'-', 'F', '7', '#'}).size > 0) |> (·.toHashSet)

def candidates : IO $ Array (Array (Std.HashSet Char)) := do
  return (<- input).map (λ row : Array Char => row.map (λ c =>
    match c with
      | '.' => {'|', '-', 'F', '7', 'L', 'J'}
      | c => {c}
    ))

def step (candidates : Array (Array (Std.HashSet Char))) : Option (Bool × Array (Array (Std.HashSet Char))) := Id.run do
  let mut changed := false
  let mut candidates := candidates
  for r in (0 ... candidates.size) do
    let row := candidates[r]!
    for c in (0 ... row.size) do
      let col := row[c]!
      let joined := [Direction.left, .right, .up, .down].foldl (λ options dir =>
        let r_offset : Int := match dir with | .up => -1 | .down => 1 | _ => 0
        let c_offset : Int := match dir with |.left => -1 | .right => 1 | _ => 0
        let other := if 0 <= r_offset + r ∧ r_offset + r < candidates.size ∧ 0 <= c_offset + c ∧ c_offset + c < row.size then
          candidates[(r_offset + r).natAbs]![(c_offset + c).natAbs]!
        else {'#'}
        meet (options) other dir
      ) (col)
      if joined.size != col.size then
        changed := true
        candidates := candidates.set! r (candidates[r]!.set! c joined)
      if joined.size = 0 then return .none
  return .some (changed, candidates)

def climb (candidates : (Array (Array (Std.HashSet Char)))) := do
  let mut candidates := candidates
  for _ in 0 ... 100000 do
    let ⟨changed, new ⟩ <- step candidates
    if ¬ changed then break
    else candidates := new
  return candidates


abbrev Grid := Std.TreeMap (Nat × Nat) Char (cmp := lexOrd.compare)

abbrev Search := StateT Grid Option

def reducedCandidates (candidates: (Array (Array (Std.HashSet Char)))) (r c : Nat) : Search (Std.HashSet Char) := do
  let choice := (<- get)[(r, c)]?
  return if let .some c := choice then {c} else candidates[r]![c]!

def getNeighbors (candidates : (Array (Array (Std.HashSet Char)))) (r c : Nat) : Search $ List (Int × Int × Direction × Std.HashSet Char) :=
  [(Int.ofNat r - 1, Int.ofNat c, Direction.up), (r, c - 1, Direction.left), (r + 1, c, Direction.down), (r, c + 1, Direction.right)].mapM
    (λ (r', c', dir) => do
    if h: r' < 0 ∨ r' >= candidates.size then pure (r', c', dir, {'#'})
      else if h2: c' < 0 ∨ c' >= candidates[r'.natAbs].size then pure (r', c', dir, {'#'})
      else pure (r', c', dir, (<- reducedCandidates candidates r'.natAbs c'.natAbs))
    )


/-- Fail if (r, c) now closes a loop that doesn't contain every non-'#' cell. -/
partial def checkLoop (candidates: Array (Array (Std.HashSet Char))) (r c : Nat) : Search Unit := do
  let exits : Char → List (Int × Int)
    | '-' => [(0, -1), (0, 1)] | '|' => [(-1, 0), (1, 0)]
    | '7' => [(1, 0), (0, -1)] | 'J' => [(-1, 0), (0, -1)]
    | 'F' => [(1, 0), (0, 1)]  | 'L' => [(-1, 0), (0, 1)] | _ => []
  let start : Int × Int := (r, c)
  let mut prev := start
  let mut cur := start
  let mut n := 0
  repeat
    if cur.1 < 0 ∨ cur.1 >= candidates.size ∨ cur.2 < 0 ∨ cur.2 >= candidates[cur.1.natAbs]!.size then return
    let cands <- reducedCandidates candidates cur.1.natAbs cur.2.natAbs
    if cands.size != 1 then return  -- path still open
    let some next := (exits cands.iter.first?.get!).map (λ (dr, dc) => (cur.1 + dr, cur.2 + dc)) |>.find? (· != prev) | return
    prev := cur
    cur := next
    n := n + 1
    if cur == start then break
  let total := candidates.foldl (λ n row => n + (row.filter (¬ ·.contains '#')).size) 0
  if n != total then failure

partial def propagate (candidates: (Array (Array (Std.HashSet Char)))) (r c : Nat) : Search Unit := do
  for (r', c', _, cands) in (<- getNeighbors candidates r c) do
    /-try to propagate-/
    if (r' < 0 ∨ r' >= candidates.size ∨ c' < 0 ∨ c' >= candidates[r'.natAbs]!.size) then continue
    for (_, _, dir2, cands2) in (<- getNeighbors candidates r'.natAbs c'.natAbs) do
      let updated := meet cands cands2 dir2
      if updated.size = 0 then
        failure
      else if updated.size = 1 ∧ cands.size > 1 then
        modify (·.insert (r'.natAbs, c'.natAbs) (updated.iter.first?.get!))
        checkLoop candidates r'.natAbs c'.natAbs
        propagate candidates r'.natAbs c'.natAbs

def assign (candidates: Array (Array (Std.HashSet Char))) (r c : Nat) (ch : Char) : Search Unit := do
  modify (λ grid => grid.insert (r, c) ch)
  checkLoop candidates r c
  propagate candidates r c

def findAmbiguous (candidates : Array (Array (Std.HashSet Char))) : Search $ Option (Nat × Nat × Std.HashSet Char) := do
  for h: r in 0...candidates.size do
    for h2: c in 0...candidates[r].size do
      let cands <- reducedCandidates candidates r c
      if cands.size > 1 then return .some (r, c, cands)
  return .none

partial def cycleLen (candidates: Array (Array (Std.HashSet Char))) (r c : Int) (visited : Std.HashSet (Int × Int)) : Search (Nat × Std.HashSet (Int × Int)) := do
  if visited.contains (r, c) then return (0, visited)
  let visited := visited.insert (r, c)
  if r < 0 then return (0, visited)
  if c < 0 then return (0, visited)
  if r >= candidates.size then return (0, visited)
  if c >= candidates.size then return (0, visited)
  let r := r.natAbs
  let c := c.natAbs
  -- visit two neighbors in sequence, threading `visited` from the first into the second
  let both (r1 c1 r2 c2 : Int) : Search (Nat × Std.HashSet (Int × Int)) := do
    let (v1, visited) <- cycleLen candidates r1 c1 visited
    let (v2, visited) <- cycleLen candidates r2 c2 visited
    return (1 + v1 + v2, visited)
  match (<- reducedCandidates candidates r c).iter.first?.get! with
    | '-' => both r (Int.ofNat c - 1) r (Int.ofNat c + 1)
    | '|' => both (Int.ofNat r - 1) c (r + 1) c
    | '7' => both (Int.ofNat r + 1) c r (Int.ofNat c - 1)
    | 'J' => both (Int.ofNat r - 1) c r (Int.ofNat c - 1)
    | 'F' => both (Int.ofNat r + 1) c r (c + 1)
    | 'L' => both (Int.ofNat r - 1) c r (c + 1)
    | _ => return (0, visited)

def firstOf : List (Search α) -> Search α
  | [] => failure
  | m :: ms => m <|> firstOf ms

partial def solve2 (candidates: Array (Array (Std.HashSet Char))): Search Unit := do
  match <- findAmbiguous candidates with
    | .none => pure ()
    | .some (r, c, cands) =>
        firstOf (cands.toList.map fun ch => do assign candidates r c ch; solve2 candidates)

def pos_factor (r c : Nat) := 1 + r + c * 1000
def us
  | '-' => 3
  | '|' => 2
  | '7' => 7
  | 'J' => 13
  | 'F' => 5
  | 'L' => 11
  | _ => 0

def solve : IO Unit := do
  let candidates := (<- candidates)
  let res01 := (climb (candidates)).get!
  let mut print_time := 0
  for h: r in 0 ... res01.size do
    for h2: c in 0 ... res01[r].size do
      let cands := res01[r][c]
      if h: cands.size = 1 then
        let sym := cands.iter.first?.get!
        if sym != '#' then
          print_time := print_time + (pos_factor r c * us cands.iter.first?.get!)
  IO.print s!"Day09: {print_time}"

  let res02 := StateT.run (do
    solve2 res01
    let mut print_time := 0
    for h: r in 0 ... res01.size do
      for h2: c in 0 ... res01[r].size do
        let cands <- reducedCandidates res01 r c
        if h: cands.size = 1 then
          let sym := cands.iter.first?.get!
          if sym != '#' then
            print_time := print_time + (pos_factor r c * us cands.iter.first?.get!)
    return print_time
    ) {}
  if let .some (solution, grd) := res02 then
    IO.println s!"and {solution}!"

end Day09
