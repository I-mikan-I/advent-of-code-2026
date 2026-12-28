import Aoc26.Basic
import Std

namespace Day12

structure Room where
  name : Char
  recursive : Array (Array Char)
  mundane : Array (Array Char)
  sssp_mundane : Array (Array Nat) := {} /- LURD 0123 [from][to] -/
  sssp_recursive : Array (Array (Array Nat)) := {} /- LURD 0123 [level][from][to] -/
deriving Repr, DecidableEq, Inhabited, Hashable

def input : IO String := read_input "day12.txt"

def trimPat {p : Type} (pat : p) [String.Slice.Pattern.ForwardPattern pat] [String.Slice.Pattern.BackwardPattern pat]
    (val : String.Slice): String.Slice :=
  (val).dropWhile pat |> (·.dropEndWhile pat)

def trim (val : String.Slice) : String.Slice :=
  trimPat Char.isWhitespace val

def parse_rooms : IO (List Room) := do
  let raw_rooms := (<- input).split "Room" |> fun s => s.map (String.Slice.toString ∘ trim ) |> (·.toList)
  let raw_rooms := raw_rooms.filter (not ∘ String.isEmpty)
  let mut rooms := []
  for room in raw_rooms do
    let [name, rest] := ((room.split ":").map trim).toStringList | throw (IO.userError s!"could not find name")
    let name := (trimPat "\"" name).toString
    let [recursive, mundane] := ((rest.split "\n\n").map trim).toStringList |> List.filter (not ∘ String.isEmpty) | throw (IO.userError s!"could not split room {name}")
    let name : Char := name.toList[0]!
    let recursive := recursive.splitOn "\n" |> (·.map fun s => s.toList.toArray) |> (·.toArray)
    let mundane := mundane.splitOn "\n" |> (·.map fun s => s.toList.toArray) |> (·.toArray)
    rooms := Room.mk name recursive mundane {} {} :: rooms
  return rooms.reverse

def compute_recursive (rooms : Std.HashMap Char Room) (level : Nat) : Room -> Room
  | r@{recursive, sssp_recursive, ..} => Id.run do
    let n := recursive.size
    let hId (r c : Nat) : Nat := r * n + c
    let vId (r c : Nat) : Nat := (n + 1) * n + r * (n + 1) + c
    let numNodes := 2 * n * (n + 1)
    let inf := 2 ^ 63
    let roomGrid : Array (Array (Array (Array Nat))) := match level with
      | 0 => recursive.map (·.map (fun c => rooms[c]!.sssp_mundane))
      | n + 1 => recursive.map (·.map (fun c => rooms[c]!.sssp_recursive[n]!))
    let result := #[0, 1, 2, 3].map (fun side => Id.run do
      let sides := #[(vId (n / 2) 0), (hId 0 (n / 2)), (vId (n / 2) n), (hId n (n / 2))]
      let id := sides[side]!
      let mut dists : Array Nat := (Array.replicate numNodes inf).set! id 0
      let mut changed := true
      for _ in 0 ... numNodes do
        if ¬ changed then break
        changed := false
        for row in 0 ... n do
          for col in 0 ... n do
            let roomSssp := roomGrid[row]![col]!
            let sides := #[vId row col, hId row col, vId row (col + 1), hId (row + 1) col]
            for i in 0 ... 4 do
              let u := sides[i]!
              let d_have := dists[u]!
              if d_have >= inf then continue
              for j in 0 ... 4 do
                let v := sides[j]!
                let delta := roomSssp[i]![j]!
                if delta >= inf then continue
                if dists[v]! > delta + d_have + 1 then
                  changed := true
                  dists := dists.set! v (delta + d_have + 1)
      sides.map (λ side => dists[side]! - 1)
    )
    {r with sssp_recursive := sssp_recursive ++ #[result]}


def compute_mundane : Room -> Room
  | r@{mundane, ..} => Id.run do
    let offset := mundane.size / 2
    let LURD : List (Int × Int) := [(offset, 0), (0, offset), (offset, mundane.size - 1), (mundane.size - 1, offset)]
    let sssp_mundane := LURD.toArray.map (fun (r, c) => Id.run do
      let mut visited : Std.HashMap (Int × Int) Nat := Std.HashMap.ofList [((r, c), 0)]
      let mut wl : List (Int × Int) := [(r, c)]
      for _ in 0 ... mundane.size * mundane.size do
        if h: wl.length = 0 then break else
        let (r, c) := wl.head (by grind)
        let dist := visited[(r,c)]!
        wl := wl.tail
        let next := [(-1, 0), (1, 0), (0, -1), (0, 1)].map (fun (or, oc) => (r + or, c + oc)) |>
                    (List.filter fun ((r, c) : Int × Int) => 0 <= r ∧ 0 <= c ∧ r < mundane.size ∧ c < mundane.size) |>
                    (List.filter fun ((r, c) : Int × Int) => mundane[r.natAbs]![c.natAbs]! = '.') |>
                    (List.filter fun coord => ¬visited.contains coord)
        visited := next.foldl (fun acc coord => acc.insert coord (dist + 1)) visited
        wl := wl ++ next
      return LURD.toArray.map (fun coord => (visited.get? coord).getD (2 ^ 63))
    )
    {r with sssp_mundane}

def solve : IO Unit := do
  (<- IO.getStdout).flush
  let rooms <- parse_rooms
  let rooms := rooms.map compute_mundane
  let mut room_map : Std.HashMap Char Room := rooms.foldl (fun acc room => acc.insert room.name room) {}
  for level in 0 ... 9 do
    room_map := room_map.map (fun _ room => compute_recursive room_map level room)
  IO.println s!"Day12: {room_map['T']!.sssp_recursive[8]![0]![2]!}!"

end Day12
