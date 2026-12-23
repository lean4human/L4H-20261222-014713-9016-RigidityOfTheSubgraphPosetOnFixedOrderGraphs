import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup

namespace EightVertexRigidity

def ell : List Nat := List.range 8

def edgePairs : List (Nat × Nat) :=
  ell.flatMap fun u => ell.filterMap fun v => if u < v then some (u, v) else none

def edgeIndex (u v : Nat) : Nat :=
  let a := min u v
  let b := max u v
  (a * (15 - a)) / 2 + (b - (a + 1))

def related (g : Nat) (u v : Nat) : Bool :=
  u != v && g.testBit (edgeIndex u v)

structure Relabeling where
  original : Nat
  representative : Nat
  map : Array Nat

def checkRelabeling (row : Relabeling) : Bool :=
  row.map.size == 8 &&
  ell.all (fun u => row.map[u]! < 8) &&
  edgePairs.all (fun (u, v) =>
    let x := row.map[u]!
    let y := row.map[v]!
    x != y && related row.original u v == related row.representative x y)

theorem edgePairs_size : edgePairs.length = 28 := by decide

end EightVertexRigidity
