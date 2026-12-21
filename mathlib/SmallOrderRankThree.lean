import Std

/-!
# Order 13, rank three

At order 13 with no forced vertices, the rank-three comparison
`c₄ ≥ c₃` reduces to graphs with at most one junction (a vertex of degree at
least three); see Section 6 of the paper and `verification/small/PROOF.md`.
For `j` junctions, `rankThree j` enumerates every multiset of path and cycle
shapes on the `13 - j` vertices of degree two. For each shape it packs the
counts of independent sets of the pair graph in base `4096`, and it checks
`c₃(D) + 9 j ≤ c₄(D)`. The kernel evaluates both cases: there are 10 shapes
for `j = 0` and 76 for `j = 1`, and all pass.

This is an independent kernel evaluation of the computation that the C
verifier performs for these cases. Lean does not prove that the packed path
and cycle counts equal the independent-set counts, and the reduction from
graphs to shapes at order 13 is the written argument, not a Lean proof.
-/

namespace TotalDomination.OrderThirteen

structure Shape where
  length : Nat
  ends : Option (Nat × Nat)

def base : Nat := 4096
def modulus : Nat := base ^ 5

def selected (mask vertex : Nat) : Bool := mask.testBit vertex

def pathCount : Nat → Nat
  | 0 => 1
  | 1 => 1 + base
  | n + 2 => (pathCount (n + 1) + base * pathCount n) % modulus

def cycleCount (k : Nat) : Nat :=
  if k = 2 then 1 + 2 * base
  else (pathCount (k - 1) + base * pathCount (k - 3)) % modulus

def packedPiece (junctionMask : Nat) (shape : Shape) : Nat :=
  let k := shape.length
  match shape.ends with
  | none =>
    if k % 2 = 0 then (cycleCount (k / 2) ^ 2) % modulus else cycleCount k
  | some (a, b) =>
    let left := if selected junctionMask a then 1 else 0
    let right := if selected junctionMask b then 1 else 0
    if k % 2 = 0 then
      (pathCount (k / 2 - left) * pathCount (k / 2 - right)) % modulus
    else if k = 1 && left = 1 && right = 1 then 0
    else (pathCount (k / 2 - left - right) * pathCount (k / 2 + 1)) % modulus

def types (q j : Nat) : List Shape :=
  (List.range (q - j)).reverse.flatMap fun offset =>
    let k := offset + 1
    let cycles : List Shape := if k ≥ 3 then [⟨k, none⟩] else []
    let paths := (List.range j).flatMap fun a =>
      (List.range j).filterMap fun b =>
        if a ≤ b && (a < b || k ≥ 2) then some ⟨k, some (a, b)⟩ else none
    cycles ++ paths

def addPiece (acc vals : List Nat) : List Nat :=
  List.zipWith (fun a b => (a * b) % modulus) acc vals

def testLeaf (j : Nat) (acc : List Nat) : Bool :=
  let total := acc.foldl (· + ·) 0
  let c3 := total / base ^ 3 % base
  let c4 := total / base ^ 4 % base
  c3 + 9 * j ≤ c4

def checkTree (j : Nat) : List (Nat × List Nat) → Nat → List Nat → Nat × Bool
  | _, 0, acc => (1, testLeaf j acc)
  | [], _, _ => (0, true)
  | (length, vals) :: rest, needed + 1, acc =>
    if length > needed + 1 then checkTree j rest (needed + 1) acc
    else
      let (_, _, count, good) := (List.range ((needed + 1) / length + 1)).foldl
        (fun (left, packed, count, good) _ =>
          let (more, pass) := checkTree j rest left packed
          (left - length, addPiece packed vals, count + more, good && pass))
        (needed + 1, acc, 0, true)
      (count, good)

def rankThree (j : Nat) : Nat × Bool :=
  let masks := List.range (2 ^ j)
  let values := (types 13 j).map fun s => (s.length, masks.map fun m => packedPiece m s)
  let initial := masks.map fun m => base ^ (((List.range j).filter (selected m)).length)
  checkTree j values (13 - j) initial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rankThree0 : rankThree 0 = (10, true) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rankThree1 : rankThree 1 = (76, true) := by decide

end TotalDomination.OrderThirteen

#print axioms TotalDomination.OrderThirteen.rankThree0
#print axioms TotalDomination.OrderThirteen.rankThree1
