import EightVertexWitnessSound
import Mathlib.Data.Fin.SuccPred

namespace EightVertexRigidity

-- The seven-vertex certificate uses this same row order for unordered pairs.
def sevenEdgeIndex (u v : Nat) : Nat :=
  let a := min u v
  let b := max u v
  (a * (13 - a)) / 2 + (b - (a + 1))

theorem sevenEdgeIndex_lt (u v : Fin 7) (distinct : u ≠ v) :
    sevenEdgeIndex u.val v.val < 21 := by
  revert u v
  decide +kernel

def sevenGraphFromMask (g : Nat) : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ g.testBit (sevenEdgeIndex u.val v.val) = true
  symm.symm := by
    intro u v
    unfold sevenEdgeIndex
    rw [min_comm v.val u.val, max_comm v.val u.val, ne_comm]
    exact id
  loopless.irrefl := fun _ h => h.1 rfl

/-- Same low-to-high bit order as the extension rows of the witness generator. -/
def extensionMask (base : Nat) (neighbors : BitVec 7) : Nat :=
  (BitVec.ofBoolListLE (edgePairs.map fun (u, v) =>
    if v = 7 then neighbors.getLsbD u else base.testBit (sevenEdgeIndex u v))).toNat

private theorem edgePairs_get (u v : Fin 8) (lt : u.val < v.val) :
    edgePairs[edgeIndex u.val v.val]? = some (u.val, v.val) := by
  revert u v
  decide +kernel

private theorem extensionBit (base : Nat) (neighbors : BitVec 7)
    (u v : Fin 8) (lt : u.val < v.val) :
    (extensionMask base neighbors).testBit (edgeIndex u.val v.val) =
      (if v.val = 7 then neighbors.getLsbD u.val
        else base.testBit (sevenEdgeIndex u.val v.val)) := by
  change (BitVec.ofBoolListLE (edgePairs.map _)).getLsbD _ = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_map,
    edgePairs_get u v lt]
  rfl

private theorem extensionAdjPrefix (base : Nat) (neighbors : BitVec 7) (u v : Fin 7) :
    (graphFromMask (extensionMask base neighbors)).Adj u.castSucc v.castSucc ↔
      (sevenGraphFromMask base).Adj u v := by
  have forward (a b : Fin 7) (lt : a.val < b.val) :
      (graphFromMask (extensionMask base neighbors)).Adj a.castSucc b.castSucc ↔
        (sevenGraphFromMask base).Adj a b := by
    have h := extensionBit base neighbors a.castSucc b.castSucc lt
    have ne : a.val ≠ b.val := Nat.ne_of_lt lt
    have unequal : a ≠ b := fun heq => ne (congrArg Fin.val heq)
    change (a.val != b.val && (extensionMask base neighbors).testBit
      (edgeIndex a.val b.val)) = true ↔
        a ≠ b ∧ base.testBit (sevenEdgeIndex a.val b.val) = true
    change (extensionMask base neighbors).testBit (edgeIndex a.val b.val) =
      (if b.val = 7 then neighbors.getLsbD a.val else base.testBit (sevenEdgeIndex a.val b.val)) at h
    simp [h, Nat.ne_of_lt b.isLt, ne, unequal]
  rcases lt_trichotomy u.val v.val with lt | eq | gt
  · exact forward _ _ lt
  · obtain rfl : u = v := Fin.ext eq
    simp
  · rw [SimpleGraph.adj_comm (v := v.castSucc), SimpleGraph.adj_comm (v := v)]
    exact forward _ _ gt

private theorem extensionAdjLast (base : Nat) (neighbors : BitVec 7) (u : Fin 7) :
    (graphFromMask (extensionMask base neighbors)).Adj u.castSucc (Fin.last 7) ↔
      neighbors.getLsbD u.val = true := by
  have h := extensionBit base neighbors u.castSucc (Fin.last 7) u.isLt
  change (extensionMask base neighbors).testBit (edgeIndex u.val 7) = neighbors.getLsbD u.val at h
  change (u.val != 7 && (extensionMask base neighbors).testBit (edgeIndex u.val 7)) = true ↔ _
  simp [h, Nat.ne_of_lt u.isLt]

private def extendPerm (e : Equiv.Perm (Fin 7)) : Equiv.Perm (Fin 8) where
  toFun := Fin.lastCases (Fin.last 7) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last 7) (fun i => (e.symm i).castSucc)
  left_inv := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc, Equiv.symm_apply_apply]
  right_inv := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc, Equiv.apply_symm_apply]

@[simp] private theorem extendPerm_last (e : Equiv.Perm (Fin 7)) :
    extendPerm e (Fin.last 7) = Fin.last 7 := by
  simp only [extendPerm, Equiv.coe_fn_mk, Fin.lastCases_last]

@[simp] private theorem extendPerm_castSucc (e : Equiv.Perm (Fin 7)) (i : Fin 7) :
    extendPerm e i.castSucc = (e i).castSucc := by
  simp only [extendPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc]

private def encodeNeighbors (bits : Fin 7 → Bool) : BitVec 7 :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast List.length_ofFn

@[simp] private theorem encodeNeighbors_bit (bits : Fin 7 → Bool) (i : Fin 7) :
    (encodeNeighbors bits).getLsbD i.val = bits i := by
  rw [encodeNeighbors, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]

/-- Relabel the seven-vertex prefix, then attach the last vertex to its transported neighbors. -/
theorem isomorphic_to_extension (G : SimpleGraph (Fin 8)) (base : Nat)
    (e : (G.comap Fin.castSucc).Iso (sevenGraphFromMask base)) :
    ∃ neighbors : BitVec 7, Nonempty (G.Iso (graphFromMask (extensionMask base neighbors))) := by
  classical
  let neighbors := encodeNeighbors fun i => decide (G.Adj (e.symm i).castSucc (Fin.last 7))
  refine ⟨neighbors, ⟨{toEquiv := extendPerm e.toEquiv, map_rel_iff' := ?_}⟩⟩
  have lastAdj (u : Fin 7) :
      (graphFromMask (extensionMask base neighbors)).Adj (e u).castSucc (Fin.last 7) ↔
        G.Adj u.castSucc (Fin.last 7) := by
    rw [extensionAdjLast]
    change (encodeNeighbors _).getLsbD (e u).val = true ↔ _
    rw [encodeNeighbors_bit, decide_eq_true_eq]
    simp
  intro u v
  change (graphFromMask (extensionMask base neighbors)).Adj
    (extendPerm e.toEquiv u) (extendPerm e.toEquiv v) ↔ G.Adj u v
  refine Fin.lastCases ?_ (fun a => ?_) u
  · refine Fin.lastCases ?_ (fun b => ?_) v
    · rw [extendPerm_last]
      simp
    · rw [extendPerm_last, extendPerm_castSucc,
        (graphFromMask (extensionMask base neighbors)).adj_comm, G.adj_comm]
      exact lastAdj b
  · refine Fin.lastCases ?_ (fun b => ?_) v
    · rw [extendPerm_castSucc, extendPerm_last]
      exact lastAdj a
    · rw [extendPerm_castSucc, extendPerm_castSucc, extensionAdjPrefix]
      exact e.map_rel_iff'

/-- Converts seven-vertex coverage and checked extension rows into eight-vertex coverage. -/
theorem extension_coverage (bases representatives : Set Nat)
    (base_cover : ∀ G : SimpleGraph (Fin 7), ∃ b ∈ bases, Nonempty (G.Iso (sevenGraphFromMask b)))
    (checked_rows : ∀ b ∈ bases, ∀ neighbors : BitVec 7,
      ∃ row : Relabeling, row.original = extensionMask b neighbors ∧
        row.representative ∈ representatives ∧ checkRelabeling row = true) :
    ∀ G : SimpleGraph (Fin 8), ∃ r ∈ representatives, Nonempty (G.Iso (graphFromMask r)) := by
  intro G
  obtain ⟨base, inBases, ⟨baseIso⟩⟩ := base_cover (G.comap Fin.castSucc)
  obtain ⟨neighbors, ⟨toExtension⟩⟩ := isomorphic_to_extension G base baseIso
  obtain ⟨row, original, inRepresentatives, checked⟩ := checked_rows base inBases neighbors
  obtain ⟨toRepresentative⟩ := checkRelabeling_sound checked
  rw [original] at toRepresentative
  exact ⟨row.representative, inRepresentatives, ⟨toExtension.trans toRepresentative⟩⟩

end EightVertexRigidity

#print axioms EightVertexRigidity.sevenEdgeIndex_lt
#print axioms EightVertexRigidity.isomorphic_to_extension
#print axioms EightVertexRigidity.extension_coverage
