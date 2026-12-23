import EightVertexWitnessCheck
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.EquivFin

namespace EightVertexRigidity

def graphFromMask (g : Nat) : SimpleGraph (Fin 8) where
  Adj u v := related g u.val v.val = true
  symm.symm := by
    intro u v h
    unfold related edgeIndex at *
    rw [min_comm v.val u.val, max_comm v.val u.val, bne_comm]
    exact h
  loopless.irrefl := by
    intro u
    simp [related]

private theorem edgePairs_mem {u v : Nat} (hu : u < 8) (hv : v < 8) (order : u < v) :
    (u, v) ∈ edgePairs := by
  unfold edgePairs
  apply List.mem_flatMap.mpr
  refine ⟨u, by simpa [ell] using hu, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨v, by simpa [ell] using hv, by simp [order]⟩

theorem checkRelabeling_sound {row : Relabeling} (checked : checkRelabeling row = true) :
    Nonempty ((graphFromMask row.original).Iso (graphFromMask row.representative)) := by
  simp only [checkRelabeling, Bool.and_eq_true, List.all_eq_true] at checked
  obtain ⟨⟨_, bound⟩, pairs⟩ := checked
  let map (i : Fin 8) : Fin 8 :=
    ⟨row.map[i.val]!, of_decide_eq_true (bound i.val (by simp [ell]))⟩
  have comparison {u v : Fin 8} (order : u.val < v.val) :
      (map u).val ≠ (map v).val ∧
        related row.original u.val v.val =
          related row.representative (map u).val (map v).val := by
    have result := pairs (u.val, v.val) (edgePairs_mem u.isLt v.isLt order)
    simpa [map] using result
  have injective : Function.Injective map := by
    intro u v equal
    by_contra ne
    rcases lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with lt | gt
    · exact (comparison lt).1 (congrArg Fin.val equal)
    · exact (comparison gt).1 (congrArg Fin.val equal.symm)
  let e : Fin 8 ≃ Fin 8 :=
    Equiv.ofBijective map ⟨injective, Finite.surjective_of_injective injective⟩
  refine ⟨{toEquiv := e, map_rel_iff' := ?_}⟩
  intro u v
  change (graphFromMask row.representative).Adj (map u) (map v) ↔
    (graphFromMask row.original).Adj u v
  rcases lt_trichotomy u.val v.val with lt | eq | gt
  · change related row.representative (map u).val (map v).val = true ↔
      related row.original u.val v.val = true
    rw [(comparison lt).2]
  · have same := Fin.ext eq
    subst v
    simp
  · rw [(graphFromMask row.representative).adj_comm, (graphFromMask row.original).adj_comm]
    change related row.representative (map v).val (map u).val = true ↔
      related row.original v.val u.val = true
    rw [(comparison gt).2]

end EightVertexRigidity

#print axioms EightVertexRigidity.checkRelabeling_sound
