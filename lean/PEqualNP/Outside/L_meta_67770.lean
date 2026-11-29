import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67770

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [0, 12]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [14, 19]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [18, 21]⟩,
    ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_67770

open PEqualNP.Outside.L_meta_67770

theorem PEqualNP.Outside.L_meta_67770 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6912333661 (6 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 12 at hj
    interval_cases j <;> decide
