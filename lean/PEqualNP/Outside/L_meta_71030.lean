import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71030

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [6, 14]⟩,
    ⟨.and, [7, 17]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [15, 21]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [20, 24]⟩,
    ⟨.or, [22, 25]⟩,
    ⟨.or, [23, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_71030

open PEqualNP.Outside.L_meta_71030

theorem PEqualNP.Outside.L_meta_71030 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 16 at hj
    interval_cases j <;> decide
