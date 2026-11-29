import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74720

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [5, 9]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [0, 12]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [9, 16]⟩,
    ⟨.or, [0, 16]⟩,
    ⟨.or, [14, 17]⟩,
    ⟨.or, [11, 19]⟩,
    ⟨.and, [18, 20]⟩,
    ⟨.or, [13, 21]⟩,
    ⟨.and, [4, 15]⟩,
    ⟨.or, [22, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74720

open PEqualNP.Outside.L_meta_74720

theorem PEqualNP.Outside.L_meta_74720 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26958383 (5 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 15 at hj
    interval_cases j <;> decide
