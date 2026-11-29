import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68304

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.or, [3, 12]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [1, 14]⟩,
    ⟨.or, [5, 13]⟩,
    ⟨.or, [0, 15]⟩,
    ⟨.or, [3, 13]⟩,
    ⟨.and, [6, 20]⟩,
    ⟨.and, [7, 18]⟩,
    ⟨.and, [8, 17]⟩,
    ⟨.and, [9, 13]⟩,
    ⟨.and, [10, 19]⟩,
    ⟨.and, [11, 16]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.or, [23, 27]⟩,
    ⟨.or, [24, 28]⟩,
    ⟨.or, [25, 29]⟩,
    ⟨.or, [26, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_68304

open PEqualNP.Outside.L_meta_68304

theorem PEqualNP.Outside.L_meta_68304 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41528178676 (6 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 20 at hj
    interval_cases j <;> decide
