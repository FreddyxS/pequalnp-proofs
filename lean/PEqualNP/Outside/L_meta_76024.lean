import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76024

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [7, 6]⟩,
    ⟨.and, [12, 5]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [3, 11]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.or, [14, 7]⟩,
    ⟨.and, [18, 15]⟩,
    ⟨.or, [17, 0]⟩,
    ⟨.or, [20, 6]⟩,
    ⟨.and, [16, 21]⟩,
    ⟨.or, [19, 22]⟩,
    ⟨.or, [23, 13]⟩], 24⟩

end PEqualNP.Outside.L_meta_76024

open PEqualNP.Outside.L_meta_76024

theorem PEqualNP.Outside.L_meta_76024 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4033515536 (6 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 13 at hj
    interval_cases j <;> decide
