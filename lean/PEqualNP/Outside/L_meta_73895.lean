import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73895

def matrixCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.and, [7, 13]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [5, 14]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [16, 19]⟩,
    ⟨.or, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_73895

open PEqualNP.Outside.L_meta_73895

theorem PEqualNP.Outside.L_meta_73895 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24755553 (5 * i.val + j.val)) C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 12 at hj
    interval_cases j <;> decide
