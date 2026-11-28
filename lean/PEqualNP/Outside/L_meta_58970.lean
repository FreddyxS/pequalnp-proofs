import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58970

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [11, 12]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [9, 16]⟩,
    ⟨.or, [6, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_58970

open PEqualNP.Outside.L_meta_58970 in
theorem PEqualNP.Outside.L_meta_58970 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6442046 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
