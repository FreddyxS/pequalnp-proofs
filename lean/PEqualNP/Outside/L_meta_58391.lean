import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58391

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.or, [4, 10]⟩,
    ⟨.or, [1, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.or, [7, 14]⟩,
    ⟨.or, [6, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_58391

open PEqualNP.Outside.L_meta_58391 in
theorem PEqualNP.Outside.L_meta_58391 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114604 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨witness, ?_, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]
