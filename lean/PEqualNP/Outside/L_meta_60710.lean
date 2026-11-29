import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60710.Aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a rest
      omega

theorem live_separates (D : α → Prop) (hd : D goal)
    (hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b) (hun : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, hun a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hops : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · have := live_card skip
      omega
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      have hc' : (insert z rest).card = k + 1 := by
        rw [Finset.card_insert_of_notMem hzrest]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hc'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := live_card tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a rest
      omega

theorem build_mono {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∀ j, k ≤ j → build bop uop goal j av := by
  intro j hj
  induction hj with
  | refl => exact h
  | step _ ih => exact Or.inl ih

end Live

section Lists

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

def keepChoices (a b : ℕ) (r : List ℕ) : List (List ℕ) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List ℕ} {a b : ℕ} {needed : Finset ℕ}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem recover_kept1 {ws r : List ℕ} {a : ℕ} {needed : Finset ℕ}
    (hp : ws.Perm (a :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a needed) :
    ∃ kept ∈ [r, a :: r], kept.Nodup ∧ kept.toFinset = needed := by
  have har := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a r.toFinset := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a := by
    intro v
    have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a needed := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons] at har
    grind
  by_cases ha : a ∈ needed
  · refine ⟨a :: r, by simp, har, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp, (List.nodup_cons.mp har).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {ws : List ℕ} {goal : ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

end Lists

section Search

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero =>
      simp only [enc, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp <;> omega
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1
      simp only [enc]
      cases b <;> simp <;> omega

def maskN (N : ℕ) : ℕ := enc (List.replicate N true)

theorem maskN_testBit (N r : ℕ) : (maskN N).testBit r = decide (r < N) := by
  rw [maskN, testBit_enc]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : r < N <;> simp [h]

variable (goal mask : ℕ) (prs : List (ℕ × ℕ)) (N J : ℕ)

def prsOf : List (ℕ × ℕ) := (List.range J).map (fun j => (N + j, N + J + j))

def sepF (ws : List ℕ) : Bool :=
  (ws.foldr (fun w acc => acc ||| ((w >>> N) ^^^ (w >>> (N + J)))) 0 &&& maskN J) == maskN J

def monF (ws : List ℕ) : Bool :=
  (ws.foldr (fun w acc => acc ||| ((w >>> N) &&& (maskN J ^^^ (w >>> (N + J))))) 0 &&& maskN J)
    == maskN J

theorem foldr_or_testBit (f : ℕ → ℕ) (ws : List ℕ) (i : ℕ) :
    (ws.foldr (fun w acc => acc ||| f w) 0).testBit i = ws.any (fun w => (f w).testBit i) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldr_cons, Nat.testBit_or, ih, List.any_cons]
    exact Bool.or_comm _ _

def bop (a b : ℕ) : Finset ℕ := {a &&& b, a ||| b}
def uop (a : ℕ) : Finset ℕ := {mask ^^^ a}

def sepOK (ws : List ℕ) : Bool :=
  prs.all (fun pq => ws.any (fun w => w.testBit pq.1 != w.testBit pq.2))

def monOK (ws : List ℕ) : Bool :=
  prs.all (fun pq => ws.any (fun w => w.testBit pq.1 && !w.testBit pq.2))

theorem sepF_of {ws : List ℕ} (h : sepOK (prsOf N J) ws = true) : sepF N J ws = true := by
  simp only [sepOK, prsOf, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    List.any_eq_true, bne_iff_ne] at h
  simp only [sepF, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, maskN_testBit, foldr_or_testBit]
  by_cases hi : i < J
  · obtain ⟨w, hw, hd⟩ := h i hi
    simp only [hi, decide_true, Bool.and_true, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    revert hd
    cases w.testBit (N + i) <;> cases w.testBit (N + J + i) <;> simp
  · simp [hi]

theorem monF_of {ws : List ℕ} (h : monOK (prsOf N J) ws = true) : monF N J ws = true := by
  simp only [monOK, prsOf, List.all_map, List.all_eq_true, List.mem_range, Function.comp_def,
    List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp only [monF, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, maskN_testBit, foldr_or_testBit]
  by_cases hi : i < J
  · obtain ⟨w, hw, hd1, hd2⟩ := h i hi
    simp only [hi, decide_true, Bool.and_true, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      maskN_testBit, hd1, hd2]
    simp [hi]
  · simp [hi]

variable (nt : Bool)

def uopN (a : ℕ) : Finset ℕ := if nt then {mask ^^^ a} else ∅

def chk (k : ℕ) (ws : List ℕ) : Bool :=
  decide (ws.length ≤ k + 2) && sepF N J ws && ((nt && ws.length != k + 2) || monF N J ws)

theorem bop_comm (a b : ℕ) : bop a b = bop b a := by
  simp [bop, Nat.land_comm, Nat.lor_comm, Finset.pair_comm]

def Dpq (pq : ℕ × ℕ) (w : ℕ) : Prop := w.testBit pq.1 ≠ w.testBit pq.2

theorem bop_D (pq : ℕ × ℕ) (a b z : ℕ) (hz : z ∈ bop a b) (hdz : Dpq pq z) : Dpq pq a ∨ Dpq pq b := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  unfold Dpq at hdz ⊢
  rcases hz with rfl | rfl <;> revert hdz <;>
    simp only [Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit pq.1 <;> cases a.testBit pq.2 <;>
    cases b.testBit pq.1 <;> cases b.testBit pq.2 <;> simp

theorem bop_O (pq : ℕ × ℕ) (a b z : ℕ) (hz : z ∈ bop a b)
    (hdz : z.testBit pq.1 = true ∧ z.testBit pq.2 = false) :
    (a.testBit pq.1 = true ∧ a.testBit pq.2 = false) ∨
      (b.testBit pq.1 = true ∧ b.testBit pq.2 = false) := by
  simp only [bop, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> revert hdz <;>
    simp only [Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit pq.1 <;> cases a.testBit pq.2 <;>
    cases b.testBit pq.1 <;> cases b.testBit pq.2 <;> simp

theorem sep_of_live (hD : ∀ pq ∈ prs, Dpq pq goal)
    (hM : ∀ pq ∈ prs, mask.testBit pq.1 = mask.testBit pq.2)
    {k : ℕ} {ws : List ℕ} (h : live bop (uopN mask nt) goal k ws.toFinset) :
    sepOK prs ws = true := by
  simp only [sepOK, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro pq hpq
  obtain ⟨w, hw, hd⟩ := live_separates (Dpq pq) (hD pq hpq) (bop_D pq)
    (by
      intro a z hz hdz
      unfold uopN at hz
      split at hz
      · simp only [Finset.mem_singleton] at hz
        subst hz
        unfold Dpq at hdz ⊢
        have hm := hM pq hpq
        revert hdz
        simp only [Nat.testBit_xor, hm]
        cases mask.testBit pq.2 <;> cases a.testBit pq.1 <;> cases a.testBit pq.2 <;> simp
      · simp at hz) h
  exact ⟨w, List.mem_toFinset.mp hw, hd⟩

theorem mon_of_live (hO : ∀ pq ∈ prs, goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false)
    {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bop (uopN mask nt) goal k ws.toFinset)
    (hc : nt = false ∨ ws.length = k + 1) : monOK prs ws = true := by
  simp only [monOK, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  intro pq hpq
  rcases hc with hnt | hc
  · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit pq.1 = true ∧ w.testBit pq.2 = false)
      (hO pq hpq) (bop_O pq) (by intro a z hz; simp [uopN, hnt] at hz) h
    exact ⟨w, List.mem_toFinset.mp hw, hd⟩
  · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit pq.1 = true ∧ w.testBit pq.2 = false)
      (hO pq hpq) (bop_O pq) h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact ⟨w, List.mem_toFinset.mp hw, hd⟩

theorem chk_of_live (hD : ∀ pq ∈ prsOf N J, Dpq pq goal)
    (hM : ∀ pq ∈ prsOf N J, mask.testBit pq.1 = mask.testBit pq.2)
    (hO : ∀ pq ∈ prsOf N J, goal.testBit pq.1 = true ∧ goal.testBit pq.2 = false)
    {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bop (uopN mask nt) goal (k + 1) ws.toFinset) : chk N J nt k ws = true := by
  have hcard := live_card h
  rw [List.toFinset_card_of_nodup hn] at hcard
  have hsep := sepF_of N J (sep_of_live goal mask (prsOf N J) nt hD hM h)
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne]
  refine ⟨⟨hcard, hsep⟩, ?_⟩
  by_cases hnt : nt = true
  · by_cases hl : ws.length = k + 2
    · exact Or.inr (monF_of N J (mon_of_live goal mask (prsOf N J) nt hO hn h (Or.inr hl)))
    · exact Or.inl ⟨hnt, hl⟩
  · exact Or.inr (monF_of N J (mon_of_live goal mask (prsOf N J) nt hO hn h
      (Or.inl (by simpa using hnt))))

def kidsN (ws : List ℕ) : List (List ℕ) :=
  (pairs ws).flatMap (fun t => [t.1 &&& t.2.1, t.1 ||| t.2.1].flatMap (fun z =>
      if ws.contains z then [] else (keepChoices t.1 t.2.1 t.2.2).map (fun kept => z :: kept))) ++
  (if nt then (singles ws).flatMap (fun t =>
      if ws.contains (mask ^^^ t.1) then [] else
        [t.2, t.1 :: t.2].map (fun kept => (mask ^^^ t.1) :: kept)) else [])

end Search

section Circ

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) :
    W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] =
      if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h, List.getElem?_eq_getElem h]
  · simp [h, List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]
    rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · have h2 : (W.getD r []).length ≤ i := by rw [hl _ (row_of_lt h)]; exact hi
    exact List.getD_eq_default _ _ h2
  · rw [row_of_ge (Nat.le_of_not_lt h)]
    rfl

def okGate (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L N : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = N) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < N → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (N ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have hm := row_of_lt h
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ hm] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]
    rw [(hz r).2 (by omega)]
    rfl

theorem gate_step {W : List (List Bool)} {L N : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = N) (av : Finset ℕ) (hmask : maskN N ∈ av) (hinv : ∀ i, beh W i ∈ av)
    (g : Gate) (hg : okGate g) :
    ∃ z, (z ∈ av ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bop a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uop (maskN N) a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hbeyond := beh_beyond hl (le_refl L)
  have hi : ∀ i r, N ≤ r → (beh W i).testBit r = false := by
    intro i r hr
    rw [beh_testBit, row_of_ge (by omega)]
    rfl
  have hmk : ∀ r, N ≤ r → (maskN N).testBit r = false := by
    intro r hr
    rw [maskN_testBit]
    simp; omega
  have hmk' : ∀ r, r < N → (maskN N).testBit r = true := by
    intro r hr
    rw [maskN_testBit]
    simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨maskN N, Or.inl hmask, beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], fun hr => hmk r hr⟩
    · refine ⟨0, Or.inl (hbeyond ▸ hinv L), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨maskN N, Or.inl hmask, beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], fun hr => hmk r hr⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => hi i r hr⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => hi i r hr⟩
    · refine ⟨maskN N ^^^ beh W i, Or.inr (Or.inr ⟨rfl, beh W i, hinv i, by simp [uop]⟩),
        beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
        fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases e : beh W i = beh W j
        · left; rw [e, Nat.and_self]; exact hinv j
        · right; left; exact ⟨_, hinv i, _, hinv j, e, by simp [bop]⟩
      · intro r
        exact ⟨fun _ => by simp [Nat.testBit_and, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_and, hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases e : beh W i = beh W j
        · left; rw [e, Nat.or_self]; exact hinv j
        · right; left; exact ⟨_, hinv i, _, hinv j, e, by simp [bop]⟩
      · intro r
        exact ⟨fun _ => by simp [Nat.testBit_or, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_or, hi i r hr, hi j r hr]⟩
    · refine ⟨maskN N ^^^ beh W i, Or.inr (Or.inr ⟨rfl, beh W i, hinv i, by simp [uop]⟩),
        beh_new hl hN _ _ ?_⟩
      intro r
      exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
        fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih =>
    intro W
    show stepAll gs (W.map (fun w => step w g)) = _
    rw [ih, List.map_map]
    rfl

def okN (nt : Bool) (g : Gate) : Prop := okGate g ∧ (nt = false → g.op ≠ GateOp.not)

theorem to_buildN (nt : Bool) (N goal : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, okN nt g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = N →
      maskN N ∈ av → (∀ i, beh W i ∈ av) → ∀ o, beh (stepAll gs W) o = goal →
      build bop (uopN (maskN N) nt) goal gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ _ hinv o ho
    exact ho ▸ hinv o
  | cons g gs ih =>
    intro L W av hl hN hm hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_step hl hN av hm hinv g (hg g (by simp)).1
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw
      obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = N := by simp [hN]
    have hinv' : ∀ i, beh (W.map (fun w => step w g)) i ∈ insert z av := by
      intro i
      by_cases hi : i = L
      · subst hi; rw [hbz]; exact Finset.mem_insert_self _ _
      · rw [beh_old hl g hi]; exact Finset.mem_insert_of_mem (hinv i)
    have hrec := ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av)
      hl' hN' (Finset.mem_insert_of_mem hm) hinv' o ho
    rw [List.length_cons]
    rcases hz with hz | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hop, a, ha, hz⟩
    · rw [Finset.insert_eq_of_mem hz] at hrec; exact Or.inl hrec
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hrec⟩)
    · by_cases hnt : nt = true
      · refine Or.inr (Or.inr ⟨a, ha, z, ?_, hrec⟩)
        simp only [uop, Finset.mem_singleton] at hz
        simp [uopN, hnt, hz]
      · exact absurd hop ((hg g (by simp)).2 (by simpa using hnt))

def twoRow (p : Fin 6 × Fin 6) : List Bool := List.ofFn fun k : Fin 6 => decide (k = p.1 ∨ k = p.2)

def twoGoal (M : ℕ) (p : Fin 6 × Fin 6) : Bool :=
  M.testBit (6 * min p.1.val p.2.val + max p.1.val p.2.val)

end Circ
def G : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 2047 60) 0xfffffffffffffff) 60) 0xfffffffffe48bed)
def MK : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)
def I : List Nat := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18060180601806 60) 0x18060180601800) 60) 1) 60) 0xfffffffffe0003f),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x280a0280a0280a 60) 0x280a0280a02800) 60) 0x1fffffffffe) 60) 1986),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0701c0701c070 60) 0x1c0701c0701c000) 60) 0x7fe00001ff800) 60) 0x1ff80007884),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x641906419064190 60) 0x641906419064001) 60) 0xff800007fe00000) 60) 0x7fe0000039108),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa92a4a92a4a92a4 60) 0xa92a4a92a4a97fe) 60) 0x1ff80000000) 60) 860688),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1 60) 0xd2749d2749d2749) 60) 0xd2749d2749d2000) 60) 1) 60) 0xff80000001a4420),0,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 1 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)]
def E : List (Fin 6 × Fin 6) := [(0, 0),(0, 1),(0, 2),(0, 3),(0, 4),(0, 5),(1, 1),(1, 2),(1, 3),(1, 4),(1, 5),(2, 2),(2, 3),(2, 4),(2, 5),(3, 3),(3, 4),(3, 5),(4, 4),(4, 5),(5, 5),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 0),(0, 2),(0, 2),(0, 2),(0, 2),(0, 2),(0, 2),(0, 2),(0, 2),(0, 2),(0, 2),(0, 3),(0, 3),(0, 3),(0, 3),(0, 3),(0, 3),(0, 3),(0, 3),(0, 3),(0, 3),(0, 5),(0, 5),(0, 5),(0, 5),(0, 5),(0, 5),(0, 5),(0, 5),(0, 5),(0, 5),(1, 1),(1, 1),(1, 1),(1, 1),(1, 1),(1, 1),(1, 1),(1, 1),(1, 1),(1, 1),(1, 2),(1, 2),(1, 2),(1, 2),(1, 2),(1, 2),(1, 2),(1, 2),(1, 2),(1, 2),(1, 3),(1, 3),(1, 3),(1, 3),(1, 3),(1, 3),(1, 3),(1, 3),(1, 3),(1, 3),(1, 4),(1, 4),(1, 4),(1, 4),(1, 4),(1, 4),(1, 4),(1, 4),(1, 4),(1, 4),(2, 2),(2, 2),(2, 2),(2, 2),(2, 2),(2, 2),(2, 2),(2, 2),(2, 2),(2, 2),(3, 3),(3, 3),(3, 3),(3, 3),(3, 3),(3, 3),(3, 3),(3, 3),(3, 3),(3, 3),(4, 4),(4, 4),(4, 4),(4, 4),(4, 4),(4, 4),(4, 4),(4, 4),(4, 4),(4, 4),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5),(0, 1),(0, 4),(1, 5),(2, 3),(2, 4),(2, 5),(3, 4),(3, 5),(4, 5),(5, 5)]
def fastSep (N J b : Nat) (ws : List Nat) : Bool :=
  (ws.foldr (fun w acc => acc ||| ((w >>> N) ^^^ (w >>> (N+J)))) 0 &&& b) == b
def fastMon (N J b : Nat) (ws : List Nat) : Bool :=
  (ws.foldr (fun w acc => acc ||| ((w >>> N) &&& (b ^^^ (w >>> (N+J))))) 0 &&& b) == b
def fastCheck (N J b k : Nat) (ws : List Nat) :=
  decide (ws.length ≤ k+2) && fastSep N J b ws &&
    (ws.length != k+2 || fastMon N J b ws)
def packed : Nat := 2^110-1
lemma packed_ok : maskN 110=packed := by decide +kernel
def viable (k : Nat) (ws : List Nat) : Prop :=
  ws.Nodup ∧ live bop (uopN MK true) G k ws.toFinset
def placeWire (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b::bs => if a ≤ b then a::b::bs else b::placeWire a bs
def orderWires : List Nat → List Nat
  | [] => []
  | a::xs => placeWire a (orderWires xs)
theorem placeWire_perm (a : Nat) (xs : List Nat) : (placeWire a xs).Perm (a::xs) := by
  induction xs with
  | nil => exact .refl _
  | cons b bs ih =>
    simp only [placeWire]
    split
    · exact .refl _
    · exact (ih.cons b).trans (.swap _ _ _)
theorem orderWires_perm (ws : List Nat) : (orderWires ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons a xs ih => exact (placeWire_perm a _).trans (ih.cons a)
theorem viable_sort {k ws} (h : viable k ws) : viable k (orderWires ws) := by
  have hp := orderWires_perm ws
  have he : (orderWires ws).toFinset = ws.toFinset := by
    ext v
    simpa only [List.mem_toFinset] using (hp.mem_iff : v ∈ _ ↔ v ∈ _)
  exact ⟨hp.nodup_iff.mpr h.1, he ▸ h.2⟩
theorem viable_step {k ws} (h : viable (k+1) ws) :
    viable k ws ∨ ∃ c ∈ kidsN MK true ws, viable k c := by
  obtain ⟨hn,h⟩ := h
  rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, needed, hs, tail⟩
  · exact Or.inl ⟨hn,skip⟩
  · right
    obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have hzc : ws.contains z = false := by simpa using fun hh => hout (List.mem_toFinset.mpr hh)
    have go {a b : ℕ} (perm : ws.Perm (a :: b :: r)) (hm : (a,b,r) ∈ pairs ws)
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ bop a b) :
        ∃ c ∈ kidsN MK true ws, viable k c := by
      obtain ⟨kept,hk,hnk,hfin⟩ := recover_kept perm hn hset
      have hnew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      refine ⟨z::kept, List.mem_append_left _ (List.mem_flatMap.mpr ⟨(a,b,r),hm,?_⟩),
        List.nodup_cons.mpr ⟨hnew,hnk⟩, by simpa [hfin] using tail⟩
      apply List.mem_flatMap.mpr
      refine ⟨z, ?_, ?_⟩
      · simpa [bop] using hop
      · simp only [hzc, Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨kept,hk,rfl⟩
    rcases hm with d | s
    · exact go hp d hs hz
    · exact go (hp.trans (.swap _ _ _)) s (by rw [hs, Finset.insert_comm]) (bop_comm a b ▸ hz)
  · right
    obtain ⟨r, hm, hp⟩ := pick_one (List.mem_toFinset.mp ha)
    simp only [uopN, ite_true, Finset.mem_singleton] at hz
    subst hz
    have hzc : ws.contains (MK ^^^ a) = false := by simpa using fun hh => hout (List.mem_toFinset.mpr hh)
    obtain ⟨kept,hk,hnk,hfin⟩ := recover_kept1 hp hn hs
    have hnew : (MK ^^^ a) ∉ kept := by
      intro hu
      apply hout
      rw [hs]
      exact Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu))
    refine ⟨(MK ^^^ a)::kept, List.mem_append_right _ ?_,
      List.nodup_cons.mpr ⟨hnew,hnk⟩, by simpa [hfin] using tail⟩
    simp only [ite_true]
    apply List.mem_flatMap.mpr
    refine ⟨(a,r),hm,?_⟩
    simp only [hzc, Bool.false_eq_true, ite_false]
    exact List.mem_map.mpr ⟨kept,hk,rfl⟩
theorem grow {k ws} (h : viable k ws) : viable (k+1) ws :=
  ⟨h.1, Or.inl h.2⟩
theorem advance {k ws} (h : viable (k+1) ws) :
    ws = [G] ∨ ∃ c ∈ kidsN MK true ws, viable k c := by
  induction k with
  | zero =>
    rcases viable_step h with h | h
    · exact Or.inl (singleton_list h.1 h.2)
    · exact Or.inr h
  | succ k ih =>
    rcases viable_step h with h | h
    · rcases ih h with eq | ⟨c,hc,hv⟩
      · exact Or.inl eq
      · exact Or.inr ⟨c,hc,grow hv⟩
    · exact Or.inr h
def passes : Nat → List Nat → Bool
  | 0,ws => ws == [G]
  | k+1,ws => fastCheck 21 110 packed k ws
theorem passes_of {k ws} (h : viable k ws) : passes k ws = true := by
  cases k with
  | zero => exact beq_iff_eq.mpr (singleton_list h.1 h.2)
  | succ k =>
    have p : (List.range 110).all (fun j => (G.testBit (21+j) && !G.testBit (21+110+j)) &&
        (MK.testBit (21+j) == MK.testBit (21+110+j))) = true := by decide +kernel
    have hall : ∀ pq ∈ prsOf 21 110, (G.testBit pq.1 = true ∧ G.testBit pq.2 = false) ∧
        MK.testBit pq.1 = MK.testBit pq.2 := by
      intro pq hp
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      simpa only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] using List.all_eq_true.mp p j hj
    have hd : ∀ pq ∈ prsOf 21 110, Dpq pq G := by
      intro pq hp
      obtain ⟨⟨h1,h2⟩,_⟩ := hall pq hp
      simp [Dpq,h1,h2]
    have hc := chk_of_live G MK 21 110 true hd (fun pq hp => (hall pq hp).2)
      (fun pq hp => (hall pq hp).1) h.1 h.2
    simpa only [passes,chk,fastCheck,fastSep,fastMon,sepF,monF,packed_ok,Bool.true_and] using hc
def children (w : List Nat) := if w == [G] then [w] else kidsN MK true w
def directed (p : Nat × Nat) (d : Bool) (w : Nat) :=
  w.testBit p.1 = d ∧ w.testBit p.2 = !d
def wanted (p : Nat × Nat) := directed p true G ∧ MK.testBit p.1 = true ∧ MK.testBit p.2 = true
def covers (s : Finset Nat) (f : Nat → Bool) :=
  ∀ p, wanted p → ∃ w ∈ s, directed p (f w) w
theorem bop_dir {p d a b z} (hz : z ∈ bop a b) (hd : directed p d z) :
    directed p d a ∨ directed p d b := by
  cases d with
  | true => exact bop_O p a b z hz hd
  | false =>
    obtain h | h := bop_O (p.2,p.1) a b z hz ⟨hd.2,hd.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr ⟨h.2,h.1⟩
theorem covers_tight {k s} (h : live bop (uopN MK true) G k s) (hc : s.card = k+1) :
    covers s (fun _ => true) := by
  intro p hp
  exact live_tight _ hp.1 (fun a b z hz hd => bop_dir hz hd) h hc
theorem covers_bin {a b z : Nat} {rest : Finset Nat} {f f' : Nat → Bool}
    (hz : z ∈ bop a b) (h : covers (insert z rest) f)
    (ha : f' a = f z) (hb : f' b = f z) (hr : ∀ w ∈ rest, f' w = f w) :
    covers (insert a (insert b rest)) f' := by
  intro p hp
  obtain ⟨w, hw, hd⟩ := h p hp
  rcases Finset.mem_insert.mp hw with rfl | hw
  · obtain hd | hd := bop_dir hz hd
    · exact ⟨a,by simp,ha ▸ hd⟩
    · exact ⟨b,by simp,hb ▸ hd⟩
  · exact ⟨w,by simp [hw],hr w hw ▸ hd⟩
theorem covers_slack {k s} (h : live bop (uopN MK true) G k s) (hc : k ≤ s.card) :
    ∃ f, covers s f := by
  induction k generalizing s with
  | zero =>
    change s = {G} at h
    subst s
    exact ⟨fun _ => true, fun p hp => ⟨G,by simp,hp.1⟩⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip (by omega)
    · have hzr : z ∉ rest := fun hr => hout (by simp [hr])
      have hcard := live_card tail
      have hzi := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      by_cases hit : a ∈ rest ∨ b ∈ rest
      · have hsmall : (insert a (insert b rest)).card ≤ rest.card + 1 := by
          rcases hit with aok | bok
          · rw [Finset.insert_comm,Finset.insert_eq_of_mem aok]
            exact h2
          · rw [Finset.insert_eq_of_mem bok] at h1 ⊢
            exact h1
        have c := covers_tight tail (by omega)
        exact ⟨fun _ => true,covers_bin hz c rfl rfl (fun _ _ => rfl)⟩
      · obtain ⟨f,hf⟩ := ih tail (by omega)
        let f' := fun w => if w ∈ rest then f w else f z
        have hna : a ∉ rest := fun hm => hit (Or.inl hm)
        have hnb : b ∉ rest := fun hm => hit (Or.inr hm)
        exact ⟨f',covers_bin hz hf (by simp [f',hna])
          (by simp [f',hnb]) (by intro w hw; simp [f',hw])⟩
    · have hzr : z ∉ rest := fun hr => hout (by simp [hr])
      have hcard := live_card tail
      have hzi := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a rest
      have c := covers_tight tail (by omega)
      have haout : a ∉ rest := by
        intro ha
        rw [Finset.insert_eq_of_mem ha] at hc
        omega
      simp only [uopN,ite_true,Finset.mem_singleton] at hz
      subst z
      refine ⟨fun w => decide (w ≠ a),?_⟩
      intro p hp
      obtain ⟨w,hw,hd⟩ := c p hp
      rcases Finset.mem_insert.mp hw with rfl | hw
      · refine ⟨a,by simp,?_⟩
        simp only [directed,Nat.testBit_xor,hp.2.1,hp.2.2] at hd
        simp [directed] at hd ⊢
        exact hd
      · exact ⟨w,by simp [hw],by simpa [show w ≠ a from fun e => haout (e ▸ hw)] using hd⟩
def separationBits (w : Nat) := (w >>> 21) ^^^ (w >>> 131)
def forwardBits (w : Nat) := (w >>> 21) &&& (packed ^^^ (w >>> 131))
def reverseBits (w : Nat) := (w >>> 131) &&& (packed ^^^ (w >>> 21))
theorem wanted_all : ∀ i < 110, wanted (21+i,131+i) := by
  have hf : (List.range 110).all (fun i => (G.testBit (21+i) && !G.testBit (131+i)) &&
      MK.testBit (21+i) && MK.testBit (131+i)) = true := by decide +kernel
  intro i hi
  have h := List.all_eq_true.mp hf i (List.mem_range.mpr hi)
  simpa only [wanted,directed,Bool.and_eq_true,Bool.not_eq_true',Bool.not_true, and_assoc] using h
theorem packed_bit (i : Nat) : packed.testBit i = decide (i < 110) := by
  rw [← packed_ok,maskN_testBit]
def counters : List Nat → Nat × Nat
  | [] => (0,0)
  | w::rest => let p := counters rest
               let s := separationBits w
               (s ||| p.1,(s &&& p.1) ||| p.2)
theorem seen_bit {ws a i} (ha : a ∈ ws) (h : (separationBits a).testBit i = true) :
    (counters ws).1.testBit i = true := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [counters,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl | m
    · exact Or.inl h
    · exact Or.inr (ih m)
theorem repeated_bit {ws a b i} (hn : a ≠ b) (ha : a ∈ ws) (hb : b ∈ ws)
    (pa : (separationBits a).testBit i = true) (pb : (separationBits b).testBit i = true) :
    (counters ws).2.testBit i = true := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    simp only [counters,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    rcases List.mem_cons.mp ha with rfl | ma
    · exact Or.inl ⟨pa,seen_bit ((List.mem_cons.mp hb).resolve_left (Ne.symm hn)) pb⟩
    · rcases List.mem_cons.mp hb with rfl | mb
      · exact Or.inl ⟨pb,seen_bit ma pa⟩
      · exact Or.inr (ih ma mb)
def uniqueMask (ws : List Nat) := packed &&& (packed ^^^ (counters ws).2)
def quickPolarity (ws : List Nat) :=
  let u := uniqueMask ws
  ws.all (fun w => (u &&& forwardBits w == 0) || (u &&& reverseBits w == 0))
theorem dir_sep {i d w} (hd : directed (21+i,131+i) d w) : (separationBits w).testBit i = true := by
  cases d <;> simp [directed] at hd <;> simp [separationBits,Nat.testBit_xor,Nat.testBit_shiftRight,hd.1,hd.2]
theorem wrong_empty {ws f a} (hc : covers ws.toFinset f) (ha : a ∈ ws) :
    uniqueMask ws &&& (if f a then reverseBits a else forwardBits a) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [uniqueMask,Nat.testBit_and,Nat.testBit_xor,packed_bit,Nat.zero_testBit]
  by_cases hi : i<110
  · simp only [hi,decide_true,Bool.true_and,Bool.true_xor]
    obtain ⟨w,hw,hd⟩ := hc (21+i,131+i) (wanted_all i hi)
    by_cases he : w=a
    · subst w
      cases hh : f a <;> simp [directed,hh] at hd <;>
        simp [hh,forwardBits,reverseBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
          packed_bit,hi,hd.1,hd.2]
    · by_cases hsa : (separationBits a).testBit i = true
      · have b := repeated_bit he (List.mem_toFinset.mp hw) ha (dir_sep hd) hsa
        simp [b]
      · have eqb : a.testBit (21+i) = a.testBit (131+i) := by
          revert hsa
          simp only [separationBits,Nat.testBit_xor,Nat.testBit_shiftRight]
          cases a.testBit (21+i) <;> cases a.testBit (131+i) <;> decide
        cases hh : f a <;> simp [forwardBits,reverseBits,Nat.testBit_and,Nat.testBit_xor,
          Nat.testBit_shiftRight,packed_bit,hi,eqb]
  · simp [hi]
theorem quickPolarity_of {k ws} (hv : viable k ws) (ht : k ≤ ws.length) : quickPolarity ws = true := by
  obtain ⟨f,hc⟩ := covers_slack hv.2 (by rwa [List.toFinset_card_of_nodup hv.1])
  apply List.all_eq_true.mpr
  intro a ha
  have h := wrong_empty hc ha
  cases hh : f a <;> simp [hh] at h <;> simp [h]
theorem coreLive (X : List (List Bool)) (L : ℕ) (hX : ∀ x ∈ X, x.length = L) (tl : List Bool)
    (nt : Bool) (K Nt goal mask : ℕ) (init : List ℕ)
    (hN : X.length = Nt) (hgoal : enc tl = goal) (hmask : maskN Nt = mask)
    (hinit : ((List.range L).all (fun i => init.contains (beh X i)) &&
      init.contains 0 && init.contains mask) = true)
    (hnd : init.Nodup)
    (hsearch : ∀ l ∈ init.sublists, l.Nodup → live bop (uopN mask nt) goal K l.toFinset → False)
    (C : Circuit) (hF : ∀ g ∈ C.gates, okN nt g) (hs : C.size ≤ K)
    (hev : X.map (fun x => C.eval x) = tl) : False := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_range] at hinit
  obtain ⟨⟨hinp, h0⟩, hm⟩ := hinit
  have hinv : ∀ i, beh X i ∈ init.toFinset := by
    intro i
    rw [List.mem_toFinset]
    by_cases h : i < L
    · exact hinp i h
    · rw [beh_beyond hX (Nat.le_of_not_lt h)]; exact h0
  have hfin : beh (stepAll C.gates X) C.output = goal := by
    rw [← hgoal, ← hev, beh, stepAll_eq, List.map_map]
    rfl
  have hb := to_buildN nt Nt goal C.gates hF L X init.toFinset hX hN
    (by rw [hmask]; exact List.mem_toFinset.mpr hm) hinv C.output hfin
  rw [hmask] at hb
  have hb' := build_mono hb K hs
  obtain ⟨S, hS, hlive⟩ := compress hb'
  let l := init.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ init.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hnd.filter _
  have hl_fs : l.toFinset = S := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  exact hsearch l hl_sub hl_nd (hl_fs ▸ hlive)

def roots (k : Nat) := I.sublists.filter (passes k)
def closed (k : Nat) (table : List Nat → Bool) :=
  ∀ w, table w = true → ¬ viable k w
def pageHas (rows : List (List Nat)) (w : List Nat) := rows.contains w
def route (pivot : List Nat) (a b : List Nat → Bool) (w : List Nat) :=
  if compare w pivot = .lt then a w else b w
theorem route_closed {k p a b} (ha : closed k a) (hb : closed k b) : closed k (route p a b) := by
  intro w hw
  unfold route at hw
  split at hw
  · exact ha w hw
  · exact hb w hw
theorem nil_closed (k : Nat) : closed k (fun _ => false) := by simp [closed]
def signal (p : Nat × Nat) (d : Bool) (s : Finset Nat) (f : Nat → Bool) :=
  ∃ w ∈ s, f w = d ∧ directed p d w
def rectCovers (s : Finset Nat) (f : Nat → Bool) :=
  ∀ p, wanted p → ∀ q, wanted q →
    signal p true s f ∨ signal q true s f ∨ signal (p.1,q.2) false s f
theorem rect_plain {s f} (h : rectCovers s f) : covers s f := by
  intro p hp
  rcases h p hp p hp with ⟨w,hw,he,hd⟩ | ⟨w,hw,he,hd⟩ | ⟨w,hw,he,hd⟩ <;>
    exact ⟨w,hw,he ▸ hd⟩
theorem rect_tight {k s} (h : live bop (uopN MK true) G k s) (hc : s.card = k+1) :
    rectCovers s (fun _ => true) := by
  intro p hp q hq
  obtain ⟨w,hw,hd⟩ := covers_tight h hc p hp
  exact Or.inl ⟨w,hw,rfl,hd⟩
theorem rect_bin {a b z : Nat} {rest : Finset Nat} {f f' : Nat → Bool}
    (hz : z ∈ bop a b) (h : rectCovers (insert z rest) f)
    (ha : f' a = f z) (hb : f' b = f z) (hr : ∀ w ∈ rest, f' w = f w) :
    rectCovers (insert a (insert b rest)) f' := by
  have lift {p d} : signal p d (insert z rest) f → signal p d (insert a (insert b rest)) f' := by
    rintro ⟨w,hw,he,hd⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · obtain hd | hd := bop_dir hz hd
      · exact ⟨a,by simp,ha.trans he,hd⟩
      · exact ⟨b,by simp,hb.trans he,hd⟩
    · exact ⟨w,by simp [hw],(hr w hw).trans he,hd⟩
  intro p hp q hq
  exact (h p hp q hq).imp lift (fun h => h.imp lift lift)
theorem rect_slack {k s} (h : live bop (uopN MK true) G k s) (hc : k ≤ s.card) :
    ∃ f, rectCovers s f := by
  induction k generalizing s with
  | zero =>
    change s = {G} at h
    subst s
    exact ⟨fun _ => true, fun p hp _ _ => Or.inl ⟨G,by simp,rfl,hp.1⟩⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ |
        ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip (by omega)
    · have hzr : z ∉ rest := fun hr => hout (by simp [hr])
      have hcard := live_card tail
      have hzi := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      by_cases hit : a ∈ rest ∨ b ∈ rest
      · have hsmall : (insert a (insert b rest)).card ≤ rest.card + 1 := by
          rcases hit with aok | bok
          · rw [Finset.insert_comm,Finset.insert_eq_of_mem aok]
            exact h2
          · rw [Finset.insert_eq_of_mem bok] at h1 ⊢
            exact h1
        have c := rect_tight tail (by omega)
        exact ⟨fun _ => true,rect_bin hz c rfl rfl (fun _ _ => rfl)⟩
      · obtain ⟨f,hf⟩ := ih tail (by omega)
        let f' := fun w => if w ∈ rest then f w else f z
        have hna : a ∉ rest := fun hm => hit (Or.inl hm)
        have hnb : b ∉ rest := fun hm => hit (Or.inr hm)
        exact ⟨f',rect_bin hz hf (by simp [f',hna])
          (by simp [f',hnb]) (by intro w hw; simp [f',hw])⟩
    · have hzr : z ∉ rest := fun hr => hout (by simp [hr])
      have hcard := live_card tail
      have hzi := Finset.card_insert_of_notMem hzr
      have h1 := Finset.card_insert_le a rest
      have c := covers_tight tail (by omega)
      have haout : a ∉ rest := by
        intro ha
        rw [Finset.insert_eq_of_mem ha] at hc
        omega
      simp only [uopN,ite_true,Finset.mem_singleton] at hz
      subst z
      refine ⟨fun w => decide (w ≠ a),?_⟩
      intro p hp q hq
      obtain ⟨v,hv,hp'⟩ := c p hp
      obtain ⟨w,hw,hq'⟩ := c q hq
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · right; right
          refine ⟨a,by simp,by simp,?_⟩
          have h1 := hp'.1
          have h2 := hq'.2
          simp [Nat.testBit_xor,hp.2.1,hq.2.2] at h1 h2
          exact ⟨h1,h2⟩
        · exact Or.inr (Or.inl ⟨w,by simp [hw],by simp [show w ≠ a from fun e => haout (e ▸ hw)],hq'⟩)
      · exact Or.inl ⟨v,by simp [hv],by simp [show v ≠ a from fun e => haout (e ▸ hv)],hp'⟩
def unionBits (piece : Nat → Nat) (ws : List Nat) :=
  ws.foldr (fun w acc => acc ||| piece w) 0
theorem unionBit {f ws w i} (hw : w ∈ ws) (hb : (f w).testBit i = true) :
    (unionBits f ws).testBit i = true := by
  rw [unionBits,foldr_or_testBit,List.any_eq_true]
  exact ⟨w,hw,hb⟩
def uncovered (u : Nat) (ws : List Nat) :=
  packed &&& (packed ^^^ unionBits (fun w => if u &&& reverseBits w = 0 then forwardBits w else 0) ws)
def rowLinks (u t : Nat) (ws : List Nat) :=
  unionBits (fun w => if u &&& forwardBits w = 0 ∧ w.testBit (21+t) = false then w >>> 131 else 0) ws
def colLinks (u t : Nat) (ws : List Nat) :=
  unionBits (fun w => if u &&& forwardBits w = 0 ∧ w.testBit (131+t) = true then packed ^^^ (w >>> 21) else 0) ws
def testAnchor (u missing t : Nat) (ws : List Nat) : Bool :=
  !missing.testBit t || (((missing &&& rowLinks u t ws) == missing) &&
    ((missing &&& colLinks u t ws) == missing))
def anchorOK (ws : List Nat) :=
  let u := uniqueMask ws
  let m := uncovered u ws
  testAnchor u m m.log2 ws && testAnchor u m (m &&& (packed ^^^ (m-1))).log2 ws
theorem hole_lt {u ws i} (h : (uncovered u ws).testBit i = true) : i < 110 := by
  simp only [uncovered,Nat.testBit_and,packed_bit,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1
theorem no_positive {ws f i} (cover : covers ws.toFinset f)
    (hole : (uncovered (uniqueMask ws) ws).testBit i = true) :
    ¬ signal (21+i,131+i) true ws.toFinset f := by
  rintro ⟨w,hw,sg,hd⟩
  have hi := hole_lt hole
  have allowed := wrong_empty cover (List.mem_toFinset.mp hw)
  simp only [sg,ite_true] at allowed
  have good : (forwardBits w).testBit i = true := by
    simp only [forwardBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,packed_bit,hi,
      decide_true,hd.1,hd.2]; decide
  have seen : (unionBits (fun w => if uniqueMask ws &&& reverseBits w = 0 then forwardBits w else 0) ws).testBit i = true := by
    apply unionBit (List.mem_toFinset.mp hw)
    simpa [allowed] using good
  simp [uncovered,Nat.testBit_and,Nat.testBit_xor,packed_bit,hi,seen] at hole
theorem contained {a b : Nat} (h : ∀ i, a.testBit i = true → b.testBit i = true) :
    a &&& b = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases he : a.testBit i with
  | false => rfl
  | true => simp [h i he]
theorem anchor_of_rect {ws f} (c : rectCovers ws.toFinset f) (t : Nat) :
    testAnchor (uniqueMask ws) (uncovered (uniqueMask ws) ws) t ws = true := by
  let m := uncovered (uniqueMask ws) ws
  change (!m.testBit t || (((m &&& rowLinks (uniqueMask ws) t ws) == m) &&
    ((m &&& colLinks (uniqueMask ws) t ws) == m))) = true
  by_cases ht : m.testBit t = true
  · simp only [ht,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq]
    have cover := rect_plain c
    have pt := wanted_all t (hole_lt ht)
    have negWitness {i j} (hi : m.testBit i = true) (hj : m.testBit j = true) :
        signal (21+i,131+j) false ws.toFinset f :=
      ((c _ (wanted_all i (hole_lt hi)) _ (wanted_all j (hole_lt hj))).resolve_left (no_positive cover hi)).resolve_left (no_positive cover hj)
    constructor
    · apply contained
      intro i hi
      obtain ⟨w,hw,sg,hd⟩ := negWitness ht hi
      have perm := wrong_empty cover (List.mem_toFinset.mp hw)
      simp only [sg,Bool.false_eq_true,ite_false] at perm
      unfold rowLinks
      apply unionBit (List.mem_toFinset.mp hw)
      simp [perm,hd.1,hd.2,Nat.testBit_shiftRight]
    · apply contained
      intro i hi
      obtain ⟨w,hw,sg,hd⟩ := negWitness hi ht
      have perm := wrong_empty cover (List.mem_toFinset.mp hw)
      simp only [sg,Bool.false_eq_true,ite_false] at perm
      unfold colLinks
      apply unionBit (List.mem_toFinset.mp hw)
      simp [perm,hd.1,hd.2,Nat.testBit_shiftRight,Nat.testBit_xor,packed_bit,hole_lt hi]
  · simp [show m.testBit t = false from by simpa using ht]
theorem anchor_of {k ws} (h : viable k ws) (ht : k ≤ ws.length) : anchorOK ws = true := by
  obtain ⟨f,c⟩ := rect_slack h.2 (by rwa [List.toFinset_card_of_nodup h.1])
  simp only [anchorOK,anchor_of_rect c,Bool.and_self]
abbrev Summary := Nat × Nat × Nat
def addWire (w : Nat) (m : Summary) : Summary :=
  (m.1+1,m.2.1 ||| separationBits w,m.2.2 ||| forwardBits w)
def summarize : List Nat → Summary
  | [] => (0,0,0)
  | w::r => addWire w (summarize r)
theorem extendSummary (w r) : addWire w (summarize r) = summarize (w::r) := rfl
theorem summary_len (ws : List Nat) : (summarize ws).1 = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [summarize,addWire,List.length_cons,ih]
theorem summary_sep (ws : List Nat) :
    (summarize ws).2.1 = ws.foldr (fun w acc => acc ||| separationBits w) 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [summarize,addWire,List.foldr_cons,ih]
theorem summary_mon (ws : List Nat) :
    (summarize ws).2.2 = ws.foldr (fun w acc => acc ||| forwardBits w) 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [summarize,addWire,List.foldr_cons,ih]
def quickCan : Nat → List Nat → Bool
  | 0,ws => ws == [G]
  | k+1,ws =>
    let n := ws.length
    if n > k+2 then false else
    if n = k+2 then fastMon 21 110 packed ws else
    fastSep 21 110 packed ws && (n != k+1 || (quickPolarity ws && anchorOK ws))
theorem quickCan_of {k ws} (h : viable k ws) : quickCan k ws = true := by
  have hp := passes_of h
  cases k with
  | zero => exact hp
  | succ k =>
    simp only [passes,fastCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne] at hp
    obtain ⟨⟨sz,sep⟩,tight⟩ := hp
    by_cases hi : ws.length = k+2
    · simp [quickCan, Nat.not_lt_of_ge sz,hi,tight.resolve_left (not_not_intro hi)]
    · by_cases eq : ws.length = k+1
      · have pol := quickPolarity_of (show viable (k+1) ws from h) (Nat.le_of_eq eq.symm)
        have r := anchor_of (show viable (k+1) ws from h) (Nat.le_of_eq eq.symm)
        simp [quickCan,Nat.not_lt_of_ge sz,hi,sep,eq,pol,r]
      · simp [quickCan,Nat.not_lt_of_ge sz,hi,sep,eq]
def verifyStep (k : Nat) (dest : List Nat → Bool) (w : List Nat) :=
  (children w).all (fun c => !quickCan k c || dest (orderWires c))
theorem verify_edge {k dest w} (down : closed k dest) (check : verifyStep k dest w = true) :
    ¬ viable (k+1) w := by
  intro h
  have hh : ∃ c ∈ children w, viable k c := by
    by_cases he : w = [G]
    · subst w
      exact ⟨[G], by simp [children], ⟨by simp, by
        have h0 : live bop (uopN MK true) G 0 ([G] : List Nat).toFinset := by simp [live]
        exact (show ∀ n, live bop (uopN MK true) G n ([G] : List Nat).toFinset from
          fun n => Nat.rec h0 (fun _ ih => Or.inl ih) n) k⟩⟩
    · obtain ⟨c,hc,v⟩ := (advance h).resolve_left he
      exact ⟨c,by simpa [he,children] using hc,v⟩
  obtain ⟨c,hc,v⟩ := hh
  have ok := List.all_eq_true.mp check c hc
  have ok' : dest (orderWires c) = true := by simpa only [quickCan_of v,Bool.not_true,Bool.false_or] using ok
  exact down _ ok' (viable_sort v)
theorem verify_page {k dest rows} (down : closed k dest)
    (test : rows.all (verifyStep k dest) = true) : closed (k+1) (pageHas rows) := by
  intro w hw
  exact verify_edge down (List.all_eq_true.mp test w (List.contains_iff_mem.mp hw))
def canM (k : Nat) (m : Summary) (ws : List Nat) : Bool :=
  match k with
  | 0 => ws == [G]
  | j+1 => if m.1 > j+2 then false else if m.1 = j+2 then (m.2.2 &&& packed) == packed
    else ((m.2.1 &&& packed) == packed) && (m.1 != j+1 || (quickPolarity ws && anchorOK ws))
theorem canM_correct (k ws) : canM k (summarize ws) ws = quickCan k ws := by
  cases k with
  | zero => rfl
  | succ j => simp only [canM,quickCan,summary_len,summary_mon,summary_sep,fastMon,fastSep,
      forwardBits,separationBits]
def coveredM (k : Nat) (dest : List Nat → Bool) (z : Nat) (m : Summary) (xs : List Nat) :=
  !canM k (addWire z m) (z::xs) || dest (orderWires (z::xs))
theorem coveredM_eq (k dest z xs) : coveredM k dest z (summarize xs) xs =
    (!quickCan k (z::xs) || dest (orderWires (z::xs))) := by
  unfold coveredM
  rw [← show summarize (z::xs) = addWire z (summarize xs) by rfl,canM_correct]
def checkBin (k : Nat) (dest : List Nat → Bool) (ws : List Nat) (a b : Nat) (r : List Nat) :=
  let m := summarize r
  let ma := addWire a m
  let mb := addWire b m
  let mab := addWire a mb
  [a &&& b,a ||| b].all (fun z => ws.contains z ||
    (coveredM k dest z m r && coveredM k dest z ma (a::r) &&
     coveredM k dest z mb (b::r) && coveredM k dest z mab (a::b::r)))
def checkUn (k : Nat) (dest : List Nat → Bool) (ws : List Nat) (a : Nat) (r : List Nat) :=
  let m := summarize r
  let z := MK ^^^ a
  ws.contains z || (coveredM k dest z m r && coveredM k dest z (addWire a m) (a::r))
def checkParent (k : Nat) (dest : List Nat → Bool) (ws : List Nat) :=
  if ws == [G] then !quickCan k ws || dest (orderWires ws) else
    (pairs ws).all (fun t => checkBin k dest ws t.1 t.2.1 t.2.2) &&
    (singles ws).all (fun t => checkUn k dest ws t.1 t.2)
theorem checkParent_eq (k dest ws) : checkParent k dest ws = verifyStep k dest ws := by
  unfold checkParent verifyStep children
  split
  · simp_all
  · rename_i h
    simp only [h,ite_false,kidsN,ite_true,List.all_append,List.all_flatMap]
    congr 1
    · apply List.all_congr rfl
      intro t
      unfold checkBin
      apply List.all_congr rfl
      intro z
      cases hz : ws.contains z <;> simp [hz,keepChoices,extendSummary,coveredM_eq,Bool.and_assoc]
    · apply List.all_congr rfl
      intro t
      unfold checkUn
      dsimp only
      cases hz : ws.contains (MK ^^^ t.1) <;> simp [hz,extendSummary,coveredM_eq,Bool.and_assoc]
theorem parent_page {k dest rows} (down : closed k dest)
    (test : rows.all (checkParent k dest) = true) : closed (k+1) (pageHas rows) :=
  verify_page down (by simpa only [funext (checkParent_eq k dest)] using test)
def radix : Nat := 2^241
def numFrom (ws : List Nat) (initial : Nat) := ws.foldl (fun acc w => acc * radix + w) initial
def numKey (ws : List Nat) := numFrom ws 1
def unpack : Nat → Nat → List Nat → List Nat
  | 0,_,acc => acc
  | d+1,x,acc => if x = 1 then acc else unpack d (x/radix) ((x%radix)::acc)
def bounded (ws : List Nat) := ws.all (fun w => decide (w < radix))
theorem radix_big : 1 < radix := by decide +kernel
theorem unpack_from {ws d a} (ha : 0 < a) (hws : bounded ws = true) (hlen : ws.length ≤ d)
    (acc : List Nat) : unpack d (numFrom ws a) acc =
      unpack (d-ws.length) a (ws ++ acc) := by
  induction ws generalizing d a acc with
  | nil => simp [numFrom]
  | cons w r ih =>
    cases d with
    | zero => simp at hlen
    | succ d =>
      obtain ⟨hw,hr⟩ : w < radix ∧ bounded r = true := by simpa [bounded] using hws
      have rpos : 0 < radix := Nat.zero_lt_of_lt radix_big
      have hpos : 1 < a*radix+w := by
        have := radix_big
        have h := Nat.le_mul_of_pos_left radix ha
        omega
      change unpack (d+1) (numFrom r (a*radix+w)) acc = _
      rw [ih (Nat.zero_lt_of_lt hpos) hr (by simp at hlen; omega)]
      have hd : r.length ≤ d := by simp at hlen; omega
      rw [show d+1-r.length = (d-r.length)+1 by omega,unpack,if_neg (by omega : a*radix+w ≠ 1)]
      rw [Nat.mul_comm a radix,Nat.mul_add_div rpos,Nat.div_eq_of_lt hw,Nat.add_zero,Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hw]
      simp only [List.length_cons,List.cons_append]
      congr 1 <;> omega
def acceptKey (book : Nat → Bool) (ws : List Nat) :=
  book (numKey ws) && decide (ws.length ≤ 12) && bounded ws
def keyClosed (k : Nat) (book : Nat → Bool) :=
  ∀ key, book key = true → ¬viable k (unpack 12 key [])
theorem liftClosed {k book} (h : keyClosed k book) : closed k (acceptKey book) := by
  intro ws hw hv
  simp only [acceptKey,Bool.and_eq_true,decide_eq_true_eq] at hw
  have eq := unpack_from (a := 1) (by decide) hw.2 hw.1.2 []
  have base : ∀ n acc, unpack n 1 acc = acc := by intro n acc; cases n <;> simp [unpack]
  simp only [base,List.append_nil] at eq
  exact h _ hw.1.1 (eq.symm ▸ hv)
def keyMem : Nat → Nat → List Nat → Nat → Bool
  | 0,_,_,_ => false
  | d+1,n,ks,x => if n=0 then false else
    let i := n/2
    match ks[i]? with
    | none => false
    | some p => if x=p then true else if x<p then keyMem d i ks x else keyMem d (n-i-1) (ks.drop (i+1)) x
theorem keyMem_sound {d n ks x} (h : keyMem d n ks x = true) : x ∈ ks := by
  induction d generalizing n ks with
  | zero => simp [keyMem] at h
  | succ d ih =>
    simp only [keyMem] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i p eq
        split at h
        · rename_i e; exact e ▸ List.mem_of_getElem? eq
        · split at h
          · exact ih h
          · exact List.mem_of_mem_drop (ih h)
def compactWireGroup (q : Nat) : List Nat := (if q < 40 then (if q < 20 then (if q < 10 then (if q < 5 then (if q < 2 then (if q < 1 then [0,4194308,8388616,0xc0000c,16777248,20971556,25165864,29360172,31457325,67108992,71303300,83886240,0x8000100,0x8800108,0x9000120,0xc000180] else [268435968,285213216,335544960,402653952,503317440,4294967298,4299161606,4303355914,4307550222,4311744546,4315938854,4318036007,4320133162,4322230315,4326424623,4362076290]) else (if q < 3 then [4429185282,4496294274,4529848770,4563403266,4630512258,4664066754,4697621250,4731175746,4798284738,8589934608,8594128916,8598323224,8604614685,8606711856,8610906164,8613003317] else (if q < 4 then [8615100472,8617197625,8621391933,8688500925,8755609917,8858370576,8889827901,9124709373,0x300000012,0x300400016,0x300600017,0x30080001a,0x300a0001b,0x300e0001f,0x301000032,0x301200033] else [0x301400036,0x301600037,0x30180003a,0x301a0003b,0x301e0003f,0x304000092,0x305e000bf,0x308000112,0x309e0013f,0x30de001bf,0x311e0023f,0x315e002bf,0x319e0033f,0x31fe003ff,0x400000400,0x401000420]))) else (if q < 7 then (if q < 6 then [0x404000480,0x4054004a4,0x408000500,0x409800528,0x410000600,0x41e0007c0,0x500000402,0x504000482,0x5060004c2,0x508000502,0x50a000542,0x50c000582,0x50e0005c2,0x50fe005ef,0x510000602,0x512000642] else [0x514000682,0x5160006c2,0x518000702,0x51a000742,0x51e0007c2,0x51e4007c6,0x51e8007ca,0x51ec007ce,0x51f0007e2,0x51f4007e6,0x51f8007ea,0x51fe007ef,0x611000630,0x700000412,0x701e0043f,0x705e004bf]) else (if q < 8 then [0x709e0053f,0x70fe005ff,0x711e0063f,0x7176006f7,0x717e006ff,0x71ba0077b,0x71be0077f,0x71e0007d2,0x71e4007d6,0x71e8007da,0x71f0007f2,0x71f6007f7,0x71fa007fb,0x71fe007ff,0x800001000,0x800401004] else (if q < 9 then [0x800801008,0x801001020,0x804001080,0x808001100,0x860e0980d,0x86e0099c0,0x86ee099cd,0x86fe099ed,0x900001002,0x90480108a,0x908401106,0x96ee099cf,0x96fe099ef,0xa01e0103d,0xb00001012,0xb01e0103f] else [0xb05e010bf,0xb09e0113f,0xb6fe099ff,0xd00001402,0xd1e0017c2,0xd1e4017c6,0xd1e8017ca,0xd7e009fc2,0xd7ee09fcf,0xf1fe017ff,68719484928,68723679236,68736262176,68786593920,68987920896,71773203136])))) else (if q < 15 then (if q < 12 then (if q < 11 then [72981195712,73014452226,73287082502,77309419536,77340876861,80000329749,80394595069,81604386834,81635844159,81671495826,81702953151,81904280127,84664396503,84681173751,84689562367,85880777695] else [85897554943,90194322434,90697639874,90701834182,93382258626,99287574482,99319031807,0x17be642fd7,0x17bfe42fff,0x1800003000,0x1800403004,0x1801003020,0x1804003080,0x1818003300,0x1820003800,0x1820403804]) else (if q < 13 then [0x1824003880,0x1824403884,0x18254038a4,0x18fe04bbc0,0x1900003002,0x1924003882,0x193e403bc6,0x1a00803018,0x1a20e0381d,0x1b00003012,0x1b0080301a,0x1b01e0303f,0x1b0480309a,0x1b21e0383f,0x1b24e0389f,0x1b25e038bf] else (if q < 14 then [0x1bfee4bbdf,0x1bffe4bbff,0x1d00003402,0x1d1e0037c2,0x1d24003c82,0x1d3e003fc2,0x1d3e403fc6,0x2000004000,0x2000404004,0x2001004020,0x2004004080,0x2004404084,0x2100004002,0x21050040a2,0x2201e0403d,0x2300004012] else [0x2301e0403f,0x2305e040bf,0x2400004400,0x2401004420,0x2500004402,0x2500404406,0x251e0047c2,0x251e4047c6,0x251f0047e2,0x2701e0443f,0x271fe047ff,0x2800005000,0x2800405004,0x2801805028,0x2821e0582d,0x2824405884]))) else (if q < 17 then (if q < 16 then [0x2925e058af,0x2b01e0503f,0x2b25e058bf,0x2d1e0057c2,0x2d2e405dc6,0x2d3e405fc6,0x3000006000,0x3000406004,0x3024406884,0x3201006030,0x3301e0603f,0x33050060b2,0x33256068b7,0x3325e068bf,0x351e0067c2,0x3536406ec6] else [0x353e406fc6,0x3800007000,0x3800407004,0x3820007800,0x3820407804,0x3824007880,0x3824407884,0x3824c0788c,0x38254078a4,0x3825c078ac,0x3825e078ad,0x382c407984,0x382cc0798c,0x3834407a84,0x383c407b84,0x3924007882]) else (if q < 18 then [0x3924407886,0x3924c0788e,0x39254078a6,0x3925e078af,0x392c407986,0x3934407a86,0x393e407bc6,0x3a21e0783d,0x3a24407894,0x3a24c0789c,0x3a24e0789d,0x3a254078b4,0x3a256078b5,0x3a25e078bd,0x3a34407a94,0x3b01e0703f] else (if q < 19 then [0x3b21e0783f,0x3b24407896,0x3b24c0789e,0x3b24e0789f,0x3b254078b6,0x3b256078b7,0x3b25e078bf,0x3b2de079bf,0x3b35e07abf,0x3c24407c84,0x3c25407ca4,0x3c2c407d84,0x3c34407e84,0x3c3e007fc0,0x3c3e407fc4,0x3d24007c82] else [0x3d24407c86,0x3d2e407dc6,0x3d36407ec6,0x3d3e007fc2,0x3d3e407fc6,0x3d3ec07fce,0x3d3f407fe6,0x3f25e07cbf,0x3f3e407fd6,0x3f3fe07fff,0x4000010000,0x4000810008,0x4001010020,0x4008010100,0x4010010200,0x40da058340]))))) else (if q < 30 then (if q < 25 then (if q < 22 then (if q < 21 then [0x40fe058bc0,0x4100010002,0x411081020a,0x4200010010,0x4201e1003d,0x42c0a58019,0x42dbe5837d,0x4300010012,0x4301e1003f,0x4308010112,0x4309e1013f,0x4311e1023f,0x43daa5835b,0x43dba5837b,0x43dbe5837f,0x43fee58bdf] else [0x43ffe58bff,0x4500010402,0x451e0107c2,0x451e8107ca,0x45de0587c2,0x471e0107d2,0x471fe107ff,0x47dea587db,0x47dfe587ff,0x4800011000,0x4800811008,0x4801011020,0x4808011100,0x4814011280,0x4840019000,0x4840819008]) else (if q < 23 then [0x4848019100,0x4848819108,0x4849819128,0x48fe059bc0,0x4900011002,0x4948019102,0x495e8193ca,0x4a00411014,0x4a40e1901d,0x4b00011012,0x4b00411016,0x4b01e1103f,0x4b08411116,0x4b41e1903f,0x4b48e1911f,0x4b49e1913f] else (if q < 24 then [0x4bfee59bdf,0x4bffe59bff,0x4d00011402,0x4d1e0117c2,0x4d48019502,0x4d5e0197c2,0x4d5e8197ca,0x5000012000,0x5090052200,0x50fe05abc0,0x5200012010,0x5280052010,0x5290052210,0x5300012012,0x5301e1203f,0x530c012192] else [0x5390052212,0x5391e5223f,0x539e0523d2,0x53fee5abdf,0x53ffe5abff,0x551e0127c2,0x559e0527c2,0x5790052612,0x579e0527d2,0x5800013000,0x58e005b800,0x58fe05bbc0,0x58fe45bbc4,0x58fe85bbc8,0x58fee5bbcd,0x58ff05bbe0]))) else (if q < 27 then (if q < 26 then [0x58ff45bbe4,0x58ff85bbe8,0x58ffe5bbed,0x59fe05bbc2,0x59fee5bbcf,0x5a00013010,0x5ae0e5b81d,0x5ae1e5b83d,0x5afee5bbdd,0x5affe5bbfd,0x5b00013012,0x5b01e1303f,0x5be1e5b83f,0x5beee5b9df,0x5bf6e5badf,0x5bfae5bb5f] else [0x5bfe65bbd7,0x5bfea5bbdb,0x5bfee5bbdf,0x5bffe5bbff,0x5dfe05bfc2,0x5ffee5bfdf,0x5fffe5bfff,0x7824417884,0x7824c1788c,0x782c417984,0x7834417a84,0x78fe45fbc4,0x7a24417894,0x7ae4e5f89d,0x7b24417896,0x7b25e178bf]) else (if q < 28 then [0x7bfee5fbdf,0x7bffe5fbff,0x7d3e417fc6,0x8000020000,0x8000820008,0x8001020020,0x8008020100,0x8008820108,0x8100020002,0x8109020122,0x8201e2003d,0x8300020012,0x8301e2003f,0x8309e2013f,0x8400020400,0x8401020420] else (if q < 29 then [0x8500020402,0x850082040a,0x851e0207c2,0x851e8207ca,0x851f0207e2,0x8701e2043f,0x871fe207ff,0x8800021000,0x8800821008,0x8801421024,0x8841e2902d,0x8848829108,0x8949e2912f,0x8b01e2103f,0x8b49e2913f,0x8d1e0217c2] else [0x8d4e8295ca,0x8d5e8297ca,0xa000024000,0xa000c2400c,0xa001024020,0xa301e2403f,0xa51e0247c2,0xa96de2d9af,0xb824427884,0xb824c2788c,0xb8254278a4,0xb82c427984,0xbb25e278bf,0xbc24427c84,0xbd24c27c8e,0xbd3e427fc6])))) else (if q < 35 then (if q < 32 then (if q < 31 then [0xc000030000,0xc000830008,0xc048838108,0xc201030030,0xc301e3003f,0xc309030132,0xc349a3813b,0xc349e3813f,0xc51e0307c2,0xc55a83874a,0xc55e8387ca,0xc800031000,0xc800831008,0xc840039000,0xc840839008,0xc848039100] else [0xc848839108,0xc848c3910c,0xc849839128,0xc849c3912c,0xc849e3912d,0xc84c839188,0xc84cc3918c,0xc858839308,0xc85c839388,0xc948039102,0xc94883910a,0xc948c3910e,0xc94983912a,0xc949e3912f,0xc94c83918a,0xc95883930a]) else (if q < 33 then [0xc95e8393ca,0xca41e3903d,0xca48839118,0xca48c3911c,0xca48e3911d,0xca49839138,0xca49a39139,0xca49e3913d,0xca58839318,0xcb01e3103f,0xcb41e3903f,0xcb4883911a,0xcb48c3911e,0xcb48e3911f,0xcb4983913a,0xcb49a3913b] else (if q < 34 then [0xcb49e3913f,0xcb4de391bf,0xcb59e3933f,0xcc48839508,0xcc49839528,0xcc4c839588,0xcc58839708,0xcc5e0397c0,0xcc5e8397c8,0xcd48039502,0xcd4883950a,0xcd4e8395ca,0xcd5a83974a,0xcd5e0397c2,0xcd5e8397ca,0xcd5ec397ce] else [0xcd5f8397ea,0xcf49e3953f,0xcf5e8397da,0xcf5fe397ff,0xd84883b108,0xd848c3b10c,0xd84c83b188,0xd85883b308,0xd8fe87bbc8,0xda4883b118,0xdae8e7b91d,0xdb4883b11a,0xdb49e3b13f,0xdbfee7bbdf,0xdbffe7bbff,0xdd5e83b7ca]))) else (if q < 37 then (if q < 36 then [0xe84883d108,0xe848c3d10c,0xe84983d128,0xe84c83d188,0xeb49e3d13f,0xec4883d508,0xed48c3d50e,0xed5e83d7ca,0xf06cc3e98c,0xf824437884,0xf824c3788c,0xf84883f108,0xf848c3f10c,0xf86cc3f98c,0xf86dc3f9ac,0xf96cc3f98e] else [0xfa61e3f83d,0xfa65e3f8bd,0xfa69e3f93d,0xfa6de3f9bd,0xfb6de3f9bf,0xfd7ec3ffce,0xff7fe3ffff,0x10000080000,0x10001080020,0x10010080200,0x10100080002,0x10111080222,0x10200080010,0x10201e8003d,0x10210080210,0x10300080012]) else (if q < 38 then [0x10301e8003f,0x10311e8023f,0x10400080400,0x10401080420,0x10500080402,0x1051e0807c2,0x1051f0807e2,0x10700080412,0x10701e8043f,0x1071e0807d2,0x1071fe807ff,0x11000082000,0x11001482024,0x11200082010,0x112900c2210,0x11301e8203f] else (if q < 39 then [0x113916c2237,0x11391ec223f,0x1151e0827c2,0x11704082492,0x1171e0827d2,0x117960c26d2,0x1179e0c27d2,0x12000084000,0x12001084020,0x12200484014,0x12301e8403f,0x1251e0847c2,0x132b44c6a94,0x133b56c6ab7,0x133b5ec6abf,0x137b64c6ed6] else [0x137be4c6fd6,0x13824487884,0x138254878a4,0x13834487a84,0x13a24487894,0x13b24487896,0x13b25e878bf,0x13c24487c84,0x13d3e487fc6,0x13f24487c96,0x14000090000,0x14001890028,0x14200090010,0x142900d0210,0x14301e9003f,0x14391ad023b])))))) else (if q < 60 then (if q < 50 then (if q < 45 then (if q < 42 then (if q < 41 then [0x14391ed023f,0x1451e0907c2,0x14708090512,0x1471e0907d2,0x1479a0d0752,0x1479e0d07d2,0x150900d2200,0x151900d2202,0x15200092010,0x152800d2010,0x15281ed203d,0x152900d2210,0x152904d2214,0x152908d2218,0x15290cd221c,0x152910d2230] else [0x152914d2234,0x152918d2238,0x15291ed223d,0x152940d2290,0x152944d2294,0x152980d2310,0x152988d2318,0x1529c0d2390,0x153800d2012,0x15381ed203f,0x153900d2212,0x153904d2216,0x153908d221a,0x15390cd221e,0x153910d2232,0x153914d2236]) else (if q < 43 then [0x153916d2237,0x153918d223a,0x15391ad223b,0x15391ed223f,0x153940d2292,0x15395ed22bf,0x153980d2312,0x15399ed233f,0x1539e0d23d2,0x1549e0d27c0,0x1559e0d27c2,0x156900d2610,0x156910d2630,0x156940d2690,0x156980d2710,0x1569e0d27d0] else (if q < 44 then [0x157800d2412,0x157900d2612,0x15791ed263f,0x157920d2652,0x157940d2692,0x157960d26d2,0x157980d2712,0x1579a0d2752,0x1579e0d27d2,0x1579e4d27d6,0x1579e8d27da,0x1579f0d27f2,0x1579fed27ff,0x15a00093010,0x15a900d3210,0x15a904d3214] else [0x15a908d3218,0x15a940d3290,0x15a980d3310,0x15af0edba1d,0x15afe0dbbd0,0x15b900d3212,0x15b91ed323f,0x15bfeedbbdf,0x15bffedbbff,0x15f900d3612,0x15f9e0d37d2,0x15ffe0dbfd2,0x16800095000,0x16801895028,0x16a00495014,0x16b01e9503f]))) else (if q < 47 then (if q < 46 then [0x172900d6210,0x172904d6214,0x172910d6230,0x172940d6290,0x173900d6212,0x17391ed623f,0x176900d6610,0x177900d6612,0x177904d6616,0x1779e0d67d2,0x17824497884,0x17a24497894,0x17a900d7210,0x17aa1ed783d,0x17aa5ed78bd,0x17ab1ed7a3d] else [0x17ab44d7a94,0x17ab54d7ab4,0x17ab5ed7abd,0x17bb44d7a96,0x17bb5ed7abf,0x17fb44d7e96,0x17fbe4d7fd6,0x17fbfed7fff,0x180000a0000,0x180010a0020,0x182008a0018,0x18301ea003f,0x1851e0a07c2,0x198000a3000,0x198014a3024,0x19a008a3018]) else (if q < 48 then [0x19b01ea303f,0x1b8244a7884,0x1ba24ca789c,0x1c2d88f8318,0x1c3d9af833b,0x1c3d9ef833f,0x1c7da8f875a,0x1c7de8f87da,0x1c8488b9108,0x1c8498b9128,0x1c8588b9308,0x1ca488b9118,0x1cb488b911a,0x1cb49eb913f,0x1cc488b9508,0x1cd5e8b97ca] else (if q < 49 then [0x1cf488b951a,0x1d2900f2210,0x1d2908f2218,0x1d2910f2230,0x1d2980f2310,0x1d3900f2212,0x1d391ef223f,0x1d6900f2610,0x1d7900f2612,0x1d7908f261a,0x1d79e0f27d2,0x1d8488bb108,0x1da488bb118,0x1da900f3210,0x1dac1efb03d,0x1dac9efb13d] else [0x1dad1efb23d,0x1dad88fb318,0x1dad98fb338,0x1dad9efb33d,0x1dbd88fb31a,0x1dbd9efb33f,0x1dfd88fb71a,0x1dfde8fb7da,0x1dfdfefb7ff,0x1e8488bd108,0x1ea48cbd11c,0x1f2900f6210,0x1fafccffb9c,0x1fbfdeffbbf,0x1fffecfffde,0x22021704825])))) else (if q < 55 then (if q < 52 then (if q < 51 then [0x22426104cc0,0x22527704ce7,0x2253e104fc2,0x22d6ff0ddef,0x235b7746ee7,0x237b7746ef7,0x238257078a5,0x23c26507cc4,0x23d27707ce7,0x28041b28029,0x2844a128540,0x2854bb2856b,0x2855e1287c2,0x28d6ff29def,0x2a001f2402d,0x2a400124400] else [0x2a401124420,0x2a500124402,0x2a501f2442f,0x2a50f1245e2,0x2a51e1247c2,0x2a51f1247e2,0x2a56ff2cdef,0x2a701f2443f,0x2a86012d800,0x2a861f2d82d,0x2a86e12d9c0,0x2a86ff2d9ed,0x2a96ff2d9ef,0x2ab61f2d83f,0x2ac6e12ddc0,0x2ac6ef2ddcd]) else (if q < 53 then [0x2ac6f72dde5,0x2ac6fb2dde9,0x2ac6ff2dded,0x2ad67f2dcef,0x2ad6bf2dd6f,0x2ad6e12ddc2,0x2ad6ef2ddcf,0x2ad6f72dde7,0x2ad6fb2ddeb,0x2ad6ff2ddef,0x2ad7e12dfc2,0x2ad7ff2dfef,0x2af6ff2ddff,0x2b865f2f8ad,0x2bc24527c84,0x2bc25527ca4] else (if q < 54 then [0x2bc6e52fdc4,0x2bd25f27caf,0x2bd6ff2fdef,0x2c5dbb7876b,0x2c7dbb7877b,0x2c849b39129,0x2cc4a939548,0x2cd4bb3956b,0x2e869f3d92d,0x2ec4893d508,0x2ec4993d528,0x2ec6e93ddc8,0x2ed49f3d52f,0x2ed6ff3ddef,0x2f8e1f7f82d,0x2f8fff7fbed] else [0x2fae1f7f83d,0x2fcfe17ffc0,0x2fdfe17ffc2,0x2fdfff7ffef,0x2fffef7ffdf,0x2fffff7ffff,0x302813c0031,0x304921c0640,0x3059e1c07c2,0x307933c0673,0x30f933c1673,0x317b73c2ef3,0x317b77c2ef7,0x32400184400,0x32401184420,0x325171846e2]))) else (if q < 57 then (if q < 56 then [0x3251e1847c2,0x3251f1847e2,0x32701784437,0x32701f8443f,0x327b77c4ef7,0x330a01c6800,0x332a17c6835,0x332b77c6af5,0x333a1fc683f,0x333b77c6af7,0x334b61c6ec0,0x334b77c6ee5,0x334be1c6fc0,0x335b61c6ec2,0x335b77c6ee7,0x335be1c6fc2] else [0x336b77c6ef5,0x337a77c6cf7,0x337b37c6e77,0x337b67c6ed7,0x337b73c6ef3,0x337b77c6ef7,0x337b7fc6eff,0x337bf7c6ff7,0x337bffc6fff,0x33aa57c78b5,0x33c24587c84,0x33c25587ca4,0x33cb65c7ec4,0x33f25787cb7,0x33fb77c7ef7,0x347db3d8773]) else (if q < 58 then [0x347dbbd877b,0x356921d2650,0x372b17d6a35,0x376901d6610,0x376911d6630,0x376b61d6ed0,0x377b77d6ef7,0x377be1d6fd2,0x37ae1fdf83d,0x37cfe1dffc0,0x37dfe1dffc2,0x37ffefdffdf,0x37fff7dfff7,0x37ffffdffff,0x384001a0400,0x384011a0420] else (if q < 59 then [0x3851b1a0762,0x3851e1a07c2,0x3851f1a07e2,0x38701ba043b,0x38701fa043f,0x387dbbe877b,0x3a0001a4000,0x3a0011a4020,0x3a201fa403d,0x3a301fa403f,0x3a4001a4400,0x3a4011a4420,0x3a4015a4424,0x3a4019a4428,0x3a401da442c,0x3a401fa442d] else [0x3a4051a44a0,0x3a4055a44a4,0x3a4091a4520,0x3a4099a4528,0x3a40d1a45a0,0x3a4111a4620,0x3a4151a46a0,0x3a4191a4720,0x3a41e1a47c0,0x3a5001a4402,0x3a5011a4422,0x3a5015a4426,0x3a5019a442a,0x3a501fa442f,0x3a5051a44a2,0x3a5091a4522]))))) else (if q < 70 then (if q < 65 then (if q < 62 then (if q < 61 then [0x3a50f1a45e2,0x3a5111a4622,0x3a5171a46e2,0x3a51b1a4762,0x3a51e1a47c2,0x3a51f1a47e2,0x3a51f5a47e6,0x3a51f9a47ea,0x3a6001a4410,0x3a6011a4430,0x3a6015a4434,0x3a6017a4435,0x3a6019a4438,0x3a601ba4439,0x3a601fa443d,0x3a6111a4630] else [0x3a7001a4412,0x3a7007a4417,0x3a700ba441b,0x3a700fa441f,0x3a7011a4432,0x3a7013a4433,0x3a7015a4436,0x3a7017a4437,0x3a7019a443a,0x3a701ba443b,0x3a701fa443f,0x3a705fa44bf,0x3a709fa453f,0x3a711fa463f,0x3a71e1a47d2,0x3a71f1a47f2]) else (if q < 63 then [0x3a71ffa47ff,0x3ac001a5400,0x3ac011a5420,0x3ac015a5424,0x3ac019a5428,0x3ac051a54a0,0x3ac091a5520,0x3ac61fadc2d,0x3ac6ffadded,0x3ad1f1a57e2,0x3ad6ffaddef,0x3ad7ffadfef,0x3af01fa543f,0x3af6ffaddff,0x3b4001a6400,0x3b4011a6420] else (if q < 64 then [0x3b4015a6424,0x3b4051a64a0,0x3b4111a6620,0x3b4b71e6ee0,0x3b4fe1eefc0,0x3b51f1a67e2,0x3b5bf1e6fe2,0x3b6011a6430,0x3b6a17e6c35,0x3b7011a6432,0x3b701fa643f,0x3b7b77e6ef7,0x3b7b7fe6eff,0x3b7bf7e6ff7,0x3b7bffe6fff,0x3b7fffeefff] else [0x3b8201a7800,0x3b8215a7824,0x3b8245a7884,0x3b8255a78a4,0x3ba21fa783d,0x3ba25fa78bd,0x3bae1fef83d,0x3bb21fa783f,0x3bc001a7400,0x3bc011a7420,0x3bc015a7424,0x3bc191a7720,0x3bc215a7c24,0x3bc241a7c80,0x3bc245a7c84,0x3bc251a7ca0]))) else (if q < 67 then (if q < 66 then [0x3bc255a7ca4,0x3bc25da7cac,0x3bc2d5a7da4,0x3bc355a7ea4,0x3bcf7fefeed,0x3bcfe1effc0,0x3bd1f1a77e2,0x3bd241a7c82,0x3bd245a7c86,0x3bd255a7ca6,0x3bd3e1a7fc2,0x3bd3f5a7fe6,0x3bdfe1effc2,0x3be019a7438,0x3be21fa7c3d,0x3be241a7c90] else [0x3be255a7cb4,0x3be25fa7cbd,0x3bf019a743a,0x3bf01fa743f,0x3bf21fa7c3f,0x3bf241a7c92,0x3bf245a7c96,0x3bf255a7cb6,0x3bf257a7cb7,0x3bf25fa7cbf,0x3bf3ffa7fff,0x3bffffeffff,0x3c0c01f8000,0x3c2c1bf8039,0x3c2dbbf8379,0x3c3c1ff803f]) else (if q < 68 then [0x3c3dbbf837b,0x3c4da1f8740,0x3c4dbbf8769,0x3c4de1f87c0,0x3c5da1f8742,0x3c5dbbf876b,0x3c5de1f87c2,0x3c6dbbf8779,0x3c7cbbf857b,0x3c7d3bf867b,0x3c7dabf875b,0x3c7db3f8773,0x3c7dbbf877b,0x3c7dbff877f,0x3c7dfbf87fb,0x3c7dfff87ff] else (if q < 69 then [0x3cac9bf9139,0x3cc489b9508,0x3cc499b9528,0x3ccda9f9748,0x3cf49bb953b,0x3cfdbbf977b,0x3d2d1bfa239,0x3d6901f2610,0x3d6911f2630,0x3d6da1fa750,0x3d7dbbfa77b,0x3d7de1fa7d2,0x3dae1ffb83d,0x3dcfe1fbfc0,0x3ddfe1fbfc2,0x3dffeffbfdf] else [0x3dfffbfbffb,0x3dfffffbfff,0x3e4001b4400,0x3e4011b4420,0x3e4019b4428,0x3e4091b4520,0x3e4111b4620,0x3e4db1fc760,0x3e4fe1fcfc0,0x3e51f1b47e2,0x3e5df1fc7e2,0x3e6011b4430,0x3e6c1bfc439,0x3e7011b4432,0x3e701fb443f,0x3e7dbbfc77b])))) else (if q < 75 then (if q < 72 then (if q < 71 then [0x3e7dbffc77f,0x3e7dfbfc7fb,0x3e7dfffc7ff,0x3e7ffffcfff,0x3e8401bd000,0x3e8419bd028,0x3e8489bd108,0x3e8499bd128,0x3ea41fbd03d,0x3ea49fbd13d,0x3eae1ffd83d,0x3eb41fbd03f,0x3ec001b5400,0x3ec011b5420,0x3ec019b5428,0x3ec151b56a0] else [0x3ec419bd428,0x3ec481bd500,0x3ec489bd508,0x3ec491bd520,0x3ec499bd528,0x3ec49dbd52c,0x3ec4d9bd5a8,0x3ec599bd728,0x3ecfbffdf6d,0x3ecfe1fdfc0,0x3ed1f1b57e2,0x3ed481bd502,0x3ed489bd50a,0x3ed499bd52a,0x3ed5e1bd7c2,0x3ed5f9bd7ea]) else (if q < 73 then [0x3edfe1fdfc2,0x3ee015b5434,0x3ee41fbd43d,0x3ee481bd510,0x3ee499bd538,0x3ee49fbd53d,0x3ef015b5436,0x3ef01fb543f,0x3ef41fbd43f,0x3ef481bd512,0x3ef489bd51a,0x3ef499bd53a,0x3ef49bbd53b,0x3ef49fbd53f,0x3ef5ffbd7ff,0x3efffffdfff] else (if q < 74 then [0x3f2811f6030,0x3f281ff603d,0x3f2901f6210,0x3f2911f6230,0x3f291ff623d,0x3f2e1ffe83d,0x3f4011b6420,0x3f4901f6600,0x3f4fe1fefc0,0x3f5901f6602,0x3f59e1f67c2,0x3f5fe1fefc2,0x3f6811f6430,0x3f6901f6610,0x3f6911f6630,0x3f6915f6634] else [0x3f6919f6638,0x3f6951f66b0,0x3f6991f6730,0x3f701fb643f,0x3f7901f6612,0x3f7911f6632,0x3f7915f6636,0x3f7919f663a,0x3f791ff663f,0x3f79e1f67d2,0x3f79f1f67f2,0x3f79fff67ff,0x3f7ffffefff,0x3f8e01ff800,0x3f8e1fff82d,0x3f8e45ff884]))) else (if q < 78 then (if q < 76 then [0x3f8e89ff908,0x3f8fe1ffbc0,0x3fae0fff81d,0x3fae17ff835,0x3fae1bff839,0x3fae1fff83d,0x3fae5fff8bd,0x3fae9fff93d,0x3faedfff9bd,0x3faeffff9fd,0x3faf01ffa10,0x3faf1fffa3d,0x3faf5fffabd,0x3faf7fffafd,0x3faf9fffb3d,0x3fafbfffb7d] else (if q < 77 then [0x3fafffffbfd,0x3fbe1fff83f,0x3fbfefffbdf,0x3fbfffffbff,0x3fc011b7420,0x3fc255b7ca4,0x3fc499bf528,0x3fc6ddbfdac,0x3fcee1ffdc0,0x3fcf61ffec0,0x3fcfa1fff40,0x3fcfe1fffc0,0x3fcfe5fffc4,0x3fcfe9fffc8,0x3fcfedfffcc,0x3fcfeffffcd] else [0x3fcff1fffe0,0x3fcff5fffe4,0x3fcff9fffe8,0x3fcffffffed,0x3fd7fdbffee,0x3fde01ffc02,0x3fdfe1fffc2,0x3fdfe5fffc6,0x3fdfe9fffca,0x3fdfedfffce,0x3fdfeffffcf,0x3fdff1fffe2,0x3fdffffffef,0x3fe911f7630,0x3feb55f7eb4,0x3fed99ff738])) else (if q < 79 then [0x3fee1fffc3d,0x3fee5fffcbd,0x3fee9fffd3d,0x3feeffffdfd,0x3fef1fffe3d,0x3fef7fffefd,0x3fefbffff7d,0x3fefe1fffd0,0x3fefe5fffd4,0x3fefe9fffd8,0x3fefeffffdd,0x3feff7ffff5,0x3feffbffff9,0x3fefffffffd,0x3ff01fb743f,0x3ff25fb7cbf] else (if q < 80 then [0x3ff49fbf53f,0x3ff6dfbfdbf,0x3ffb5ff7ebf,0x3ffbf5f7ff6,0x3ffd9fff73f,0x3ffdf9ff7fa,0x3ffe1fffc3f,0x3ffeffffdff,0x3fff7fffeff,0x3fffbffff7f,0x3fffe1fffd2,0x3fffe5fffd6,0x3fffe7fffd7,0x3fffe9fffda,0x3fffebfffdb,0x3fffeffffdf] else [0x3ffff7ffff7,0x3ffffbffffb,0x3ffffffffff])))))))
def compactWire (i : Nat) := (compactWireGroup (i/16)).getD (i%16) 0
def widenGroup (q : Nat) : List Nat := (if q < 4 then (if q < 2 then (if q < 1 then [0,1023,0xffc00,0xfffff,0x3ff00000,0x3ff003ff,0x3ffffc00,0x3fffffff] else [0xffc0000000,0xffc00003ff,0xffc00ffc00,0xffc00fffff,0xfffff00000,0xfffff003ff,0xfffffffc00,0xffffffffff]) else (if q < 3 then [0x3ff0000000000,0x3ff00000003ff,0x3ff00000ffc00,0x3ff00000fffff,0x3ff003ff00000,0x3ff003ff003ff,0x3ff003ffffc00,0x3ff003fffffff] else [0x3ffffc0000000,0x3ffffc00003ff,0x3ffffc00ffc00,0x3ffffc00fffff,0x3fffffff00000,0x3fffffff003ff,0x3fffffffffc00,0x3ffffffffffff])) else (if q < 6 then (if q < 5 then [0xffc000000000000,0xffc0000000003ff,0xffc0000000ffc00,0xffc0000000fffff,0xffc00003ff00000,0xffc00003ff003ff,0xffc00003ffffc00,0xffc00003fffffff] else [0xffc00ffc0000000,0xffc00ffc00003ff,0xffc00ffc00ffc00,0xffc00ffc00fffff,0xffc00fffff00000,0xffc00fffff003ff,0xffc00fffffffc00,0xffc00ffffffffff]) else (if q < 7 then [0xfffff0000000000,0xfffff00000003ff,0xfffff00000ffc00,0xfffff00000fffff,0xfffff003ff00000,0xfffff003ff003ff,0xfffff003ffffc00,0xfffff003fffffff] else [0xfffffffc0000000,0xfffffffc00003ff,0xfffffffc00ffc00,0xfffffffc00fffff,0xffffffffff00000,0xffffffffff003ff,0xffffffffffffc00,0xfffffffffffffff])))
def widen (i : Nat) := (widenGroup (i/8)).getD (i%8) 0
def quickWord (i : Nat) :=
  let x := compactWire i
  let left := widen ((x >>> 21) % 64) ||| ((widen ((x >>> 27) % 32)) <<< 60)
  (x % (2^21)) ||| (left <<< 21) ||| (((x >>> 32) * ((2^110-1)/1023)) <<< 131)
def readNumTail : Nat → Nat → Nat → Nat → Nat × Nat
  | 0,_,p,n => (p,n)
  | d+1,word,p,n =>
    if word = 0 then (p,n) else readNumTail d (word/2048) (p*radix+quickWord ((word % 2048)-1)) (n+1)
def numRows : Nat → Nat → List Nat → List Nat
  | _,_,[] => []
  | prev,n,d::ds =>
    let pref := d%16
    let head := prev >>> (241*(n-pref))
    let p := readNumTail 10 (d/16) head pref
    p.1::numRows p.1 p.2 ds
def splitKey (pivot : Nat) (l r : Nat → Bool) (x : Nat) := if x < pivot then l x else r x
theorem splitKey_ok {k p l r} (hl : keyClosed k l) (hr : keyClosed k r) : keyClosed k (splitKey p l r) := by
  intro x h
  unfold splitKey at h
  split at h
  · exact hl _ h
  · exact hr _ h
theorem num_page_ok {k dest rows n} (hd : keyClosed k dest)
    (test : rows.all (fun x => checkParent k (acceptKey dest) (unpack 12 x [])) = true) :
    keyClosed (k+1) (keyMem 9 n rows) := by
  intro x h
  apply verify_edge (liftClosed hd)
  rw [← checkParent_eq]
  exact List.all_eq_true.mp test x (keyMem_sound h)
def book2 : Nat → Bool := fun _ => false
theorem validKey2 : keyClosed 2 book2 := by simp [keyClosed,book2]
def ns3_0 := numRows 1 0 [79830650976,79830552688,79827377920,79827279632,78283286720,38224481,38126193,37634721,18594,78282959280,37307041,78282959648,37307041]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn3_0 : keyClosed 3 (keyMem 9 13 ns3_0) := num_page_ok validKey2 (by decide +kernel)
def book3 := (keyMem 9 13 ns3_0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem validKey3 : keyClosed 3 book3 := kn3_0
def ns4_0 := numRows 1 0 [81962763344,40021169,76124293776,69413409936,0xf8d5c97f0,0xeb16599c0,78283286720,37634721,0x91d061460010,37634722,0x94d230838050,79894421265,78149593281,0x94d045088060,38781346,78283352257,78283057585,78283057953,0x94d1d4938070,38782946,77210134721,76606155185,76606155553,0x953238838090,80095813393,78283876545,0x91d039460160,37307042,0x91d0a9a50330,0x93f1c8838390,38750002,18931,38553426,18915,79423807249,38748402,18931,38551826,18915,76605237441,37339378,18259,37306642,18227,0x94b1cc838450,38979410,38979538,38979810,79826493201,38977810,38977938,38978210,77075097793,37405058,18659,37667218,37634722,76605237681,37339378,18259,37306642,18227,78283060161,37405346,18659,78283060273,37405346,18659,0x91d039460570,37307042,0x91d039460580,0x8e50a94605a0,0x91d061460650,37634722,0x91d0a99d07e0,0x7a2a30f89060,38976946,0xee9462111,30779826,78280206529,37633458,0x5187c4c99070,0xa6d061a41,0xf45461f01,38976946,0xf45439f11,32024770,32025010,32025378,32027810,38747410,18931,19027,38976946,38978210,38979810,0xee9462031,0xf454620c1,30779826,0xee97e28c1,37338386,18259,18611,37633458,18595,38224258,37634722,40618114,76402239921,76402240289,79829843377,38979538,38979810,82448664801,19827,41798290,0x756a31089100,0x774a30f89190,0x5367c4d21220,21373122,0xf45461f11,30779826,0xead4620c1,0x774a30f81270,30779826,0xead461fa1,77071788225,37633458]
def ns4_1 := numRows 1 0 [0x8e4eb14d9270,0x854ee9461f00,34356658,0x774a313a9f10,69758134465,16659,17011,34356658,16995,38224258,40616514,37634722,69691353521,69691353889,79826566577,38977938,38978210,82448663201,19827,41798290,0x830eb1462110,34356658,69689813425,0x9aefb54623e0,83180235761,0x91d0a9a5a8c0,78283291329,37634722,77075103153,37405058,18659,37667218,37634722,78283882881,40257762,19827,20531,83186106769,78283882929,78286570145,19651,19827,20531,40617938,38225906,40618210,20403,0x91d0455229b0,37405346,82447909137,82447090337,40257762,0x91d045592a40,37405346,0x91d04559ab20,37405346,82447909137,82447090337,40257762,0x95d23a152b90]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn4_0 : keyClosed 4 (keyMem 9 128 ns4_0) := num_page_ok validKey3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn4_1 : keyClosed 4 (keyMem 9 60 ns4_1) := num_page_ok validKey3 (by decide +kernel)
def book4 := (splitKey (ns4_1.headD 0) (keyMem 9 128 ns4_0) (keyMem 9 60 ns4_1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem validKey4 : keyClosed 4 book4 := (splitKey_ok kn4_0 kn4_1)
def ns5_0 := numRows 1 0 [0x93f0450881b0,78283057345,0x93f1d49381d0,76606154945,0x91d0a9460330,0x8ea41c4603f0,34119442,79398406865,79427178609,19043,79427179089,79406077137,79423905553,19043,79423906033,76605335745,79423912033,79427191057,79427191761,0x93f1d4838410,79423905553,76605335745,0x93f1d4838430,79423905553,76605335745,0x8dc290328450,18163,33887298,16563,32610226,15939,15955,30808418,40020162,40020978,40848482,40848498,40848514,78875756529,76579833969,34119442,76124293553,79868168913,34122162,74379463585,76123312241,39012178,19059,19075,79896940817,38782946,19043,79427178881,79427178977,79896941169,69413409713,79875839185,37398962,0xfc15c95a1,0xf8d5c9781,0xeb15c98a1,30813362,69412429585,39010578,19059,19075,79893667761,38781346,19043,79423905825,79423905921,79893668113,0xf8d4da3e1,30813282,77544859841,18531,37405170,37405218,18531,76605335985,18403,18659,37405090,18403,37405346,18659,76605336001,76605336017,76605336049,76605336065,76605336097,76605336353,18659,37405346,18659,76605338673,79423911937,79893674081,79896953105,39012322,79896953249,38782946,79427191665,79896953809,0x8dca30548650,69411935377,0xf8d4617f1,0xeb15f99c1,0x91d0a95c87e0,0x758ae4bf87f0,0x758ae4ad0a90,0x758ae4a48ba0,0x93f1d4838fc0,0x93f1d4929070,79896941169,0xf45461f11,38976946,0xeb14fa0f1,0xeb1502111,77073328321,82716903249,40258146,0x7b6a31089180,0x7b6a310411e0,0xf6d462111,0x758a7cf89250,0xeb14620f1,38779586]
def ns5_1 := numRows 1 0 [0x758a88f89270,0xf6d462021,0xf6d462081,0xf3d462111,32352690,32353058,0xf6dc028c1,76602026529,0x7b6ae51213a0,0x93f044f89e60,0x93f045079f10,79893668113,70362441921,82716901649,40258146,0x86ef6d462110,69891140097,0x9af23a1528c0,0x9991d608a9b0,0x91d0455caa40,37405346,18659,0x3d15187c4838010,38976947,77073328322,0x830f6d461f11,0x9af23a1528c1,0x49f8ea41c1c8050,79423905554,76605335746,0x93f1d48383f1,79423905554,0x94d1d4838451,39012323,79893667602,39010723,77209610434,76605335986,0x5187c4c79071,0xf55461f12,32155907,32156083,32158883,38780243,19044,39009715,0xf55461f32,0xeed462032,0xf554620c2,30812595,76603369666,18628,0x7aaa30f89091,0x776a30f89191,0x7aaa30f89221,30812595,0xeb14620c2,0x822f55461f11,17028,0x49f8228440b0060,78283057346,0x93f044f88391,76605335746,0x93f044f883f1,0x94d044f88451,38781347,76605630658,76605335986,0x91d045460571,0x7aaa30f89071,0xeed462112,30812595,0x758a31089111,0x822f55461f11,34422195,69892680114,69892680482,0x834eb1462111,34126771,69891140018,0x49f8ea49c0b0070,76606154946,0x93f1d4838391,76605335746,0x93f1d48383f1,0x94d1d4838451,38782947,77209315522,76605335986,0x8eb0a9460571,0x7aaa30f89071,76603369666,37698995,76603566514,76603566882,0x776a30f89271,30812595,0xeb1461fb2,77206005954,37403571,76602026418,0x49f8ea41c228090,79423905554,76605335746,0x5187c4c61071,0xf55461f12,15796,32352563,32352691,32352835,32353059,32355267,32355379,32355491,32355523,38780339,19092,0xf6d461f52,0xf6d462112,30812595,30812739,30815283,76603566274,18660,0x7b6a30f890b1,0x7b6a30f89271,30812595,30812739]
def ns5_2 := numRows 1 0 [0x3ac6867c4938090,0xeb1462112,0x822f6d461f11,17060,0x49e8e641c228160,38750035,79356731154,38748435,76605237442,37339379,18260,37306643,18228,0x756a31089061,0x51880cd21071,0xf25461f12,38747571,0xead462032,76402239682,0x5187c4d21191,0xead461f12,0x756a30f81271,76400699586,0x81cf6d461f11,0x81ceb1462111,0x91d0455228c1,37405347,82447909138,82447090338,40257763,0x48e822a91460240,37405347,0x3ba5187c48382a0,0x475822d28228330,0x7b6d28f89051,0x518820c61071,21373203,38217923,0xa30f899a2,0xf6da51ef2,0xee9461f12,32355491,32355523,32882099,0xf6da52082,0xf6da52112,0xf6dc334a2,37404083,18660,0x5187c4c611e1,0xf6da51f12,0x5187c4c61271,0xf6da51f12,0xeb1a52112,0x854a30f898c1,0x822f6da51f11,17060,17364,0x28c3e2690610390,0x756a30f89061,0x518690b11071,0x7c4d217d2,0xa30f89a42,10676,18932,21373123,37398723,0xead461f02,0xead439f12,30779587,15636,30779827,30782627,38746803,18932,38550211,18916,0xead4620c2,76467775682,18260,37305027,18228,82448467794,0x5187c4d21221,0xead461f12,0x822a30f89a41,0x81eead461f11,16660,34028227,16628,82448466194,0x8eb0455228c1,82447089938,0x29b3e26908383e0,0x28c20e2c4328450,79360004194,38750035,76055711858,37405827,38749987,38750003,38750019,38750035,0xa30f89512,0xa311f1852,0xafd1f1a42,79356731138,38748435,69344829202,34126147,38748387,38748403,38748419,38748435,0xf894623e2,30780403,76598978754,34125219,37306595,18228,18244,18260,18660,37306611,18228,18244,18260,37306627]
def ns5_3 := numRows 1 0 [0x473820a30328450,37306643,18228,37307043,76605238162,37339379,18260,37306643,18228,78283879330,79360016626,38750035,79360016658,0x8eb0459d07e1,0x536844d18c21,0xa6cf89a42,0x5367c4d18cf1,0x5367c4d18d01,0x774a30f89061,30779827,0x536690b11071,0xa6cd196f2,0xa6cd19702,0x844d19812,0xf89a43,0xa6d0898c2,11044,38218163,38218531,0xa6d089992,0xa30f899a2,0xa6d061a32,21864675,21864723,11044,38218163,38218531,0xa6cf89a42,11044,21864371,21864723,37398963,0xee9461f02,30779827,0xee9461f12,15636,30779827,15268,30780195,32355267,32158771,15796,38976179,38976195,38747043,19028,32816563,19028,0xead461fa2,0xee9461fb2,30779827,32355379,0xeb1a1a0c2,0xee9462112,30779827,30815171,15796,30815283,15284,15796,32815811,0xf6d9e21b2,77071788226,37338019,18260,18388,18660,37633459,40617699,76467775922,18260,37305027,18228,79427087250,38750003,18932,38553427,18916,80099095458,0xf6dc333c2,38222531,37404083,18660,0xeb1bdb432,32356451,38222531,37404083,18660,79897705154,39012579,79360015442,38750035,80166733618,19828,79897773906,39143907,19828,40520179,20404,0x756a30f89101,0x518844cc9111,0xa6d089a32,0xa6cf89a42,21372851,0xee9461f12,30779827,32355379,0xead461fb2,0xeb1a1a112,0x5367c4d19221,21373123,0xeb1a19f12,0x5367c4d19241,0x53668cb11271,0x7c4d19812,0xa6cf898c2,11044,0xa6cf89992]
def ns5_4 := numRows 1 0 [0x28c3f6664938450,0xa6cf89a32,11044,21864371,37398963,0xa6cf89a42,0xee9461f12,30779827,30815171,15796,30815283,15284,15796,32815811,0xeb1a19fb2,0xeb1a1a112,79896947122,0xeb1c33432,37403331,79896951490,39012323,79427487570,0x7b6cf0f89311,0x854a6cf898c1,34941731,0x854a6cf89a31,34941731,69882192146,0x822a6cf89a41,0x830eb1461f11,34061219,16660,16788,17060,34356659,40616099,69756889522,16660,34028227,16628,79423810450,38748403,18932,38551827,18916,80095818658,71568864194,34127283,17060,17364,71568864306,17188,34127283,17060,17364,79894428354,39010979,79356738642,38748435,80166732018,19828,79894495506,39143907,19828,40520179,20404,0x94d0454da111,69891142706,17364,79893674690,39010723,79424209170,0x9aef8d4623e1,83178695666,0x91d0454da8c1,37405347,78283057954,37405347,76605238162,37339379,18260,37306643,18228,78283879330,76605338802,78149597890,76471057490,18260,37339411,76605669602,40617811,83185221874,40617811,83185287426,78283358482,37405107,37734179,19828,40617779,40617795,37734227,19780,19828,20404,40618211,77212598946,19828,40618211,0x8eb0455229b1,78283061954,37405347,76606161170,38225747,19652,0x91d045d62b21,37405347,0x95d1d608ab91,0x96d23a1534a1,0x9af27e3ac111,0x3c95187c4838570,38747571,76402239682,0x81cf6d461f11,0x91d0455228c1,37405347,82447909138,82447090338,40257763]
def ns5_5 := numRows 1 0 [0x40e7b6a30f88580,0x99923a1528c1,0x4727b6a308385a0,0x99923a1528c1,0x49e7b67c4830650,76402239682,0x93cf6cf81071,0xf45461f12,32025491,38780227,38387123,18916,19028,19108,76603271362,36879795,18212,18372,18420,18500,40257667,76402240402,79360015794,38750035,84327844066,0x8e4f6d461271,0x81cf6d461f01,0x822f4d461f11,33602995,16612,16772,16820,16900,40256067,69691354002,79356738994,38748435,84327842466,0x81cf6d462111,0x998fb54623e1,82442038258,0x91d0a99fa8c1,76605242802,18660,37339379,18260,37306643,18228,37307043,78283882722,78286242466,39274723,19652,19828,20100,0x99923a152b91,0x3db6747c48386c0,0x3db6787c48386f0,0x2b94486308387e0,38218643,0xf559d1f12,15796,32355267,0xf6d9d2112,0xf6dc333a2,37404083,18660,0x7b6ce8f89271,0xeb19d2112,0x5727c4c613a1,0x854ae4f898c1,0x822f6d9d1f11,17060,17364,0x4d77b6a311f07f0,0x4d7758a311f0900,0x4d77b6a30f88ba0,0x4d77b6a30f88c10,0x4d77b6a30f88c20,0x4d7758a30f88cc0,0x4d77b6a30f89040,80428772242,0x4d77b6a30f89050,0x4d77b6a30f81060,0x7b6ee9461f11,32357459,40615347,20404,82442037682,82442038050,0x9aef6d462111,82440497586,0x9af1d5eda8c1,40618211,0x29b3e2690939070,0xee9461f12,30779827,0x9aef6d4615a1,0x9aef6d461611,0x9aef6d461621,0x9aeeb14616c1,0x9aef6cf897d1,0x7b6a30f899a1,0x536844f89a41,21374339,40511683,32352691,32353059,0x9aef6d461ee1,80428772242,0x9aef6d461ef1,0x7b6ee9461f01,32357459,40615347,20404,82442037682,82442038050,0x774a31089f11,30779827,0xee94624d2,0xead462582,85596153970,83180234914,0xf6da528b2,0xf455ca8c2,32355107,32355155,32355427]
def ns5_6 := numRows 1 0 [0x3db696a30f89070,32355891,32029363,19780,32029379,32357283,17060,18660,32357459,32128099,32357651,19652,19828,20100,20404,20532,40615251,20404,20484,40615299,19860,40615331,19844,32488883,16772,16820,16852,18372,18420,18452,18852,18868,18884,19028,19108,19812,19828,20404,38682323,19828,37797811,19828,36684243,40617459,0xf6da52932,0xf555229b2,32355315,32357043,40254803,40254899,19828,20100,20404,0xf6d9e2a42,32355379,41794995,83180235458,0xf6d9dab22,32355315,32357043,39271859,19236,19652,19828,20100,20404,0xf6d9e2b32,80428575634,38550963,18916,19172,19380,83180235762,83180236050,83180236834,85596156914,82440467506,82440959138,19828,41794995,85596157106,79824796354,79824796578,79355034706,19108,80166731186,19828,41798131,40258131,19828,20532,41798291,0x9aef6d461f21,0x9aef6d461f31,0x998f6d461fa1,19828,0x9aef6d461fb1,82442037682,0x9aef6d462031,0x9aef6d462081,0x95ceb15ca0b1,0x7aaa914620c1,40254803,0xeb15229b2,40254147,0x7b6d2d462111,32357283,19652,19828,40614835,40615347,20404,0xeb15229b2,15284,30815219,40254131,40254147,19684,19828,20100,20404,40254387,40254899,0xeb1592a42,30815283,41794243,0xeb159ab22,40254147]
def ns5_7 := numRows 1 0 [0x4cc7b6ac9089070,80428772242,0x9aef6d462141,0x998f6d4621a1,0x9aef6d4621b1,82442038050,0x95cf6d4621e1,0x95cf6d5ca1f1,0x95cf6d5ca241,0x9aef6d462251,0x9aef6d462311,0x9aef6d462321,0x8e4f6d5ca8c1,83180236690,83180236738,76603569330,18660,77073332930,76603571106,18388,18660,40257763,19828,76469353554,18260,76606586290,37734179,19828,40617779,40617795,37734227,19828,20404,38225859,19652,19828,20532,40617939,38225907,40618211,20404,83186107042,83186993378,0x91ceb15229b1,37404083,82447907522,82447089074,40257763,0x91ceb1592a41,37404083,0x91ceb159ab21,37404083,82447907522,82447089074,40257763,0x95d1d5edab91,39274723,82448795874,0x4d77b6a30f89080,0x4d77b6a30f89090,0x4cc7b6a30f89100,19828,0x998eb1462111,19828,0x4d77b6a30f89110,82442037682,0x998f6d461fb1,0x776a91462111,40614595,40254387,0xeb15229b2,40254147,0x4d77b6a30f89190,0x4d77b6a30f891e0,0x4ae758ae4f89210,0x3d5548a30f89220,40254803,0xeb15229b2,40254147,0x758a914620c1,40254147,0x4d77b6a30f81270,82440497586,0x7b6d2d461f11,32357283,19652,19828,40614835,40615347,20404,0xeb15229b2,15284,30815219,40254131,40254147,19668,19828,20100,20404,40254387,40254899,0xeb1592a42,30815283,41794243,0xeb159ab22,40254147,40254899,80428772242,0x998eb1461fa1,19828,0x776a91461fb1,40614595,40254387,0xeb15229b2,40254147,0x758d2d462111,40614579,40614595,20404,40615347,82440497586,80427232146,0x9af239d628c1,83185286578,40618211,0x8eaeb15229b1,82447088322,0x9531d55caa41]
def ns5_8 := numRows 1 0 [0x4d77b6a30f892a0,0x4cc7b6a30f89300,0x4d77b6a30f89310,82442038050,0x998f6d4621b1,0x4ae7b6a30f89340,0x4ae7b6ae4f89350,0x95cf6d4621f1,0x4ae7b6ae4f893a0,0x4d77b6a30f89a80,0x4d77b6a30f89d90,0x4d77b6a30f89da0,0x4d7822f6d461f00,40616611,0x4d77b6a31391f10,0x9aef6d462751,0x81cf6d5ca8c1,69892682930,17060,69892683778,70362446530,69892684706,16788,17060,40256163,19828,69758467154,16660,70565445042,19828,40616179,40616195,34455827,19828,20404,34947459,19652,19828,20532,40616339,34947507,40616611,20404,83186107042,40618643,0x854eb15229b1,34127283,82444630722,82443812274,40256163,0x854eb1592a41,34127283,0x854eb159ab21,34127283,82444630722,82443812274,40256163,0x95d045edab91,39273123,82448794274,0x4d7854eb1462110,83182009778,40616611,0x822eb15229b1,82443811522,0x9530455caa41,0x4cc91d0a95ca8c0,0x9af23a153ac1,0x9af1d608bdb1,40618211,83185287842,40618211,0x9af3324742a1,42061171]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_0 : keyClosed 5 (keyMem 9 128 ns5_0) := num_page_ok validKey4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_1 : keyClosed 5 (keyMem 9 128 ns5_1) := num_page_ok validKey4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_2 : keyClosed 5 (keyMem 9 128 ns5_2) := num_page_ok validKey4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_3 : keyClosed 5 (keyMem 9 128 ns5_3) := num_page_ok validKey4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_4 : keyClosed 5 (keyMem 9 128 ns5_4) := num_page_ok validKey4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_5 : keyClosed 5 (keyMem 9 128 ns5_5) := num_page_ok validKey4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_6 : keyClosed 5 (keyMem 9 128 ns5_6) := num_page_ok validKey4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_7 : keyClosed 5 (keyMem 9 128 ns5_7) := num_page_ok validKey4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn5_8 : keyClosed 5 (keyMem 9 74 ns5_8) := num_page_ok validKey4 (by decide +kernel)
def book5 := (splitKey (ns5_4.headD 0) (splitKey (ns5_2.headD 0) (splitKey (ns5_1.headD 0) (keyMem 9 128 ns5_0) (keyMem 9 128 ns5_1)) (splitKey (ns5_3.headD 0) (keyMem 9 128 ns5_2) (keyMem 9 128 ns5_3))) (splitKey (ns5_6.headD 0) (splitKey (ns5_5.headD 0) (keyMem 9 128 ns5_4) (keyMem 9 128 ns5_5)) (splitKey (ns5_7.headD 0) (keyMem 9 128 ns5_6) (splitKey (ns5_8.headD 0) (keyMem 9 128 ns5_7) (keyMem 9 74 ns5_8)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem validKey5 : keyClosed 5 book5 := (splitKey_ok (splitKey_ok (splitKey_ok kn5_0 kn5_1) (splitKey_ok kn5_2 kn5_3)) (splitKey_ok (splitKey_ok kn5_4 kn5_5) (splitKey_ok kn5_6 (splitKey_ok kn5_7 kn5_8))))
def ns6_0 := numRows 1 0 [0x93f1d48383f0,79423905553,0x94d1d4838450,79893667601,76605335985,0x49f8ea41c1f8010,79423905554,0x94d1d4838451,79893667602,76605335986,0x3d55187c4838050,0x3db5187c4838090,0x49f8ea41c170160,79423905554,0x8ea41c460451,34119443,79398406866,34121923,76122820722,39012179,38782947,19044,79427178770,79427179122,79406077138,37398723,69411938066,39010579,38781347,19044,79423905714,79423906066,0xf8d4623e2,30813171,77209315522,18660,37405091,18404,37405347,18660,76605335986,76605338786,79423912034,79427191058,79427191762,0x93f1d4939071,82448467794,0x7b6a31089271,0x93f045089f11,82448466194,0x9991d608a8c1,0x49f8ea41c228170,79423905554,76605335746,0x49f8ea41c228180,79423905554,76605335746,0x49f8ea41c2281a0,79423905554,76605335746,0x794a30f89071,38780339,0xeb1462032,0x758a30f89191,0x49f8227c42281b0,76605335746,0x758a31089071,0x822f6d461f11,0x822eb1462111,0x49f8ea41c2281d0,76605335746,0x8eaf6d461071,0x758a30f89271,76602026178,0x49f8ea41c228200,79427179122,79423905554,76605335746,37405347,0x93f1d4939071,0x7b6a31089271,0x49f8ea41c228210,79423905554,79423906066,76605335746,18660,0x7b6a31089271,0x93f045089f11,0x47520e230228230,34119443,79427178610,79423905554,0x49f8ea41c228240,79423905554,76605335746,0x49f20e2b4228260,34121923,79427178610,76605335746,0x49f3e2534228280,37398723,79423905554,76605335746,0x49f8ea41c228290,79423905554,76605335746,0x3bb5187c48382e0,38779827,0x49f8ea41c228330,79423905554,76605335746,0x7b6a30f89051,0x5187c4c61071,0xf6d461ef2,0xf6d451f12,31303875,15796,32355491,0xf6d462082,0xf6d462112,0xf6dc328c2,37404083,18660,0x7b6a30f891e1,0x7b6a30f89271,0xeb1462112,0x822f6d461f11,17060]
def ns6_1 := numRows 1 0 [0x43d7b6a30f88330,0x49f8ea41c228390,79423905554,76605335746,0x5187c4d21071,0xead461f12,0x49f8ea41c2283f0,79423905554,0x93f1d4838651,79423905554,0x7587c48388c1,0x5187c4d19071,18932,0xeb1461f12,15524,30812419,30812595,30812659,30815395,38779587,19044,38781203,38782803,0xeb14620f2,38779587,0xeb1c328c2,37403331,38782803,79420602466,79427189442,80233875282,20532,0x758a30f89251,38779587,0x822eb1461f11,17364,38781203,79423912642,38781907,80233873682,20532,0x3ac5187c4838410,38779587,0x822eb1461f11,0x49f8ea41c328420,79423905554,76605335746,79423912034,0x758a6cf89071,0xeb1461fb2,0xeb1c329b2,0x3ac5187c4838430,38779587,76602026178,0x49f8ea41c328440,79423905554,76605335746,79427191762,0x758a6cf89071,0x758a30f89111,0x87aeb14d9f11,0x49f8ea41c2b8450,79423905554,76605335746,18660,37405347,18660,0x93f044f88581,76605335746,37405347,18660,0x93f1d48385a1,76605335746,18660,38224547,0x93f1d48385d1,79423905554,76605335746,76605338786,0x93f1d48385f1,79423905554,0x93f1d4838621,79423905554,76605335746,79423912034,0x93f1d4838641,79423905554,76605335746,79427191762,0x7585ec3f8651,38512835,40126963,0xeb0bd8802,0xeb0bd8812,0x41c5688c2,37392499,37393011,37393235,0xf894d3,34119443,34119955,34120179,34125923,37404947,37405651,76122818994,69881694722,17060,0xeb0ad0a42,30807475,79398406866,38769267,38769491,21370067,34121923,17060,34122643,34124963,38781203,38781907,69881694962,0xa30838b02,0xeb0a20ba2,36317379,38782803,0xeb0a20bb2,79427177506,82180017858]
def ns6_2 := numRows 1 0 [0x49f8ea408328450,79427178578,79427178594,76122820722,18164,18180,18468,18564,37170067,36318195,18148,36352291,17860,37172387,38782003,37405843,38782691,19940,38782739,38750003,38782787,38717267,18916,18932,18948,18964,18980,19044,19940,38782819,18948,38782835,18980,38782947,19044,40094195,79427178626,79427178642,79427178658,79427178690,79427178722,79427178770,79427178898,79427178946,76122821234,18164,79427179170,79427179202,79427179218,76122821458,79427179426,69411935154,76592583682,18660,79406077138,38773011,38773235,37398723,18660,37399443,37401763,38778979,38782803,76592583922,0xa30f89502,0xfc14615a2,38781203,79423903266,0xf8d461782,76605331410,0xa311f1842,0xeb14618a2,30813171,0xafd1f1a32,0xf8d461a82,18148,30813171,38782803,0xeb1891a92,0xeb1891ad2,82180021378,79427181970,79423905474,79423905522,79423905538,69411938066,16564,16580,16868,16964,33893267,33041395,16548,33074707,16260,33895587,38779075,34126163,38781091,19940,38781139,38748403,38781187,38715667,18916,18932,18948,18964,18996,19044,19940,38781219,18964,38781235,18996,38781347,19044,40061427,79423905570,79423905586,79423905602,79423905634,79423905666,79423905714,79423905842,79423905890,69411938578,16564]
def ns6_3 := numRows 1 0 [0x49f822850328450,79423906146,79423906162,69411938802,79423906370,0xf8d462252,16548,30813171,38781203,0xeb170a262,0xeb170a2a2,79423906578,0xeb1462392,79427183522,79423906754,0xf8d4623e2,15940,15956,15972,15988,16084,16548,18148,32615315,30813171,15796,15924,30813187,30813203,30813219,30813235,30813363,30813651,30814435,30815091,32617635,40843971,38780467,19940,0xf8d462452,15940,15956,30813171,0xf8d462462,30813171,30813219,30813235,79427184418,76605335714,76599011522,34125235,32618147,30815923,33896547,40123955,37404835,19572,37404883,37404899,37339379,18260,37404931,37175571,18196,18212,18228,18244,18260,18276,18308,18404,18516,18660,19572,37404963,37404995,18308,37405091,18404,37405203,18516,37405347,18660,37176275,40060643,40060755,76605335762,76605335778,76605335810,76605335826,76605335842,76605335874,76605335906,76605335986,76605336258,76605336290,76605336306,78283058066,37405347,18660,0xeb1b52bf2,40123075,37404947,76605336850,79427186098,82172063186,37404947,79423909778,76605337634,79423910082,82172063970,37404947,76605338530,76599014562,34125235,38224147,37405347,18660,76605338818,79423911794,79423911858,79419553890,34126163,79423912050,79423912066,76605341362,79423913922,80232497426]
def ns6_4 := numRows 1 0 [0x4de8eb044328450,38782979,38783203,40094195,79427191234,79427191458,79427191522,79427191586,79425553362,37405843,79427191778,79427191794,79427192322,82045814610,0x93f1d4838661,79423905554,76605335746,0x93f1d4838671,79423905554,76605335746,0x93f1d4838691,79423905554,76605335746,0x93f044f886a1,76605335746,0x93f1d48386b1,76605335746,0x93f1d4838781,79423905554,76605335746,0x93f1d48387b1,79423905554,0x8eb0455c87e1,0x758ae4bc07f1,0xeb14da3e2,0x93f1d4838851,79423905554,0x7587c4838871,0x758a311f0891,0x8ea4d48388c1,31301395,15380,37396979,37399443,37403747,37766995,19124,19300,69876618066,69878128402,34122643,34126947,34488595,19124,19300,0x93f1d4838951,79423905554,0xf8d4623e2,30813075,30813171,76605335746,0x758ae4ad09b1,0x93f1d4838a61,76605335746,0x93e4d4838ad1,38773235,31303875,15412,30812595,38775699,38780003,38782979,39176691,19300,69881697106,69881700850,69883177154,34126947,34488595,18436,19300,0x93f1d4838b31,79423905554,76605335746,0x758a30838b51,15796,0x758ae49d8ba1,0xeb14d9f12,0x5367c4d18c21,0xeb14d9f12,0x758a30f88c51,0x78ca30f88c71,16660,0x758a30f88c91,0x758a30f88cd1,0x814a30f88d41,0x93f1d4838e71,79423905554,76605335746,0x93f1d4838f41,76605335746,0x93f1d4838ff1,79423905554,0x758ae4f79051,0xf3d461f12,30812595,0xeb1462022,0xeb1462082,80972072786,0x758a6cf89061,0x93f1d4889071,76122821458,79427179826,0xeb14d95a2,0xa6cd19622,30812595,0xeb1461652,0xf19461672,18260,0xeb1461692,0xeb14616d2,76122822466,0x7c4d19812,30809875,0xf18f89832,18932,0xa6cf898c2,11044]
def ns6_5 := numRows 1 0 [0x28c3e2650838450,79271860594,37267651,38782803,0xa6cf89992,18932,21372851,37398723,0xa6cf89a32,10692,10708,10740,11044,13364,19044,21864371,21372963,21373059,21864723,29370563,29567411,18260,0xa6cf89a42,79427181618,79427182226,0xf3d461ef2,30812595,0xeb14d9f02,0xf3d451f12,30943427,15268,15556,15588,15604,31303939,30812563,30779827,15044,15060,15076,15284,15524,15700,15796,15924,16132,17732,30812611,15300,15796,30812627,15316,15796,30812643,30812659,30812675,30812707,31435347,31468147,30812963,15284,15796,30812995,31107987,18804,30813283,30813523,30813587,15796,30814307,30814371,15796,30815171,15796,30815235,30815251,30815267,30815283,15284,15796,31962275,32815811,19044,19060,19076,38779827,38779843,38779859,38779891,38779907,38779923,32783459,18900,38780547,39010579,38781347,39012179,38782947,0xeb14d9f22,0xeed461f32,30812595,0xeb1461f52,0xeb1461fa2,0xeb9461fb2,15284,30812387,30812595,15284,15796,30815283,31306915,39008963,38779827,19044,38782803,0xef1461fc2,30812611,0xeb14f9fd2,0xefd461ff2,30812755,0xf09462002,0xeb1452022,30812355,15796,30815395,38779587,0xeb14da032,0xeb1462052]
def ns6_6 := numRows 1 0 [0x3ac51881c838450,0xeb1452082,30812355,15604,15796,30815395,38779587,0xf554620c2,30812595,0xf3d462112,30812595,15284,15796,30812611,30812659,31468147,30812963,15796,30815283,39008963,38779827,38779907,0xeb14da142,0xeed4621b2,30812963,15796,74379469298,37400707,36319523,0xeb14da252,0xeb14da312,79427183714,79427183970,0xeb1462702,0xeb1462712,79427184674,76124301506,37170803,30815587,30816227,30816259,15796,31307795,31963235,33274563,18068,18084,18484,18532,37403571,37403587,37403603,37403635,37403683,37403699,33340515,18148,18196,37403891,18532,37403987,37010867,18084,37404563,37405091,37603043,19300,39012179,0xeb17ca9b2,30816179,30816275,30816355,15284,15796,30816371,30816387,33438403,18260,18404,18660,37403571,18404,37404083,18660,37404947,38782803,19044,0xeb1c329c2,37403331,0xeb1c329d2,37403331,0xeb1c329f2,37403331,76602026530,0xeb1c32b22,15796,37403331,18660,37404083,18660,79414930322,36319523,39110483,38783203,19092,79427186290,79427187074,79427187618,0xeb1c33432,37403331,0xeb1c034a2,37403571,79427188594,79420602370,79890364514,38779827,79896951490,39012323,79427189682,19044,38782947,79428009058,79427191234,79427191522,79427192226,80972072722,79427487570,38782979]
def ns6_7 := numRows 1 0 [0x4b693b1d4838450,39012851,19124,19316,19332,19396,19796,19828,19988,20020,20052,20196,20292,20324,42060387,39176851,0x758a6cf89081,0xeb1461fb2,0x776a30f89091,30812595,0x758a30f890b1,0x758a30f89101,0x5187c4cc9111,0xa6cf89a32,21372851,0xeb5461f12,15284,30812371,30812595,15284,15796,30815283,31306915,39008963,38779827,19044,38781203,0xeb1461f22,0xeb1461fb2,15284,15796,30812595,30815395,38779587,0xeed462112,30812595,0xeb1c0a8c2,31307875,37698243,37403571,18404,37404947,0xeb1c329b2,37403331,0x77aa30f89121,30812627,0x758a7cf89131,0xeb1461fd2,0x780a30f89151,30812787,0xf01462112,30812787,0x784a30f89161,0xeb1462002,0x5187c4d19181,0xeb1461ef2,0xeb1451f12,30812355,15796,30815395,38779587,0xeb1462112,0xeb1c328c2,37403331,0x758a6cf89191,0x758a30f891b1,0x758a30f891d1,0x5187c4d191e1,0xeb1461ef2,0xeb1451f12,30812355,15604,15796,30815395,38779587,0xeb1462082,0xeb1462112,0xeb1c328c2,37403331,0x7aaa30f89221,30812595,0xeb14620c2,0x5367c4d19271,0xf3d461f12,30812595,15284,15796,30812627,30812659,31435347,30812963,15796,30815283,39008963,38779827,38779891,0xeed461fb2,30812595,0xefd461ff2,30812755,0xeb1462022,0xeb1462082,0xeb14da112,79427183090,0xeb1c028c2,37403571,37403635,0xeb1c329b2,37403331,79427185554,79427189858,79427553106,39176691,19300,0x758a6cf892a1,0x776a30f89311,30812963,15796]
def ns6_8 := numRows 1 0 [0x3ac51886c988450,15796,0x93e7c4a69351,37398723,0xae50f9a32,0xfc15c9f12,34123123,33041939,79423906066,0xf8d4621f2,32353171,30815139,39172803,0xeb15ca242,0xeb170a252,69881701218,0xf8d4623e2,30813171,78283057346,0xeb1bbab92,37763779,76605338786,79423912034,80232856258,79427189858,79427191058,79427191762,80972072786,0x758ae50f93a1,0xeb15ca242,0x93f044f89461,76605335746,0x93e87cf894d1,31303875,15428,30812595,38775699,38780003,38781379,39176691,19300,76592587250,76594063554,37403747,37405123,37766995,19300,0x93f044f89531,76605335746,0x758a30f89551,15796,0x81aa30f89971,38781203,76605335746,0x822a30f89991,0x86ea30f89a31,34122163,17364,0x758a6cf89a81,0xeb18921f2,0xeb1892b92,0x93f044f89c31,76605335746,0x93f044f89d01,76605335746,0x758a6cf89d91,0x8eaa310f9de1,0x93f044f89e91,0x96d27e089ef1,0x93f044fd9f11,69411938802,79423906914,79423907170,79423907378,0xeb14da722,79412635522,69413415106,30814067,30814083,33894787,30814835,33733315,16484,16884,16932,17236,17268,17844,34126771,17284,34126787,34126803,34126851,34126883,34126915,33897571,16596,17876,34127091,16932,17364,34127187,33734067,16484,17268,34324643,19300,36618515,18404,19044,69891140018,16804,17060,17188,17284,17364,17380,17396,17924,34126771,16804,17364,34127283,17060,17364,37404947,18932,19044]
def ns6_9 := numRows 1 0 [0x411758a70f88450,17364,69891140050,17364,69891140082,17364,69891140098,69891140386,17060,17364,34127283,17060,17364,0xfc170ab92,39108883,38781603,19092,79423909490,79423910274,79423910818,69891142706,17364,72441279650,34126771,79423911794,79893674690,39010723,38781811,39011283,79423912882,19044,38781347,38781907,79424732258,79423913826,80972071122,79424209170,38781379,38781667,38782979,39537107,39012851,19124,19316,19332,19396,19796,19828,19988,20004,20052,20196,20292,20324,42060387,39176851,0x834eb1461fb1,17284,34126771,16804,17364,37404947,69891140018,17364,0x822eb1462021,17364,0x822eb1462081,17364,0x86eeb1462111,34126771,34126851,69891140018,17364,79423908754,79423913058,79424274706,39176691,19300,0x7c6a311f21f1,30813171,76606154946,70629338002,17124,76605338786,79423912034,80229579458,79423913058,79427191058,39537139,79427191762,0x758b855ca251,0x7c6a312323e1,30813171,0xf8d5ca8c2,32619619,32849459,19300,0xeb15fab92,0xeb165abf2,31668931,19300,0x8eb045462461,0x8eb045462561,0x8eb045462631,0x8eb045462821,0x96d1d608a8a1,0x8eb0454da8c1,78283058066,37405347,18660,76605337202,76605337986,76605338530,76605339506,69891143682,17364,72441280610,34126771,77209615042,37405555,76605340594,18404,37405091,37405651,78283062370,37405347,76605341346,80970694866]
def ns6_10 := numRows 1 0 [0x475835045460450,37405123,18660,37405411,39536403,37701459,18436,19124,19316,19332,19396,19796,19828,19988,20004,20020,20196,20292,20324,39536867,77346816674,19300,39536867,0x822eb1c329b1,17364,76605340354,37405651,86138077458,0x8eb0455caa41,0x8eb045a52b91,79423912034,77343898306,76605340770,79427191058,19300,79427191762,0x8eb045e334a1,76605702418,37766995,19300,0x93f045e33861,79424274706,39176691,19300,0x9572020e3ac1,0x93f1d608bc61,19124,38782979,79427191234,79427191762,0x93f1d60e4111,79427553106,39176691,19300,0x93f2023ac3d1,39176691,19300,0x49f8ea41c328470,79423905554,76605335746,0x758a6cf89071,30812755,0x822f19461f11,0x49f8ea41c328490,79423905554,76605335746,0x758a6cf89071,30812787,76602878146,0x3ac5727c48384a0,0x49f8ea41c3284b0,79423905554,76605335746,0x93ef18f89071,0x3db518844938570,0x49f8ea41c378650,79423905554,76605335746,0x93f044f88701,76605335746,0x93f1d4838711,76605335746,0x93f1d4838731,79423905554,0x91d0a94607e1,0x758a30bf87f1,0x8ea49c8388c1,40257363,69877669650,40255763,0x93f1d4838901,79423905554,0xf6d4623e2,15924,30813171,0x93f1d4838a91,0xeb14615a2,0xf8d461f12,30813171,76605335746,0x93e49c838ad1,40258035,82443806914,0x7b6a30838af1,0x758a30a48ba1,0x7b6a30f88cc1,16548,30813171,0x5187c4c60d01,0xf6d461f12,16660,0x93f1d4838e11,0x93f1d4838f21,0x93f1d4838fb1,0x99927e3a9061,0x8dca30939071,18164,0xf8d461492,30813171,0xf6d4616c2,18148,30813171,0xa30c61702,32352451,18260,79355027218,0xf6d812112,18260]
def ns6_11 := numRows 1 0 [0x45c624844838650,76402239682,40257251,79427191586,82448434994,82448467778,82448435026,40290803,19684,0x518844c61271,0xf6d689f12,16660,33304083,0xf6d5ca112,30813171,32355491,0xf6d462242,0xeb170a2a2,69881701138,0xf8d4623e2,30813171,76125612226,32356275,79427185218,79427186194,79427191762,82448467794,0x99927e3a9351,0x7b6a310893a1,0xf6d462242,0x93f044f89491,76605335746,0x93e844f894d1,40258035,82447083714,0x7b6a30f894f1,0x758c49089ad1,0x93f044f89bd1,0x93f044f89ce1,0x8eaa31089d91,0x93f044f89e51,0x99927e089f01,0x814a31089f11,16564,69691353282,40255651,79423911858,82448433394,82448466178,82448433426,40290803,19684,0x7c6a311f2111,30813171,69416331458,35208627,79423908418,79423910178,79423912034,82448466194,0x99927e08a1f1,0x7c6a3122a3e1,30813171,82442299586,82440498162,0x758c4970a451,0x8eb045462511,0x8eb045462601,0x8eb0454627f1,0x91d0455228c1,37405347,18660,82447089890,82447024370,40257363,82447089922,82446991634,40257331,40257347,40290131,19684,40257763,82447090338,40257763,0x9991d608ab91,0x9991d608b4a1,0x99927e08b861,0x99927e3ac111,0x99927e3ac3d1,0x3ac5647c48386f0,15796,0x2b93e26308387e0,0xf6d591f12,32156563,32355235,0xeb14da112,32353171,0xeed4621f2,32353171,0xf6d5ca242,0xf6dc32b92,37404083,18660,0x758a6cf89271,32353171,0xeb15ca112,0x776a30f89351,32353171,0xf6d4621f2,0x7b6ae4f893a1,0x822f6d5c9f11,17060,17364,0x3ac5188f84a8900,0x758a6cf89071,0x758a310f9351,0x3ac518844938950,0x3ac5367c4838a90,0x758ae4f89351,0x758b855c9f11,0x3ac5487c4938aa0,0x3ac5487c4938b60,0x3ac5187c46a0cc0,0x3ac5367c4838e10,0x3db5187c4938e70,0x3c65187c49a8ea0,0x3ac5187c4838fc0,38779587]
def ns6_12 := numRows 1 0 [0x4d77b6a30f89060,82440497586,0x3ac5187c4929070,38779587,0x93f1d49a9271,0xa6cf89a32,0xeb14d9f12,15284,30812627,30812659,31435347,30812963,30815283,39008963,38779827,38779891,0xeed461fb2,30812595,0xefd461ff2,30812755,79427183090,76602517698,37403635,0xeb1c329b2,37403331,79427185554,79427189858,79427553106,39176691,19300,0x99927e3a9351,0x758a6cf89491,0xeb15ca1f2,0xeb1892b92,0x758a910894a1,0x758a91089561,0x758a30ba16c1,0x758ae4f897f1,0x9aea30f898c1,22850115,0x998a30f89941,0x536844f89a31,40249779,0xae5522112,0x758a6cf89bd1,0x7b6a31089c31,0x78ca310f9c61,0x758a30f89e61,38779587,0x9aef6d461f01,82440497586,0x758a31079f11,38779587,0xeb14da112,15284,30812611,30812659,31468147,30812963,30815283,39008963,38779827,38779907,0xeb14da452,0xeb14da512,0xf6d522582,0xf195ca592,18932,0xf6d5225a2,0xf6d4628b2,0xf6d49a8c2,31959619,32355507,40385219,32357283,19652,19828,40614835,32357459,40254707,40615347,20404,0xf6d5229b2,30816179,40254131,35207875,19652,19668,19684,40254387,40254899,82440497602,82440497618,82440497650,0xf6d592a42,32156563,32353907,32354691,32355235,0xf6d59ab22,40254147,40254899,0xf6d9fab92,39271859,82440500274,83180237986,82716900034,40258147,82448464818,0x998eb1461fa1,0x776a31089fb1,30812595,82574715074,40254387,82440497586,0x758a91462021,40254147,0x758a91462081,40254147,0x758ae55220c1,0x776a310fa111,30812595,38782803,83180234946,0xeb15229b2,30814499,30814547,30816355]
def ns6_13 := numRows 1 0 [0x4cc758a6d089070,0xeb153aa42,32353171,30813811,30815139,39172803,0xeb19fab92,0x99927e3aa1f1,0x758e015228c1,82440501218,82440501250,19684,83180238946,82447088562,83185286578,40618211,0x998eb1c329b1,82447088322,0x758ded5caa41,32356451,38222531,37404083,18660,0x99927e3aab91,0x99927e3abc61,0x99927e404751,82448861682,40258403,40619203,0x4cc758a30f89100,0x3bb5187c4939110,30812595,0xeb1461fb2,0x776a31089f11,30812595,82507606210,40254387,82440497586,0x758a31089fb1,82440497346,0x758a310fa111,0x3c0518844f89150,30812787,0x3ac548a30f89180,40254147,0x3ac548a30f891e0,40254147,0x3ac572a90f89220,0x3bb5187c49a9270,30812595,38781203,0xeb1461fb2,76605335746,0x572a90f89a31,0x9aef6d461f11,0xeb15229b2,30813715,30813763,35568323,19652,0xeb152aa42,32353171,30814595,30815139,39172803,0xeb19fab92,0x7b6ae5462111,40614595,39534003,0xeb15caa42,0x758e195caa41,37403331,0x49f822844f89350,82448466194,0x998eb15ca1f1,0x9991d608a8c1,0x49f82287d089f10,69891631298,34126851,69891140018,17364,79423908754,79423913058,79424274706,39176691,19300,0x99927e08a1f1,0x86eeb15228c1,82444991170,40256371,19668,82443811762,83182009778,40616611,40616915,0x999045d629b1,40256467,0x854eb15caa41,17188,34127283,17060,17364,0x99927e08ab91,0x99927e08bc61,0x99927e0e4111,82448861682,40258403,40619203,0x475822a310fa110,0x822eb15caa41,17364,0x4cc8eb0454621f0,0x4cc8eb0455ca8c0,0x9991d608bc61,0x9991d60e4111,82447451986,40258403,40619203,(490 * 2^60 + 0xa8c3e241c028010),0x3db5187c4838091,0x3db6947c4838331,0x28c3e2690838391,0xead461f13,0x49e8e641c328451,38750036,79356731155,38748436,76605237443]
def ns6_14 := numRows 1 0 [(569 * 2^60 + 0xc0f518194228010),18261,37306644,18229,0x536844d19072,0xa6cf89a43,0xee9461f13,30779828,32355268,32355380,0xeb1a1a113,0x5367c4d19272,0xeb1a19f13,0x9af1d608a8c2,0x49e7b67c4838651,76402239683,0x81cf6d461f12,0x99923a1528c2,0x3db6747c48387e1,0x4d77b6a30f89061,0x4d77b6a30f81071,0x7b6d2d461f12,32357284,32357460,40615348,20405,82442037683,82442038051,80428772243,0x9aef6d462112,0xeb15229b3,40254148,0x9af1d5eda8c2,40618212,0x4d77b6a30f89271,0xeb15229b3,40254148,0x9aeeb1462112,0x4d7822f6d461f11,40616612,(619 * 2^60 + 0xbdb5187c4838020),(619 * 2^60 + 0xbdb5187c4838030),(591 * 2^60 + 0xc7520e1140b0050),79423905555,76605335747,0x794a30f89072,38780340,0xeb1462033,0x758a30f89192,0x3bb5187c48382a1,0x28c3e268c838391,0xeb1461f13,15701,30812420,30812596,30815396,38779588,0xeb1461f33,0xeb14620c3,76602026179,0x758a30f89092,0x758a30f89222,0x822eb1461f12,0x3ac5187c48383f1,30812420,38779588,0x46e51841c328451,38782804,79427178643,69411938067,38781204,79423905587,0xf8d4623e3,30813172,76605335747,76605335811,76605336467,79427191059,0x93f1d4838692,79423905555,76605335747,0x5187c4cc9072,0xa6cf89a33,0xeed461f13,15701,31303940,30812596,15285,30812660,30812964,39008964,38779828,19045,0xeed461f33,30812596,0xeed461fb3,30812596,0xeed462113,30812596,76602517699,18405,76602026419,79427185555,79427189859,80233875283,0x776a30f89092,30812596,0x776a30f89112,30812596,0xeb1461fb3,0x776a30f89272,30812596,0x822eed461f12,16805,69891140019,79423908755,79423913059,80233873683,0x8eb0455ca8c2,76605340771,0x49f7b67c4838571,0x3d55187c4838651,32156564,38780340,19125,79422136115,79427190195,0x93ef6cf89092]
def ns6_15 := numRows 1 0 [(591 * 2^60 + 0xc117b67c4328050),0x8eb045eda8c2,0x49f7b67c4838691,0x3bb5187c4939071,30812596,0x776a31089f12,30812596,0xeb1462583,0xf555ca8c3,32160452,19781,32357300,32357476,42057044,39173556,19829,0xf6de32903,0xf6dd629b3,0xf6dd62b23,79422139283,79422143587,19125,80233872819,0x7b6f19461f32,0x8eaf6de328c2,0x3db78ca30f89091,0x4117b6f19461f11,(591 * 2^60 + 0xc113e21140b0060),76605335747,0x758a31089072,0x822f6d461f12,0x822eb1462112,0x3ac5187c4838391,0x822eb1461f12,0x49f8ea41c328451,79423905555,18949,79423905603,79423906067,76605335747,18277,18661,76605335827,76605336467,79427191059,0x93f044f886a2,76605335747,0x776a30f89072,30812596,0x758a30f89112,0x93f044f89352,76605335747,0x834eb1461f12,34126772,69891140019,79423908755,79423913059,79424274707,39176692,0x8eb0455ca8c2,76605340771,76605702419,0x4117b6a30f88571,0x49f7b67c4838651,0x822f6d461f12,16837,69892679955,69892680595,79423913395,0x822f6d461f42,0x822f6d462112,0x8eb045eda8c2,18661,0x4117b6a30f886a1,0x3db78ca30f89071,34487732,0x4117b6a30f89351,0x4117b6ae5461f11,69892684899,70632652211,(591 * 2^60 + 0xc7520e1140b0070),76605335747,0x8eaf6d461072,0x758a30f89272,76602026179,0x3ac5187c4838391,76602026179,0x49f8ea41c328451,18965,79427178659,79427179123,79423905555,76605335747,37404964,37405348,76605335843,76605336467,79427191059,0x93f1d48386b2,76605335747,0x776a30f89072,30812596,0xeb1461fb3,79427183091,77206005955,37403572,76602026419,79427185555,79427189859,79427553107,39176692,0x8eb0454621f2,0x8eb0455ca8c2,76605340771,77346816275,0x4757b6a30838571,0x49f7b67c4838651,76603566275,18437,76603566371,76603566995,79427190195,0x8eaf6d4610a2,0x8eaf6d461272,0x8eb045eda8c2,37405348,0x4757b6a308386b1,0x3db78ca30f89071]
def ns6_16 := numRows 1 0 [(576 * 2^60 + 0x3db5187c4838070),0x8eaf6d4621f2,0x8eaf6d5ca8c2,76603571299,77346815411,(591 * 2^60 + 0xc7520e194228080),79423905555,76605335747,0x4757b6a30838651,0x822f6d461f12,(470 * 2^60 + 0x28c3e241c1c8090),0x28c3e268c838451,0xeb1461f13,15109,15797,30812468,30812596,30812740,30815284,30815396,30815428,38779588,0xeb1461f53,0xeb1462113,76602026179,0x758a30f890b2,0x758a30f89272,0x822eb1461f12,0x3db5187c4838651,32353172,32355236,0x3db572a30f89071,32355236,32357060,19653,19781,42057140,(619 * 2^60 + 0xbdb5187c48380a0),(619 * 2^60 + 0xbdb5187c48380d0),(619 * 2^60 + 0xbdb5187c4838110),(326 * 2^60 + 0x1f134841c150160),0xead461f13,0x28c3e26908383e1,0x28c42268c610451,0xa30f89a43,0x5187c4d18cf2,0x5187c4d18d02,0x756a30f89062,0x518690b11072,0xa30d196f3,0xa30d19703,0x844d197d3,0xf89a44,0xa310898c3,38217924,0xa31089993,0xa31019a33,21373156,21373204,10677,38217924,0xa30f89a43,10677,21372852,21373204,37398724,0xead461f03,0xead461f13,15269,30779828,32355380,38746804,38746820,0xead461fb3,0xead462113,30815284,76467775683,18261,37305028,18229,79428008643,79428011859,0x518844d19112,0xa30f89a43,0xead461f13,0x5187c4d19192,0x5187c4d19242,0x51868cb11272,0x7c4d197d3,0xa30f898c3,0xa30f89993,0xa30f89a33,10677,21372852,37398724,0xa30f89a43,0xead461f13,30815284,79427184835,79427189443,0x854a30f898c2,0x854a30f89a32,69881700627,0x822a30f89a42,0x81eead461f12,16661,34028228,16629,79424731843,79424733459,0x93f045462112,79423912643,0x8eb0455228c2,78283061955,37405348,76606161171,38225748,19653,0x4cc7b6a30f89061,0x998eb1462112,0x28c3e2690939071,0xead461f13,0x518844f89a42,32352452,0x998f6d461f02,0x756a31089f12,0xf295228c3,32355316]
def ns6_17 := numRows 1 0 [(493 * 2^60 + 0xbab5187c4838160),40254628,40254900,19829,20101,82442037683,82440467619,0x998f6d461fb2,0x758a91462032,40254148,0x758a91462112,15285,30815220,40254132,40254148,19685,19829,20101,40254388,40254900,0xeb15229b3,40254148,0x91ceb15228c2,37404084,82447907523,82447089075,40257764,0x4cc7b6a30f89111,0x758a91462112,40254148,0x3ac548a30f89191,40254148,0x4cc758a30f81271,0x758a91461f12,15285,30815220,40254132,40254148,19669,19829,20101,40254388,40254900,0xeb15229b3,40254148,0x758a91461fb2,40254148,0x998eb1462112,0x8eaeb15228c2,82447088323,0x42a758a91461f11,34127284,82444630723,82443812275,40256164,0x411758a91462111,82443811523,(603 * 2^60 + 0x3db5187c48381f0),80965645475,(326 * 2^60 + 0x21134641c228200),0xa30f89a43,0xead461f13,0x4cc7b6a30f89071,0x758a91462112,40254148,0x4cc7b6a30f89271,0x998eb1462112,(326 * 2^60 + 0x1f134841c228210),0xead461f13,0x5187c4d19272,0x4cc7b6a30f89071,0x998f6d462112,0x3ac548a30f89271,40254148,0x998eb1462112,(326 * 2^60 + 0x21134641c228240),0xa30f89a43,0xead461f13,0x5187c4d19272,0x8eb0455228c2,0x3db67ea30f89071,40254900,0x758a91462112,30815220,40254148,0xeb15229b3,0x91ceb15228c2,37404084,0x3ac548a30f89271,30815220,40254148,0xeb15229b3,0x8eaeb15228c2,0x42a758a91461f11,34127284,0x411758a91462111,(470 * 2^60 + 0x2a4518844838250),(470 * 2^60 + 0x2a45187c4938270),(326 * 2^60 + 0x1f134841c1f0290),0x28c3e2690610451,0x518690b11072,0x7c4d217d3,0xa30f89a43,37398724,0xead461f13,0x822a30f89a42,0x3db5187c4d21071,0x998f6d461f12,(619 * 2^60 + 0xbdb5187c48382a0),(470 * 2^60 + 0x34a3e2414228330),0x5187c4c61072,0xeb1a51ef3,0xeb1a51f13,15605,15797,30815428,32881348,0xeb1a52083,0xeb1a52113,0xeb1c334a3,37403332,0x758d28f891e2,0x758d28f89272,0x822eb1a51f12,17365,0x3db6947c4838651,0x3db5187c4c61071,0x7b6d29461f12]
def ns6_18 := numRows 1 0 [(493 * 2^60 + 0xbc65187c4838330),40254900,19829,0xf6dd634a3,19653,39534004,20533,(326 * 2^60 + 0x1f1346308228390),0x51868cb11072,0x7c4d197d3,0xa30f898c3,0xa30f898f3,0xa30f89a33,10677,18933,21373124,21373204,37398724,0xa30f89a43,0xead461f13,30815284,79427184835,79427185555,79427189443,0x5187c4d19222,0x5187c4d19272,0x822a30f89a32,0x93f045461f12,79423908755,79423912643,0x8eb0455ca8c2,76605340355,0x28c3e2690838651,0xead461f13,30780308,0x3ac6747c48387e1,0x4cc758a30f89061,0x28c3e268c939071,0x5187c4d21a32,0xa31089f13,0x572a30f89a42,15045,20533,0x998eb1461f02,0x998eb1439f12,0xeb14828c3,30812740,15701,30780308,30813780,30814564,30815220,30816180,30816948,19653,20533,35207876,19653,19669,19685,19829,20101,20405,20485,40254804,40254900,0xeb15229b3,40254148,82440497731,80427232147,82440500387,82448464579,0x758a914620c2,40254148,0x758a91462112,40254148,0x8eaeb15228c2,82447088323,0x3ac548a30f89221,40254148,0x3ac548a30f89271,40254148,0x411758a91461f11,82443811523,(333 * 2^60 + 0x9f134641c2283e0),0x28c3e2690610651,0x518690b11072,0x7c4d217d3,0xa30f89a43,18933,37398724,0xead461f13,0x822a30f89a42,0x2b95187c4d21071,15461,0x9aeeb1461f12,(591 * 2^60 + 0xc7575841c2283f0),0x93f045d61f12,0x3d5758a30f89071,0xeb15ca9f3,79421946563,(326 * 2^60 + 0x1f134841c328420),0xead461f13,0x4d7758a30f89071,19861,(326 * 2^60 + 0x1f134841c328440),0xead461f13,0x4d7758a30f89071,19845,(469 * 2^60 + 0xab93e241c2b0450),0x28c422630838571,38217924,0xa31089a33,38217924,0xa30f89a43,0xead461f13,32355268,79428008643,0x5187c4c61272,0xa30f89a33,0x854a30f898c2,0x854a30f89a32,0x93f0a9d61f12,0x91d045d628c2,37405348,0x28c3e26908385d1,0xead461f13,0x28c42268c838621]
def ns6_19 := numRows 1 0 [(326 * 2^60 + 0x1f134841c310450),0xead461f13,0x28c3e2690838641,0xead461f13,0x5187c4d19272,0x28c47c6903f8651,0xead4623e3,0x5188f8d18902,0x91d045460ad2,0x822a30f88af2,76605335747,0x5187c4d20ba2,0xead461f13,0x5187c4d20c12,0x518690b10c22,0x7c4d217d3,0xa30f89a43,37398724,0xead461f13,0x5187c4d20c32,0x5187c4d18cc2,0x5187c4c60d02,0x5187c4838d22,0x5187c4d21052,0xead461f13,0x5187c4d21062,0xead461f03,0xead461f13,30780308,38746804,38746820,0xead462113,76467775683,18261,37305028,18229,0x8eaa30a79072,0xa30d215a3,30779588,0xa30d21613,0x690be9623,21371460,30779588,0xa30d21633,0xa30d196c3,0xa30c61703,0xa30f89723,0x7c4d217d3,18261,30777108,0xa30f89853,0xae50898c3,38218644,0xa31089993,0xa31059a33,21864724,37300420,18229,0xa30f79a43,21372676,21307156,10437,10677,10949,11253,11541,12325,18917,21372724,21372852,21372980,21373252,21373524,21373716,24946884,18229,18261,76592585507,0xead461ef3,0xead461f03,30780308,38746804,38746820,0xead451f13,30779588,15269,15509,15909,16117,17717,30779828,30780100,30780308,30780404,30780692,30781476,32158628,15797,32355268,32355380,30816548,30816580,38746804,19109,35928772,18741,18917,19109,32783796,18917,38748404,38748436,38750004,38750036,0xead461f33,0xead461fb3,0xead462033,0xf6d9d2113,30815284,0xead462143,0xead4621e3,0xead5ca1f3,0xead462253,0xead462313,76123613379,18165,37399700,37170772]
def ns6_20 := numRows 1 0 [(567 * 2^60 + 0xae551841c328450),30781332,37401348,30815604,30815652,37403124,37305012,18229,18245,18261,35732164,18005,18037,18213,18229,18421,18565,37305780,37404900,37339380,18261,37306644,18229,38029028,19653,38782756,38750004,18933,38553428,18917,76467776403,18261,37305028,18229,0xf6dc333a3,37404084,18661,79360015027,38750036,79427091139,38750004,18933,38750036,79427192611,82448434995,20533,82448435027,20533,41175540,20437,20485,0x5187c4d21092,0xead461f13,0x518844d19112,0xa30f89a43,0xead461f13,0x5187c4d21192,0xead461f13,0x5187c4d19212,0x5727c4c61272,0xa30f89993,0xa6cf89a33,21372852,0xead461f03,0xf6d9d1f13,30815284,0xeb19d2113,76125612227,37305028,79427186195,0x5187c4d212a2,0xead461f13,0x756a30f89342,0x756ae4f89352,0xead4621f3,0x8eb0a94614d2,0x8eb0454614f2,0x822a30d21622,0x8227c4d217d2,0x854ae4f898c2,78283876547,0x81ca30f89a32,16629,0x5187c4d41a42,0xa30f89d93,0xa31391f13,34056388,16661,0x756a30f89a82,0x756a30f89d92,0x81eead461f02,16661,34028228,16629,0x822a31179f12,0xead462723,69412726979,16565,34122900,33894756,16565,30814852,34124548,30815476,34125540,30816436,34028212,16629,16645,16661,33602244,16437,16613,16629,16821,16965,34028980,34750628,19653,37404900,18933,37339380,18261,18917,18933,37306644,18229,18821]
def ns6_21 := numRows 1 0 [(591 * 2^60 + 0x4115187c4328450),69756890003,16661,34028228,16629,69892682659,17061,17365,79356738227,38748436,79423814339,38748404,18933,38748436,79423914211,82448433395,20533,82448433427,20533,41175540,20469,20485,0x814c49462112,34028228,79423910179,0x7c6a914623e2,32946884,32947764,19653,0xeb15faa43,0xeb163abf3,32357060,19653,0x8eb0454828c2,76605335827,76605335843,78283057731,37405348,76605336531,76605338611,76471057075,18261,37339412,76605242051,37339380,18261,37306644,18229,76605341923,40257364,20533,82447024371,20533,40257364,20533,82447089923,78283882771,37406500,19653,20533,40257332,20533,40257348,39274324,19653,19669,19685,19829,20101,20437,20469,20485,40257764,78286340771,19653,40257764,0x8eb0455caa42,0x8eb0455eab92,82447089939,0x9991d608b4a2,0x99927e3ac112,0x3ac6747c48386c1,0x28c3e2690838781,0xead461f13,0x2b93e26308387e1,0xead5c9f13,30815140,15797,0xeb19d2113,0xeb1c333a3,37403332,0x758ce8f89272,0x822eb19d1f12,17365,0x8eb0455ca8c2,0x4d7758a311f07f1,0x28c3e2690838951,0xead461f13,0x28c3e2690838b31,0xead461f13,0x4d7758a30f88ba1,0x2b95187c4d20c21,0x9aeeb1461f12,0x3bb5187c4938da1,30812596,0x28c3e2690838e71,0xead461f13,0x4d7758a30f89041,80427232147,0x4d7758a30f89051,80965645475,0x3ab5187c49a1061,0x9aeeb1461f02,0x756ae5461f12,31636148,19829,31636164,19829,20405,40615348,82440497587,0x9aeeb1462112,0x9af1d5d628c2,0x28c42268c889071,0x5367c4d19272,0xeb1a19f13,0x756a30f89342,0x5187c4d21532]
def ns6_22 := numRows 1 0 [(469 * 2^60 + 0xa8c3e254c838450),0x9aeeb14615a2,0x572a30d21622,83178694851,0x3e2690c497d2,0xae4f89a43,83178692371,0x5187c4d21832,0x5187c4d21892,0x518960f898c2,27076804,19829,32352692,22850116,32353060,80954663187,80971507907,0x758a30f898f2,0x758a31089992,0x5367c4d21a32,0xa6d089f13,21374340,31631556,19781,32352692,19653,32353060,0xa6d462113,20197,30812596,20533,22850116,83185281219,76594063939,0x5187c4d29a42,0xa30f89c33,0xa312b1f13,21866692,10901,11157,15445,19829,20197,30812596,20533,22850116,38775700,19301,76594063555,0x776a31089b62,30812596,0x756a30f89c32,0x9aeeb1461ee2,80427232147,0x9aeeb1461ef2,80965645475,0x756a310f1f02,0xead5ca8c3,31636148,19829,31636164,19829,20405,40615348,82440497587,0x758d0d089f12,0xead4621e3,0xead462563,0xead5ca873,40516292,20405,83178694819,0xeb1a528b3,0xead4da8c3,15701,30780084,30780308,30814772,30814932,32355060,30815060,32158628,15797,32355268,32355380,30815332,30815412,15797,32355556,32355732,32355828,30815748,15797,30815796,30815892,30816020,30816228,30816260,15797,30816644,30816692,30816804,31275700,15445,19109,19829,20197,20405,31275716,15445,15701,16821,16853,17237,17269,17605,17653,18421,18453,18869,18885,19109,19781,19829,20405,40614612,40614628,32357284]
def ns6_23 := numRows 1 0 [(614 * 2^60 + 0x3ba5187c4838450),19829,20533,40614836,20485,32357460,40615076,40615156,34127188,18261,19781,32783796,17269,19189,19781,19829,20405,40615476,40615684,40617284,0xeb14da903,0xeb1a52933,0xeb14fa9b3,30812740,15285,32156564,30813780,30814564,30815220,32355380,30816180,30816948,19653,20533,32160452,15797,17189,19653,19669,19685,19781,19829,20101,20405,20485,40254388,34127284,18261,19653,0xeb15ca9f3,0xeb1592a43,30780308,32355236,30815284,32160452,19781,20405,83178695363,0xeb159ab23,32355268,32357060,19653,34127284,18261,19653,0xeada52b93,31636148,15461,18917,18933,19301,38550212,18917,19173,19253,19381,39271860,83178695667,83178695955,83178696739,0xf6da533a3,32355524,32357476,32554420,18933,19093,19301,19397,0xf6dd633c3,42057140,85594616819,0xf6dd63433,19653,42057140,0xf6dd4b4a3,32160452,19781,20405,39566772,19333,19397,19477,19989,20197,85594617011,80965645507,79354313395,19109,39143908,19829,79354313411,19109,38780244,19045,39009716,39143908,19829,40520180,20405,80966172083,0x9aeeb1461f22,0x9aeeb1461f32,0x998eb1461fa2,19829,0x776a91461fb2,40614596,40254388,0xeb15229b3]
def ns6_24 := numRows 1 0 [(493 * 2^60 + 0xbac5367ec838450),19653,0x776eb1462032,19829,0x9aeeb1462082,0x758a6d4620c2,32156564,32160452,19781,0xeb15ca9b3,0x758a6d462112,15285,30812964,32355236,30815284,30815412,30816228,40614580,31308484,15701,19781,19829,20405,34126772,18261,40615348,0xeb15229b3,30813076,30813716,30813764,30814500,30814548,30814564,30815284,30816180,31308484,15797,16661,18261,19045,19653,0xeb19d2a43,0xf6dd62b23,80427232147,86131487795,84722201763,39534004,79421094595,19045,0x9aeeb1462142,0x7b6eb15921b2,0x95ceb14621e2,0x95ceb15ca1f2,0x95ceb15ca242,0x9aeeb1462252,0x9aeeb1462312,0x91ceb14da8c2,37404084,78279748387,37404084,76467776403,18261,37305028,18229,37403988,83178696595,76603569059,18661,76602029235,76468632243,18261,40617780,40617812,78280243907,37338196,18261,37403988,18629,37405556,37734180,19829,40617780,40617796,37734228,19781,19829,20405,40618212,78286338995,77212597683,19829,40618212,83185287443,83186665299,0x8eaeb15229b2,76603570883,18661,38225748,19653,0x93f1d55caa42,19093,0x8eaf6dd62b22,18661,0x93f1d55eab92,80433822403,39110884,82448467795,0x96cf6dc334a2,80970694067,39536868,0x9af27e3abac2,0x4d7758a30f89081,0x4d7758a30f89091,0x4cc758a30f89101,19829,0x3bb548a30f89111,40614596,40254388,0xeb15229b3,32357060,19653,0x758a91461fb2,32357060,19653,0x758a6d462112,31308484,16661,0x3bb758a30f89191]
def ns6_25 := numRows 1 0 [(619 * 2^60 + 0xbac5187c48c8450),0x4d7758a30f891e1,0x3ac536a30f89221,32156564,32160452,19781,0xeb15ca9b3,0x758ae54620c2,0x4b65187c4c61271,0x758a30f89992,0x5187ecf89a32,21866692,20197,30812596,20533,22850116,0x9aeeb1461f02,0x758a6d461f12,15285,30812964,32355236,30815284,30815412,40614580,31308484,15701,17237,19781,19829,20405,34126772,18261,40615348,0xeb15229b3,30813076,30813716,30813764,30813780,30814500,30814548,30815284,31308484,15797,16661,17189,18261,19045,19653,0xeb19d2a43,0xf6dd62b23,80427232147,86131487795,84722201763,39534004,79421094595,19045,0x758a6d461fb2,31308484,18261,0x758ce9462112,40614596,80964105379,0x8eaeb14da8c2,76602522307,18405,37701460,19829,0x4d7758a30f892a1,0x3db758ac8f89311,0x7b6eb14621b2,0x4ae758a30f89341,0x4ae758ae4f89351,0x95ceb14621f2,0x4ae758ae4f893a1,0x4b6854a30f898c1,0x4d7822a30f89a31,69883177539,0x411572a30f89a41,0x4d7758a30f89a81,0x4d7758a30f89d91,0x4d7822eb1461f01,0x4d7758a31391f11,0x854eb14da8c2,34127284,71568861987,34127284,69756890003,16661,34028228,16629,34127188,69892682659,17061,69891142835,69891143683,69757745843,16661,40616180,40616212,71569357507,34061396,16661,34127188,17029,34455780,19829,40616180,40616196,34455828,19781,19829,20405,40616612,71572175795,70498434483,19829,40616612,83185287443,40618484,0x822eb15229b2,69892684483,17061,34947348,19653,0x93f0455caa42,19093,0x822f6dd62b22,17061]
def ns6_26 := numRows 1 0 [(591 * 2^60 + 0xc1157aae4f88450),80430545603,39109284,82448466195,0x96d045edb4a2,39535268,39535572,0x9af27e08bac2,0x411758a6d462111,69891635907,16805,34423060,19829,0x475822ae55228c1,0x8eb0455eab92,82447089939,0x9af1d608bac2,0x9992da3ac112,40619204,42061172,(619 * 2^60 + 0xbdb5187c48384f0),(619 * 2^60 + 0xbdb5187c4838560),82442038163,(614 * 2^60 + 0x3db5187c4830570),0x3db5187c4d21071,0x998f6d461f02,0x7b6cfd461f12,32357044,39271860,19237,19653,19829,20101,82442038051,0x758a91462112,40254148,40254900,0x998f6d4621b2,0x91ceb15228c2,37404084,82447907523,82447089075,40257764,0x3ac548a30f89271,40254148,40254900,0x4cc7b6a30f89311,0x42a758a91461f11,34127284,82444630723,82443812275,40256164,(614 * 2^60 + 0x3db5187c4838580),0x4cc854f6d461f11,(614 * 2^60 + 0x3db5187c48385a0),0x999239eda8c2,(614 * 2^60 + 0x3db5187c48385d0),(614 * 2^60 + 0x3db5187c48385f0),0x758a91462112,0x3ac548a30f89271,(614 * 2^60 + 0x3db5187c4838620),0x758a91462112,40254148,(614 * 2^60 + 0x3db5187c4838640),0x3ac548a30f89271,40254148,(326 * 2^60 + 0x1f134841c378650),0xa30f89a73,0xe9d461f13,15029,0x28c4226308387e1,21373508,38217924,0xf6d9d1f13,0x5187c4c61272,0x5187c4c613a2,0x854a30f898c2,0x4cc7b6a311f07f1,0x28c3e2690838901,0xead461f13,0x758a914623e2,40254148,0x28c3e2690838a91,0xead461f13,0x3db5187c4838af1,76603566275,0x4cc7b6a30f88ba1,0x3db5187c4d20c11,0x998f6d461f12,0x3db5187c4d20c21,0x998f6d461f12,0x3ac548a30f88cc1,40254148,0x28c3e2690838e11,0xead461f13,0x4ae7b6a30f89041,0x4cc7b6a30f89051,0x4cc7b6a30f81061,0x7b6ead461f12,40254900,19829,20101,82442038163,0x998f6d462112,0x9991d5eda8c2,40257764,0x28c3e2690a49071,0xead461f13,0x7b6a30f894f2,0x998f6d4615a2,0x7b6a30d21612,82442037443,0x7b6a30d21622,82442037443,0x758a914616c2,40254148,0x7b67c4d217d2,82442034963,0x5187c4de9a42,0xa31289f13,32352452,76603566275,0x7b6a30f89a72,0x756a30f89bd2,0x95cf6d461ee2,0x998f6d461ef2,0x7b6ead461f02,40254900]
def ns6_27 := numRows 1 0 [(619 * 2^60 + 0xbdb5187c0838650),20101,82442038163,0x592a31289f12,13061,15029,84321085555,82442037411,0xf555228c3,32156628,32353428,32355076,32355220,32355316,32355508,32355876,32356980,32357044,32127684,32357268,32357284,32357460,32357524,40254804,40254852,19685,40254884,19669,34028980,16741,18213,18341,18821,18837,18917,19173,19237,19381,19605,19621,19637,19653,19829,20101,20405,38584020,19653,37568436,19653,36684132,40257012,82442037683,0xf555caa43,32355236,41172404,82442037955,82442038051,0xf555eab93,32355220,32355316,32357044,40254804,39271860,19653,19829,20101,20405,0xf6d9d2bd3,82442038259,82442038547,82442039331,82440467363,84321088499,84321088675,79355034291,79355034307,82448432563,20533,41175540,20485,41175700,0x998f6d461f22,0x998f6d461f32,0x998f6d461fb2,0x998f6d462032,0x758a914620b2,39271108,19653,0x776a91462112,32355316,40254388,39271860,19653,19829,20101,0xeb15229b3,40254148,84319545923,82442038163,0x998f6d462142,0x998f6d4621b2,0x998f6d4621e2,0x95cf6d4621f2,19829,82442038163,0x95cf6d462242,0x998f6d462252,0x998f6d462312,0x998f6d462322,0x8eaf6d4928c2,76603567059,76603567699,82442039187,82442039235,76603569139,18661,76469353139,18261,76402244291,18229,76606422451,37406500,18661,19653,20533,40257332,40257348,39274324]
def ns6_28 := numRows 1 0 [(614 * 2^60 + 0x4757b6a30838650),19669,19829,20101,20437,39274724,19653,19829,20101,82447909539,82448795875,0x8eaf6d5caa42,0x8eaf6d5eab92,82447089075,40257764,0x4cc7b6a30f89081,0x4cc7b6a30f89091,0x4cc7b6a30f89111,0x758a91462112,40254148,0x4cc7b6a30f89191,0x3ac548a30f89211,39271108,19653,0x4cc7b6a30f81271,0x776a91461f12,32355316,40254388,39271860,19653,19829,20101,0xeb15229b3,40254148,84319545923,82442038163,0x758a91461fb2,40254148,0x758cfd462112,40254132,39271108,19653,19829,20101,40254900,82440498067,0x8eaf6d5228c2,39110484,82447907523,82447089075,40257764,0x4cc7b6a30f892a1,0x4cc7b6a30f89311,0x4cc7b6a30f89341,0x4ae7b6a30f89351,19829,82442038163,0x998f6d4621f2,0x4ae7b6a30f893a1,0x4117b6a30f894f1,0x4117b6a30f89a41,0x4cc7b6a30f89a81,0x4cc7b6a30f89d91,0x4cc7b6a30f89da1,0x4cc822f6d461f01,40256164,0x4cc7b6a31391f11,0x998f6d462752,0x822f6d48a8c2,69892680659,69892682083,69892682739,17061,69892683699,69758466739,16661,69691357891,16629,69894356403,17061,19653,20533,40255732,40255748,39272724,19653,19685,19829,20101,20469,39273124,19653,19829,20101,82447909539,40258196,0x822f6d5caa42,0x822f6d5eab92,82443812275,40256164,0x4117b6a91462111,39108884,82444630723,82443812275,40256164,0x475822f6d5228c1,18661,37405348,0x99923a153ac2,0x9991d608bdb2,40257764,82447090339,40257764,0xa073324742a2,(619 * 2^60 + 0xbac5187c48386f0),(614 * 2^60 + 0x3db5187c4838780),(493 * 2^60 + 0xab93e26308387e0),0x7aaae5461f12,32355236,40615348,0xf6d9d2b93,39271860,19653,0xf6dd633a3,19653,42057140,80965645475,0x8eaf6d5ca8c2]
def ns6_29 := numRows 1 0 [(520 * 2^60 + 0xbdb572a30f887e0),(619 * 2^60 + 0xbdb5187c48387f0),(590 * 2^60 + 0x3ac5187c4838900),19829,(614 * 2^60 + 0x3db5187c4838950),(619 * 2^60 + 0xbdb5187c48389b0),(576 * 2^60 + 0xbac5187c4838a90),19829,(614 * 2^60 + 0x3db5187c4838b30),(619 * 2^60 + 0xbdb5187c4838d80),(619 * 2^60 + 0xbdb5187c4838d90),(551 * 2^60 + 0xbac5187c4838e10),19829,(614 * 2^60 + 0x3db5187c4838e70),(619 * 2^60 + 0xbdb5187c4839060),0x4cc7b6a30f89341,0x4cc7b6ae5461f11,83180239555,83188137395,42061172,(538 * 2^60 + 0xbac5187c4939070),40615348,0xeb15229b3,30813780,35207876,19653,0x9aeeb1462112,0x4cc7b6a30f89341,0x4d77b6a30f89351,0x4d77b6a30f893b1,0x41d758a30f89491,19829,0x4cc7b6a30f89531,0x4d77b6a30f898c1,0x4d77b6a30f89a31,0x3db5187c4d29a41,0x7b6ae5461f12,0x3db5187c4d39a51,0x998f6d461f12,0x4d77b6a30f89b41,0x4d77b6a30f89b51,0x3ac736a30f89bd1,40614596,0x4cc7b6a30f89c31,0x4d77b6a30f89f01,0x998f6d4621e2,0x998f6d5ca8c2,83180239555,83188137395,42061172,0x3ac6fca31089f11,40615348,0xeb15229b3,30814564,30816180,40254148,0x998f6d4621e2,0x9aef6d4621f2,0x9aef6d4623e2,0x9aef6d462482,0x9aef6d4624d2,0x758d8d462512,40614596,0x998f6d462562,0x758a91462582,30813140,40254148,40254900,0x998f6d4625a2,0x9aef6d462872,82442038163,0x998f6d4da8c2,0xf555caa43,32355236,32355508,40516292,40615348,82442037939,82442038051,0xf555eab93,32355220,32355316,32357044,40254804,39271860,19653,19829,20101,20405,0xf6d9d2bd3,83180236307,83180237091,82440467363,0xf6da5b3f3,83180237987,0xf6dd634b3,42057140,0xf6dd63803,83180238947,0xf6de2bab3,40615348,0xf6ddd3ac3,32357460,35372468,19829,20405,40520900,82442042275,19829,20533,82442042451,20533,83180239971,20485,83180436915,40616212,40616612,40616916,40617812,40618212,40618484,40618644,40618724,40618852,40258580,40619204,20197,20405]
def ns6_30 := numRows 1 0 [(619 * 2^60 + 0xccd7b6a30f89070),40619236,40619284,40652148,19861,19909,20101,20405,20533,41799300,42061748,0x7b6eb15229b2,82442042051,86140927411,0x7b6eb1592a42,0xf6d9fab93,32357476,38780340,19653,80965645475,0x7b6eb159ab22,82442042051,86140927411,0x93ef6d5eab92,82442040483,80428776131,82442042467,82442239411,40258036,40258196,42060516,40258404,0x9992d9d5b4a2,83188137395,0x9af27dedbac2,0x3ac548a6d462111,40254148,0xeb1a5aa43,40614596,20197,82442038163,83178698851,83180239555,41372868,83188137395,42061172,0x758ae55229b2,42056388,86140926659,0x758af55caa42,30814500,30814596,30815220,39107268,19653,0x4757b6ae55228c1,0x8eaf6d5eab92,82447089075,40257764,0x9af1d5edbac2,40618212,0x9af3323abdb2,42061172,83188140259,42061172,(619 * 2^60 + 0xbac518844f89270),0x758a914da8c2,40254148,0xeb1a5aa43,40614596,20197,82442038163,83180239555,40616916,41372868,83188137395,42061172,0x758ae55229b2,42056388,86140926659,0x758af55caa42,30813716,30813812,30815220,39107268,19653,0x4cc758ae5462111,83188136643,42061172,(520 * 2^60 + 0xbdb572a91461f10),0x822f6d5eab92,82443812275,40256164,0x9af045edbac2,40616612,0x9af33208bdb2,42061172,83188138659,42061172]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_0 : keyClosed 6 (keyMem 9 128 ns6_0) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_1 : keyClosed 6 (keyMem 9 128 ns6_1) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_2 : keyClosed 6 (keyMem 9 128 ns6_2) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_3 : keyClosed 6 (keyMem 9 128 ns6_3) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_4 : keyClosed 6 (keyMem 9 128 ns6_4) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_5 : keyClosed 6 (keyMem 9 128 ns6_5) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_6 : keyClosed 6 (keyMem 9 128 ns6_6) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_7 : keyClosed 6 (keyMem 9 128 ns6_7) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_8 : keyClosed 6 (keyMem 9 128 ns6_8) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_9 : keyClosed 6 (keyMem 9 128 ns6_9) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_10 : keyClosed 6 (keyMem 9 128 ns6_10) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_11 : keyClosed 6 (keyMem 9 128 ns6_11) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_12 : keyClosed 6 (keyMem 9 128 ns6_12) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_13 : keyClosed 6 (keyMem 9 128 ns6_13) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_14 : keyClosed 6 (keyMem 9 128 ns6_14) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_15 : keyClosed 6 (keyMem 9 128 ns6_15) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_16 : keyClosed 6 (keyMem 9 128 ns6_16) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_17 : keyClosed 6 (keyMem 9 128 ns6_17) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_18 : keyClosed 6 (keyMem 9 128 ns6_18) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_19 : keyClosed 6 (keyMem 9 128 ns6_19) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_20 : keyClosed 6 (keyMem 9 128 ns6_20) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_21 : keyClosed 6 (keyMem 9 128 ns6_21) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_22 : keyClosed 6 (keyMem 9 128 ns6_22) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_23 : keyClosed 6 (keyMem 9 128 ns6_23) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_24 : keyClosed 6 (keyMem 9 128 ns6_24) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_25 : keyClosed 6 (keyMem 9 128 ns6_25) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_26 : keyClosed 6 (keyMem 9 128 ns6_26) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_27 : keyClosed 6 (keyMem 9 128 ns6_27) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_28 : keyClosed 6 (keyMem 9 128 ns6_28) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_29 : keyClosed 6 (keyMem 9 128 ns6_29) := num_page_ok validKey5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn6_30 : keyClosed 6 (keyMem 9 99 ns6_30) := num_page_ok validKey5 (by decide +kernel)
def book6 := (splitKey (ns6_15.headD 0) (splitKey (ns6_7.headD 0) (splitKey (ns6_3.headD 0) (splitKey (ns6_1.headD 0) (keyMem 9 128 ns6_0) (splitKey (ns6_2.headD 0) (keyMem 9 128 ns6_1) (keyMem 9 128 ns6_2))) (splitKey (ns6_5.headD 0) (splitKey (ns6_4.headD 0) (keyMem 9 128 ns6_3) (keyMem 9 128 ns6_4)) (splitKey (ns6_6.headD 0) (keyMem 9 128 ns6_5) (keyMem 9 128 ns6_6)))) (splitKey (ns6_11.headD 0) (splitKey (ns6_9.headD 0) (splitKey (ns6_8.headD 0) (keyMem 9 128 ns6_7) (keyMem 9 128 ns6_8)) (splitKey (ns6_10.headD 0) (keyMem 9 128 ns6_9) (keyMem 9 128 ns6_10))) (splitKey (ns6_13.headD 0) (splitKey (ns6_12.headD 0) (keyMem 9 128 ns6_11) (keyMem 9 128 ns6_12)) (splitKey (ns6_14.headD 0) (keyMem 9 128 ns6_13) (keyMem 9 128 ns6_14))))) (splitKey (ns6_23.headD 0) (splitKey (ns6_19.headD 0) (splitKey (ns6_17.headD 0) (splitKey (ns6_16.headD 0) (keyMem 9 128 ns6_15) (keyMem 9 128 ns6_16)) (splitKey (ns6_18.headD 0) (keyMem 9 128 ns6_17) (keyMem 9 128 ns6_18))) (splitKey (ns6_21.headD 0) (splitKey (ns6_20.headD 0) (keyMem 9 128 ns6_19) (keyMem 9 128 ns6_20)) (splitKey (ns6_22.headD 0) (keyMem 9 128 ns6_21) (keyMem 9 128 ns6_22)))) (splitKey (ns6_27.headD 0) (splitKey (ns6_25.headD 0) (splitKey (ns6_24.headD 0) (keyMem 9 128 ns6_23) (keyMem 9 128 ns6_24)) (splitKey (ns6_26.headD 0) (keyMem 9 128 ns6_25) (keyMem 9 128 ns6_26))) (splitKey (ns6_29.headD 0) (splitKey (ns6_28.headD 0) (keyMem 9 128 ns6_27) (keyMem 9 128 ns6_28)) (splitKey (ns6_30.headD 0) (keyMem 9 128 ns6_29) (keyMem 9 99 ns6_30))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem validKey6 : keyClosed 6 book6 := (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok kn6_0 (splitKey_ok kn6_1 kn6_2)) (splitKey_ok (splitKey_ok kn6_3 kn6_4) (splitKey_ok kn6_5 kn6_6))) (splitKey_ok (splitKey_ok (splitKey_ok kn6_7 kn6_8) (splitKey_ok kn6_9 kn6_10)) (splitKey_ok (splitKey_ok kn6_11 kn6_12) (splitKey_ok kn6_13 kn6_14)))) (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok kn6_15 kn6_16) (splitKey_ok kn6_17 kn6_18)) (splitKey_ok (splitKey_ok kn6_19 kn6_20) (splitKey_ok kn6_21 kn6_22))) (splitKey_ok (splitKey_ok (splitKey_ok kn6_23 kn6_24) (splitKey_ok kn6_25 kn6_26)) (splitKey_ok (splitKey_ok kn6_27 kn6_28) (splitKey_ok kn6_29 kn6_30)))))
def ns7_0 := numRows 1 0 [0x49f8ea41c228160,79423905554,76605335746,0x3db5187c4838330,0x3ac5187c48383f0,38779587,0x47520e230328450,34119443,79398406866,34121923,76122820722,79427179122,79427179346,79406077138,37398723,69411938066,79423906066,79423906290,0xf8d4623e2,30813171,78283057346,37405347,18660,76605336466,76605338786,79423912034,79427191058,79427191762,0x93f1d49a9071,0xa6cf89a32,0xf3d461f12,30812595,15284,15796,30812611,30812627,30812659,30812963,15796,30815283,39008963,38779827,0xeed461fb2,30812595,0xeb1462022,0xeb1462082,0xeb14da112,79427183090,0xeb1c028c2,37403571,0xeb1c329b2,37403331,79427185554,79427189858,79427553106,39176691,19300,0x776a30f89111,30812595,0xeb1461fb2,0x758a30f89181,0x758a30f891e1,0x758a6cf89271,0x93f044f89351,0xeb15ca1f2,76605335746,0x93f0450f9f11,72441276610,34126771,69891140018,17364,79423908754,79423913058,79424274706,39176691,19300,0x8eb0454621f1,0x8eb0455ca8c1,76605340770,76605702418,37766995,19300,0x49f8ea49c838650,82448467794,0x7b6a31089271,0x93f045089f11,82448466194,0x9991d608a8c1,0x3db5727c48387e0,0x3ac5367c4939070,0x758a6d089f11,83180234946,82440497586,0xf6d5caa42,0x758ae5522111,0x3ac572a90f89270,(591 * 2^60 + 0xc7520e1140b0010),79423905555,76605335747,0x3db5187c4838331,0x3ac5187c48383f1,38779588,0x47520e230328451,34119444,79398406867,34121924,76122820723,38782804,79427179123,79427179347,79406077139,37398724,69411938067,38781204,79423906067,79423906291,0xf8d4623e3,30813172,76605335747,18661,37405348,18661,76605336467,76605338787,79423912035,79427191059,79427191763,0x93f1d49a9072]
def ns7_1 := numRows 1 0 [(333 * 2^60 + 0x9f134641c228010),0xf3d461f13,30812596,15285,15797,30812612,30812628,30812660,30812964,15797,30815284,39008964,38779828,0xeed461fb3,30812596,0xeb1462023,0xeb1462083,0xeb14da113,79427183091,0xeb1c028c3,37403572,0xeb1c329b3,37403332,79427185555,79427189859,79427553107,39176692,19301,0x776a30f89112,30812596,0xeb1461fb3,0x758a30f89182,0x758a30f891e2,0x758a6cf89272,0x93f044f89352,0xeb15ca1f3,76605335747,0x93f0450f9f12,72441276611,34126772,69891140019,17365,79423908755,79423913059,79424274707,39176692,19301,0x8eb0454621f2,0x8eb0455ca8c2,76605340771,76605702419,37766996,19301,0x49f8ea49c838651,82448467795,0x7b6a31089272,0x93f045089f12,82448466195,0x9991d608a8c2,0x3db5727c48387e1,0x3ac5367c4939071,0x758a6d089f12,83180234947,82440497587,0xf6d5caa43,0x758ae5522112,0x3ac572a90f89271,(591 * 2^60 + 0xc7520e194228020),79423905555,76605335747,0x758a6cf89072,0x758a30f89112,(591 * 2^60 + 0xc7520e194228030),79423905555,76605335747,0x758a6cf89072,0xeb1461fb3,(470 * 2^60 + 0x28c3e241c1c8050),0x49f8ea41c328451,79423905555,76605335747,0x776a30f89072,30812596,0x49f7b67c4838651,0x3db78ca30f89071,(591 * 2^60 + 0xc113e2194228060),76605335747,0x4117b6a30f88651,(591 * 2^60 + 0xc7520e194228070),76605335747,0x4757b6a30838651,(470 * 2^60 + 0x28c3e241c228090),(591 * 2^60 + 0xc7520e1942280a0),79423905555,76605335747,0x758a6cf89072,0x822f19461f12,(591 * 2^60 + 0xc7520e1942280d0),79423905555,76605335747,0x758a6cf89072,76602878147,(470 * 2^60 + 0x2b93e241c228100),(591 * 2^60 + 0xc7520e194228110),79423905555,76605335747,0x758a6cf89072,38780004,(470 * 2^60 + 0x28c3e241c170160),38779588,0x3ac5187c4838331,0x3ac5187c4838421,0xeb1c328c3,0x3ac5187c4838441,0x87aeb1461f12,0x49f8ea41c328451,79423905555,76605335747,0x758a311f07f2,0x7587c48388c2,0x758a30838ad2,0x758a30f88ba2,0x5187c4d18c22,0xeb1461f13,0x758a30f89052,0x758a30f89062,0x758a30ad1072,0xa30d19623]
def ns7_2 := numRows 1 0 [(470 * 2^60 + 0x28c2c441c228160),0x7c4d197d3,30809876,0xa30f898c3,0xa30f89993,0xa30f89a33,10677,13477,18933,21372852,21373204,29567172,18261,0xa30f89a43,0xeb1461ef3,0xeb1461f03,0xeb1451f13,30779588,15045,15061,15077,15285,15525,15797,15925,16133,17733,30812372,30812388,30812420,30812596,15285,15797,30812868,30813172,30813460,30814244,30815284,30815396,15285,15797,30815428,32881348,19045,38779828,19045,38781204,38782804,0xeb1461f23,0xeb1461f33,0xeb1461fb3,15285,15797,30812596,30815396,38779588,0xeb1462033,0xeb1462113,15285,15797,30812596,30815396,38779588,0xeb1462143,0xeb1462253,0xeb1462313,0xeb17ca8c3,30816180,30816276,30816356,15285,15797,30816372,30816388,33438404,18405,18661,37403572,18405,37404084,18661,37404948,38782804,0xeb1c329b3,37403332,0xeb1c334a3,37403332,79420602467,79427189443,86139455315,0x758a30f89082,0x758a30f89092,0x5187c4d19112,0xeb1461f13,15285,15797,30812596,30815396,38779588,0xeb1461fb3,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89192,0x5187c4d19272,0xeb1461f13,15285,15797,30812596,30815396,38779588,0xeb1461fb3,0xeb1462113,0xeb1c328c3,37403332,0x758a30f892a2,0x758a30f894d2,0x822a30f89a32,17365,0x758a30f89a82,0x758a30f89d92,0x758a31391f12,70495119555,17061,17189,17285,17365,17381]
def ns7_3 := numRows 1 0 [(543 * 2^60 + 0xbac5187c4228160),17925,34126772,16805,17365,34127284,17061,17365,37404948,18933,69891140019,17365,69891142819,17365,79423912643,38781908,86139453715,0x822eb1461fb2,17365,0x822eb1462112,17365,0x822eb1c328c2,17365,76605340355,37405652,86138077459,0x3ac5187c4838471,0x3ac5187c4838491,0x3ac5188448387e1,0xeb14621f3,0x758a30f89272,0x758a30f89352,0x3ac5187c4838901,0x3ac5187c4838a91,0x3ac5187c4838e11,0x4cc758a30f89061,0x28c3e268c939071,0xeb1461f13,15285,30812596,30815396,38779588,0xeb1461fb3,0xeb1c328c3,37403332,0x758a30f89492,0x518844f89a32,40249540,0x758a30f89bd2,0x998eb1461f02,0x758a31089f12,15285,30812596,30815396,38779588,0xeb1462453,0xeb1462513,0xf6d5228c3,30816180,40254132,35207876,19653,19669,19685,19829,40254388,40254900,82440497587,82440500387,82448464579,0x758a31089fb2,82440497347,0x758a310fa112,0xeb15228c3,30814500,30816356,40254148,0x998eb1c328c2,82447088323,0x3ac5187c4939111,0x758a31089f12,82440497347,0x3ac5187c49a9271,0x758a91461f12,30813716,35568324,19653,0x411758a31089f11,17365,0x999045d628c2,40256468,(326 * 2^60 + 0x1f134641c228170),0xeb1461f13,15301,15797,30812612,30815396,38779588,0xeb1461fc3,0xeb1462113,0xeb1c328c3,37403332,0x822eb1461f12,17365,0x3ac5187c4939071,0x758a31089f12,82440497347,(326 * 2^60 + 0x1f134641c228180),0xeb1461f13,15317,15797,30812628,30815396,38779588,0xeb1c328c3,37403332,0x758a30f89122,0x758a30f89272,0x822eb1461f12,17365,0x3ac5187c4939071,0x758a31089f12,82440497347,(470 * 2^60 + 0x28c3e241c228190),(470 * 2^60 + 0x28c3e241c1501a0),0x28c3e268c838451,0xeb1461f13,30812660]
def ns7_4 := numRows 1 0 [(470 * 2^60 + 0x34a3e241c2281a0),38779588,0xeb1461fd3,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89132,0x758a30f89272,0x822eb1461f12,17365,0x3ac5187c4939071,0x758a31089f12,0xf6dd628c3,19653,(470 * 2^60 + 0x28c3e241c2281b0),0x822eb1461f12,(470 * 2^60 + 0x28c3e241c2281d0),76602026179,(493 * 2^60 + 0xa8c3e241c3281f0),32355492,30815444,0xeb1462113,30815396,0x758a30f89272,30815396,(326 * 2^60 + 0x1f134641c228200),0xeb1461f13,15349,15797,30812756,30815396,38779588,0xeb1461ff3,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89112,0x5187c4d19272,0xeb1461f13,15349,15797,30812756,30815396,38779588,0xeb1461ff3,0xeb1462113,0xeb1c328c3,37403332,0x822eb1461f12,17061,17189,17365,0x3ac5187c4838471,0x28c3e268c939071,0xeb1461f13,15349,30812756,30815396,38779588,0xeb1461ff3,0xeb1c328c3,37403332,0x758a31089f12,0xeb1462453,72105732291,19653,0x3ac548a30f89271,30813716,35568324,19653,(326 * 2^60 + 0x1f134641c228210),21373204,0xeb1461f13,15365,15797,30812788,30815396,38779588,0xeb1461fb3,0xeb1462113,15365,15797,30812788,30815396,38779588,0xeb1bda8c3,30816356,37403332,18661,0x758a30f89152,0xeb1462113,0x758a30f89272,0xeb1462113,0x822eb1461f12,17365,0x822eb1462112,17365,0x3ac5187c4838491,0x3ac5187c4939071,0x518844f89a32,0x758a31089f12,15365,30812788,30815396,38779588,0xeb1462453,0xeb1bda8c3,40254148,0x758a91462112,30814500,30816356,40254148,0x3ac518844f89151,0x411758a31089f11,17365,(470 * 2^60 + 0x28c3e241c228220),0xeb1462113,0x758a30f89272,0x3ac5187c4939071,0x758a31089f12,0xeb1462453,(470 * 2^60 + 0x1f120e230228230),0x758a30f89072,38779588,(326 * 2^60 + 0x1f134641c228240),0xeb1461f13,15397,15797]
def ns7_5 := numRows 1 0 [(470 * 2^60 + 0x29b3e241c228240),30815396,38779588,0xeb1462003,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89162,0x758a30f89272,0x822eb1461f12,17365,0x3ac5187c48384b1,0x3ac5187c4939071,0x758a31089f12,0xf6d5228c3,40254148,0x758a91462112,0x3ac548a30f89271,(470 * 2^60 + 0x28c3e241c228250),0x758a30f89272,0x3ac5187c4939071,(470 * 2^60 + 0x28c20e2b4228260),0x758a30f89072,76602026179,(470 * 2^60 + 0x28c3e241c228270),0xeb1462113,0x3ac518844f89071,(470 * 2^60 + 0x28c3e241c228280),0x758a30f894d2,0x822eb1461f12,(326 * 2^60 + 0x1f1346308228290),0xeb1461f13,0x51868cb11072,30812356,0x7c4d197d3,30809876,0xa30f89a33,10901,11157,13477,18933,21372948,21373204,21373428,29567172,18261,0xa30f89a43,0xa30f89a63,0xeb1461f13,15461,15797,30812820,30813076,30815396,38779588,0xeb1462013,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x5187c4d19172,0xeb1461f13,0x5187c4d19272,0xeb1461f13,0x5187c4d19352,0xeb1461f13,0x822a30f89a32,17365,0x822eb1461f12,17365,0x28c3e268c939071,0xeb1461f13,0x518844f89a32,40249540,0x758a31089f12,82440497347,(591 * 2^60 + 0xc7520e1942282a0),79423905555,76605335747,0x758a6cf89072,(470 * 2^60 + 0x28c3e241c2282d0),(591 * 2^60 + 0xc7520e1942282e0),79423905555,(470 * 2^60 + 0x28c3e241c228300),(470 * 2^60 + 0x28c3e241c228320),(470 * 2^60 + 0x28c3e2414228330),0x5187c4d19072,0xeb1461ef3,0xeb1451f13,30812356,15605,15797,30815396,38779588,0xeb1462083,0xeb1462113,0xeb1c328c3,37403332,0x758a30f891e2,0x758a30f89272,0x822eb1461f12,17365,0x3db5187c4838651,0x3ac5187c4939071,0x758a31089f12,0xeb15228c3,32357060,19493,19653,20197,39534004,20533,(326 * 2^60 + 0x1f134641c228390),0xeb1461f13,15701,15797,30812596,30812740,30815396,38779588,0xeb14620c3,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89222,0x758a30f89272,0x822eb1461f12,17365]
def ns7_6 := numRows 1 0 [(470 * 2^60 + 0x2b93e241c3f0390),0x3ac5187c4939071,0x758a31089f12,0xeb15228c3,40254148,0xeb15caa43,(470 * 2^60 + 0x28c3e241c2283a0),(470 * 2^60 + 0x28c3e241c2283c0),(326 * 2^60 + 0x1f134841c3283e0),(470 * 2^60 + 0x28c3e241c2283f0),38779588,0x3ac5187c4838651,30813076,38779588,19125,0x3ac572a30f89071,31668932,18933,19125,20533,80226761411,39176692,20533,(470 * 2^60 + 0x28c3e241c328400),(470 * 2^60 + 0x28c3e241c310420),0xeb1c328c3,0x28c3e268c838651,29567172,0xeb1461f13,15749,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,15749,30816372,30816388,33438404,18261,0xeb1c32b93,0xeb1c334a3,79420602467,0x758a30f89262,0xeb1c328c3,0x758a30f89352,0xeb1c328c3,0x822eb1461f12,17365,0x822eb1c328c2,17365,0x3ac5187c49a9071,0xeb1c328c3,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x758e194621f2,0x758e195ca8c2,0xf19d63863,19301,(470 * 2^60 + 0x28c3e241c320440),0x87aeb1461f12,0x28c3e268c838651,0xeb1461f13,15781,30813076,30815396,38779588,0xeb1462103,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f89272,0x758a30f89352,0x87aa30f89a32,0x822eb1461f12,17365,17381,17397,17925,35569060,72843930515,72843932835,79425354435,0x87aeb1462102,0x87aeb14621f2,0x87aeb1c328c2,76606782147,0x3ac5187c49a9071,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x43d758a30f89351,0x43d758a310f9f11,0x87aeb15ca8c2,72844786371,39535572,(591 * 2^60 + 0xc7520e194278450),79423905555,76605335747,0x758a6cf89072,0x49f8227c4328511,76605335747,0x49f8ea41c328531,76605335747,0x49f8ea41c328551,79423905555,0x3ac5727c4838561,0x28c3e2630838571,0xa30f89a33,0xeb1461f13,15285,15797,30812964,15797,30815396,15797,38779588,0xeb1462113,15797,0xeb14621b3,15797,0xeb1c328c3,15797,37403332]
def ns7_7 := numRows 1 0 [(583 * 2^60 + 0x3ac51841c2b8450),37404084,18661,0x758a30f89272,15797,0x758a30f89312,15797,0x822eb1461f12,17061,17365,34127284,17061,17365,0x3ac5187c4838581,15797,0x758a30f89272,0x822eb1461f12,17061,34946484,0x3ac5187c4838591,0x3ac5187c48385a1,15797,0xeb1462113,76602026179,18661,38223284,0x3ac5187c48385b1,0x28c3e268c8385d1,13477,0xeb1461f13,15797,30813076,30815396,15797,30815428,32881348,18933,0xeb1462113,30815396,0xeb14621c3,30815396,0xeb1c328c3,37403332,0xeb1c334a3,37403332,0x758a30f89272,30815396,0x758a30f89322,30815396,0x822eb1461f12,17365,69891142819,17365,0x3ac5187c48385f1,15797,38779588,0x3ac5187c4838601,0x28c3e268c838621,29567172,0xeb1461f13,15797,30813028,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,15797,30816372,30816388,33438404,18261,0xeb1c32b63,0xeb1c334a3,79420602467,0x758a30f89272,0xeb1c328c3,0x758a30f89332,0xeb1c328c3,0x822eb1461f12,17365,0x822eb1c328c2,17365,0x28c3e268c838641,0xeb1461f13,15797,30813060,30815396,38779588,0xeb1462113,0xeb14621d3,0xeb1c328c3,37403332,0x758a30f89272,0x758a30f89352,0x87aa30f89a32,0x822eb1461f12,17365,17381,17397,17925,35569076,72843930499,72843932835,79425354435,0x87aeb1462112,0x87aeb14621d2,0x87aeb1c328c2,76606782147,0x49f8ea41c3f0651,79423905555,76605335747,0x8a8a308387f2,38782804,0xeb1461783,0xa311f1a33,0xeb1461a83,0xfc1461f13,38781204,0xeb1462253,0xf6d4623e3,15925,30813076,30813172,30815396,38779588,0xeb1462453,0xeb1462463]
def ns7_8 := numRows 1 0 [(470 * 2^60 + 0x36a5181fc328450),40123076,37404948,0x758a311f0802,0xeb1462453,0x758a311f0812,0xeb1462453,0x758a311f0832,0xeb1462463,0x758a311f0842,0xeb1462463,0x7587c4838852,0x3e268c8388c2,30809876,16053,16661,18261,30810388,30810612,37398724,30816356,37403332,38782804,20533,0xeb0f89273,0xeb0f89353,69881700115,34126532,17365,38781204,20533,0x758a311f0902,0x758a311f0952,0x7587c4838992,0x93f1d48389b2,0xeb14615a3,0xf8d461f13,30813172,38781204,76605335747,0x758b84f889c2,0x758a30838a02,15797,0x758b84f88a42,30813780,0x758a30838a62,0x51868c838ad2,38772500,30812356,15797,16325,16661,18933,30813076,30815396,38779588,38782804,42060276,0xeb1461273,0xeb1461353,69881700115,69891139779,17365,37404948,20533,0x758a30838af2,0x758a30838b82,0x758a309d8ba2,0xa30f89a33,0xeb1461f13,15797,16549,30813076,30813172,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1462253,0xeb14623e3,0xeb1c328c3,37403332,0x758a30f88bb2,0xeb1462113,0x758a30f88bd2,30813076,0xeb14621f3,0x758a30f88be2,0x758a30f88c02,0x5187c4c60c12,0xeb1461f13,15797,0x51868cb10c22,30812356,0x7c4d197d3,30809876,0xa30f89a33,11157,13477,18933,21373204,21373428,29567172,18261,0xa30f89a43,0xa30f89b13,0xeb1461f13,15797,16661,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x5187c4d18c72,0xeb1461f13,0x758a30f88c82,0x758a30f88cc2,0x5187c4d18cf2,0xeb1461f13,0x5187c4d18d02,0xeb1461f13,0x5187c4838d12,0x758a30f88d42,0x5187c4d18d72,0xeb1461f13]
def ns7_9 := numRows 1 0 [(591 * 2^60 + 0xc7520e360328450),79423905555,76605335747,0x93f1d4838ec2,0xeb14623e3,82172061891,37404948,0x758d4cf88f02,0x93f1d4838f72,79423905555,0x758e3d460f92,0x758a30f89022,38779588,76602026179,0x758a30f89042,0x5187c4d19052,0xeb1461ef3,0xeb1451f13,30812356,15797,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x5187c4d19062,0xeb1461f03,0xead461f13,15045,15797,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x93f1d4939072,79427179347,0xf8d4613b3,30813172,38782804,0xeb18913c3,0xeb1891443,30814564,79406077139,37398724,0xa30d195a3,30812356,15797,18149,30813076,30813172,30815396,38779588,0xeb14615b3,0xeb14615d3,30813076,0xeb14615e3,0xeb1461603,0xa30c61613,30812356,15797,0x68cbe9623,15045,21371444,11157,13477,18933,21371460,21373668,30812356,15797,18261,30813076,30815396,38779588,0xa30d19673,30812356,0xeb1461683,0xeb14616c3,0xa30d196f3,30812356,0xa30d19703,30812356,0xa30f89713,0xeb1461743,0xa30d19773,30812356,0xeb0f897b3,30810388,0xeb0f897c3,0x7c4d197d3,8469,8693,14437,18261,0xf89a44,23338772,15045,15797,18933,30810388,30810612,30816356,37403332,0x7c4d19833,30809876,0xa30f89843,0x7c4d19893,30809876,0xa30f898c3,11157,13477,21373204,21373428,29567172,18261,18661,0xa30f89953,0xa30f89993,0xa30f899e3,0xa30f899f3,0xa30f89a03,0xa30f89a13,0xa30f89a23]
def ns7_10 := numRows 1 0 [(326 * 2^60 + 0x1ef34641c328450),21372676,21307156,10437,10453,10469,10501,10565,10597,10677,10901,10949,11253,11541,12325,13221,13509,16053,18933,19125,21372708,21372724,21372772,21372804,21372852,21372948,21372980,21373156,22847764,13477,18933,21373252,22847988,13477,18933,21373508,21373524,21373716,24946884,14197,14261,14453,14469,16325,18261,18437,18661,29567892,18261,29570212,18261,38778980,38782804,0xa30f89a43,11157,13477,21373204,21373428,29567172,18261,79406078739,37398724,79427181379,0xeb1af1cc3,79427182099,0xeb1461ec3,38779588,0xeb1461ee3,0xeb1451ef3,30812356,15797,30813076,30815396,38779588,0xead461f03,15045,15797,30813076,30815396,38779588,79408078611,30812324,15797,30779588,15061,15077,15093,15125,15141,15157,15173,15189,15205,15221,15237,15285,15301,15317,15333,15349,15365,15397,15525,15541,15573,15605,15621,15701,15749,15781,15797,15813,15829,15845,15925,15941,15957,15973,15989,16085,16133,16149,16165,16181,16261,16309,16549,17733]
def ns7_11 := numRows 1 0 [(554 * 2^60 + 0xa8c3e241c328450),17765,17781,17861,17909,18149,18805,30812372,15061,15797,30812388,15077,15797,30812404,30812420,30812436,30812452,30812484,15125,15797,30812500,30812516,15157,15797,30812532,30812548,30812596,15285,15797,30812612,30812628,30812660,30812756,30812788,30812820,30812868,15797,30812884,30812900,30812916,30812932,30812964,15797,30813028,30813060,30780308,15045,15061,15077,15125,15157,15285,15525,15701,15925,16133,16165,17733,17765,30813092,30813108,30813124,30813172,15797,15925,30813188,30813204,30813220,30813236,30813364,30813460,15797,16661,30813476,15797,30813492,30813508,30813556,30813604,30813652,33041940,30814244,15797,18261,30814260,15797,30814276,30814292,30814340,30814388,30814436,36319524,30814660,30814788,30814948,32879380,30815092,30815140,15797,30815188,30815284,30815300,30815316,30815348,30815364,30815380,30782628,15045,15061,15077,15125,15157,15205,15285,15333,15525,15925,16133,17733,30815428,15797,38778612,30816596,38779396,38746804,32783044,16053,16069]
def ns7_12 := numRows 1 0 [(548 * 2^60 + 0xbac3e241c328450),18709,18757,18901,18917,18933,18949,18965,18981,18997,19045,19125,19941,38779604,18949,38779620,18965,38779668,18981,38779700,18997,38779828,19045,32882100,38780468,19941,38780596,38780676,39174420,38782276,39176020,40126964,0xeb1461f23,15061,15797,30812372,30813076,30815396,38779588,0xeb1461f33,15797,30812420,30813076,30815396,38779588,0xeb1461f43,0xeb1461f63,15125,15797,30812484,30813076,30815396,38779588,0xeb1461f73,0xeb1461f83,15205,15797,30813076,30815396,38779588,0xeb1461f93,0xeb1461fb3,15285,15797,30812596,30813076,30815396,38779588,0xeb1461fc3,0xeb1461fd3,0xeb1461fe3,30815396,0xeb1461ff3,0xeb1462003,0xeb1462013,0xeb1462023,0xeb1462033,15525,15797,30813076,30815396,38779588,0xeb1462043,0xeb1462063,38779588,0xeb1462083,0xeb1462093,0xeb14620b3,0xeb14620c3,30813076,0xeb14620e3,0xeb1462103,0xeb1452113,30779588,15045,15061,15077,15125,15157,15205,15285,15365,15525,15925,15941,16133,17733,17861,30812372,30812420,30812484,30812516,30812596,30812788,30812868,32353172,30813172,30813188,30813460,30814244,30814276,30815140,32355492,30815428,32881348,19125,38781204,38782804]
def ns7_13 := numRows 1 0 [(470 * 2^60 + 0x28c42441c328450),0xeb1462133,0xeb1462143,15797,30812868,30813076,30815396,38779588,0xeb1462153,0xeb1462163,0xeb1462173,38779588,0xeb1462183,0xeb1462193,0xeb14621b3,15797,0xeb14621c3,30815396,0xeb14621d3,0xeb14621e3,0xeb14521f3,30779588,15045,15061,15077,15125,15205,15285,15317,15525,15925,15973,16133,17733,17781,30812372,30812388,30812420,30812484,30812516,30812596,30812628,30812868,32353172,30813172,30813220,30813460,30814244,30814340,30815140,32355492,30815428,32881348,19125,38781204,38782804,0xeb1462203,0xeb1462213,0xeb1462223,0xeb1462233,0xeb1462243,15797,30813076,30815396,38779588,0xeb1462253,15797,16133,30813076,30813716,30815396,38779588,0xeb1462263,0xeb1462273,30813076,0xeb1462283,0xeb14622a3,0xeb14622d3,0xeb1462303,0xeb1462313,15797,16661,30813076,30813460,30815396,38779588,0xeb1462323,15797,0xeb1462333,0xeb1462343,0xeb1462353,0xeb1462363,0xeb1462383,0xeb14623c3,38779588,0xf8d4623e3,30813172,38782804,79427183747,0xeb1cba5f3,0xeb14626d3,79427184563,0xeb1c328a3,37403332,76594555075,30813396,37170708,30814100,15797,18933,30814116,30814132,30814148,15797,30814180,30814196,30814212,30814404,36319524,30814628,30814820,37401364,30815620,30815668,30815956,33437428,30816084,30816100]
def ns7_14 := numRows 1 0 [(470 * 2^60 + 0x37751841c328450),15797,30816148,30816164,30816180,15797,30816244,30816260,30816276,30816292,30816308,30816324,30816340,30783588,15045,15061,15077,15125,15157,15205,15285,15525,15749,15925,16133,17733,30816372,15797,30816388,15797,30816404,37403140,37337780,18261,33176260,16277,16325,16341,16357,16389,17461,18021,18053,18149,18197,18213,18229,18245,18261,18277,18293,18309,18405,18437,18517,18661,18677,19573,37403348,18277,37403364,37403412,18293,37403492,18309,37403572,18405,37403812,18517,33439156,16341,18437,18661,18677,37404212,37404420,19573,37404612,37765396,18661,37405348,18661,37406020,42059492,39110484,19957,38782980,38783204,19093,0xeb1c328d3,37403332,0xeb1c328e3,37403332,0xeb1c32903,37403332,76602026275,0xeb1c32943,37403332,0xeb1c32963,37403332,0xeb1c329b3,37403332,79427185219,0xeb1c32ac3,37403332,76602026739,0xeb1c32b63,0xeb17cab93,30814196,30816116,30816180,32356452,30816372,30816388,33438404,18437,18661,37404084,18661,37404948,38782804,0xeb1c32bf3,37403332,0xeb1c32d13,37403332,76602027475,79427186195,0xeb1a52f93]
def ns7_15 := numRows 1 0 [(591 * 2^60 + 0xbac5f241c328450),0xeb1c33023,37403332,79427186979,76598817555,0xeb1c333a3,37403332,0xeb1adb4a3,30816116,30816180,32356452,30816372,30816388,33438404,18437,18661,37404084,18661,37404948,38782804,0xeb1c334c3,37403332,79419356915,79420602227,79420602291,0xeb1cab863,32881348,19125,38781204,38782804,79420602483,79420602499,76604095171,38780868,39176020,38782980,19125,38783204,79427189859,79427190195,79427191059,79427191763,79427192131,79427553107,38783204,39111156,19125,19301,19589,19653,19957,19973,20533,0x5187c4d19082,0xeb1461f13,15077,15797,30812388,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x5187c4d19092,0xeb1461f13,15797,30812420,30813076,30815396,38779588,0xeb1461f33,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f890a2,76602026179,0x5187c4d190c2,0xeb1461f13,15157,15797,30812516,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f890d2,0x5187c4d190e2,0xeb1461f13,15205,15797,30813076,30815396,38779588,0xeb1461f83,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f890f2,0x5187c4d19112,0xeb1461f13,15285,15797,30812596,30813076,30815396,38779588,0xeb1461fb3,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f89122,0xeb14621f3,0x758a30f89132,0x758a30f89142,30815396,0x758a30f89152,0xeb1462113,0x758a30f89162,0x5187c4d19172,0xeb1461f13]
def ns7_16 := numRows 1 0 [(470 * 2^60 + 0x28c3e2460328450),0x5187c4d19192,0xeb1461f13,15525,15797,30813076,30815396,38779588,0xeb1462033,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f891a2,0x758a30f891c2,38779588,0x758a30f891e2,0x758a30f891f2,0x758a30f89212,0x758a30f89222,30813076,0x5187c4d19242,0xeb1461f13,0x758a30f89262,0xeb1c328c3,0x758a30ad1272,0xeb14615b3,0xa30d19623,30812356,0xeb0f897b3,0x7c4d197d3,30809876,0xa30f898c3,0xae4f89a33,13477,18933,21373204,21373428,29567172,18261,0xa30f89a43,0xeb1461ef3,0xeb1461f03,0xeb1451f13,30779588,15045,15061,15077,15125,15157,15205,15285,15349,15525,15925,15957,16133,16261,17733,30812388,30812420,30812484,30812516,30812596,30812756,30812868,32353172,30813172,30813204,30813460,30813492,30814244,30815140,32355492,30815428,32881348,19125,38781204,38782804,0xeb1461f23,0xeb1461f33,0xeb1461f63,0xeb1461f83,0xeb1461fb3,0xeb1461ff3,0xeb1462033,0xf6d462113,30813076,30815396,38779588,0xeb1462143,0xf6d4621f3,30813076,30815396,38779588,0xeb1462243,0xeb1462253,0xeb14622a3,0xeb1462313,0xeb1462333,0xeb17ca8c3,30816116,30816180,32356452,30816372,30816388,33438404,18437,18661,37404084,18661,37404948,37405348,38782804,0xeb1c32b93,37403332,0xeb1c334a3,37403332,79420602467,79427189443,86139455315,0x758a30f89282,0x758a30f89292,0x5187c4d192a2,0xeb1461f13,15797,30812868,30813076]
def ns7_17 := numRows 1 0 [(470 * 2^60 + 0x34a3e24a8328450),38779588,0xeb1462113,0xeb1462143,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f892b2,0x758a30f892c2,76602026179,0x758a30f892d2,38779588,0x758a30f892e2,0x758a30f892f2,0x758a30f89312,15797,0x758a30f89322,30815396,0x758a30f89332,0xeb1c328c3,0x758a30f89342,0x758a30ad1352,0xeb14615d3,0xa30d19623,30812356,0x7c4d197d3,30809876,0xa30f898c3,0xae4f89a33,13477,18933,21373204,21373428,29567172,18261,0xa30f89a43,0xeb1461ef3,0xeb1461f03,0xeb1451f13,30779588,15045,15061,15077,15157,15205,15285,15301,15525,15925,15989,16133,16181,17733,30812372,30812388,30812420,30812484,30812516,30812596,30812612,30812868,32353172,30813172,30813236,30813460,30813556,30814244,30815140,32355492,30815428,32881348,19125,38781204,38782804,0xeb1461f23,0xeb1461f33,0xeb1461f63,0xeb1461f83,0xeb1461fb3,0xeb1461fc3,0xeb1462033,0xf6d462113,30813076,30815396,38779588,0xeb1462143,0xf6d4621f3,30813076,30815396,38779588,0xeb1462243,0xeb1462253,0xeb1462283,0xeb1462313,0xeb1462363,0xeb17ca8c3,30816116,30816180,32356452,30816372,30816388,33438404,18437,18661,37404084,18661,37404948,38782804,0xeb1c32b93,37403332,0xeb1c334a3,37403332,79420602467,79427189443,86139455315,0x758a30f89362,0x758a30f89372,0x758a30f89382,0x758a30f89392,0x5187c4d193a2,0xeb1461f13,15797,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1462243]
def ns7_18 := numRows 1 0 [(470 * 2^60 + 0x3865184e8328450),37403332,0x93f044f893b2,76605335747,0x758a30f89402,15797,0x758a30f89462,0x5187c4d194d2,0xeb1461f13,15797,17925,18261,18933,30813076,30815396,38779588,38781204,42060276,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,37404948,42059604,0x758a30f894f2,0x758a30f89582,0x758a30d415a2,0xeb14623e3,69891139779,17365,0x822a30d19622,17365,69891139779,17365,0x8227c4d197d2,17365,69891137299,17365,0x822a30f898c2,17061,17365,0x5187c4d41a32,0xa30f89d93,0xa31391f13,34121924,16837,17061,17125,17189,17381,17397,17925,34122644,17365,34124964,17365,38781204,38781908,69881700627,17365,69881700851,17365,69889894595,17365,37404948,37405652,0x822a30f89a42,17365,0x758a30f89a82,15797,17733,30813076,30814500,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb18928c3,30816356,37403332,0x758a30f89a92,0x758a30f89aa2,30813076,0x758a30f89ab2,0xeb14621f3,0x758a30f89ad2,0xeb1462113,0x758a30f89b02,0x758a30f89b32,0x93f044f89b42,76605335747,0x93f044f89c82,0xeb14623e3,82172061891,37404948,0x758a30f89d92,15797,18261,30813076,30814244,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f89da2,15797,0x758a30f89db2,0xeb1462113,0x758a30f89dc2,0x758a30f89dd2,0x758a30f89de2,0xeb14621f3,0x758a30f89e02,0x93f044f89e12,0x88ceb1461e32,0x822eb1461ec2,0x822eb1461ef2,17365,0x822eb1461f02,17365,0x93f045089f12,79423906291,69881701091,0xeb14623a3,38779588,0xf8d4623e3]
def ns7_19 := numRows 1 0 [(470 * 2^60 + 0x2bf47c7c4328450),38781204,79423906947,79423907267,0xeb1462723,15797,18933,30813076,30815396,38779588,0xeb1462733,0xeb1462743,0xeb1462753,15797,0xeb1462773,0xeb1462783,30813076,0xeb1462793,73783453667,69891139747,17365,69883668675,30813620,33041940,30813924,30813988,30814020,33894692,30814868,34124564,30815492,30815572,34125556,30816452,30816532,36715012,30816868,34060980,16661,17365,33635012,16453,16549,16597,16613,16629,16645,16661,16677,16693,16709,16805,16837,16917,17061,17077,17109,17125,17157,17173,17189,17253,17269,17285,17301,17317,17333,17349,17365,17381,17397,17413,17797,17877,17925,17941,17957,17989,19557,34126548,17365,34126564,16677,17365,35568404,34126644,16693,17365,34126692,16709,17365,34126772,16805,17365,34127012,16917,17365,35569060,34487732,17061,17077,17125,17189,17381,17397,17925,17941,34127412,17365,34127620,17365,42057892,36323604,17925,18661,19093,19973,37405124,18933,37405348,18661,18933,19093,36324308,40060228,69891139795,17365,69891139811]
def ns7_20 := numRows 1 0 [(542 * 2^60 + 0xbac51c7c4328450),69891139843,17365,69891139859,69891139907,17365,69891139939,17365,69891140019,17365,79423908419,69891140291,17365,69891140323,72843930499,70629338003,17061,17125,17189,17381,17397,17925,34127284,17061,17365,37404948,18933,69891140595,17365,69891140883,17365,79423909395,69891141667,17365,69891141859,79423910179,69887931155,69891142563,17365,0xeb1a834a3,34486980,17061,17125,17189,17381,17397,17925,34127284,17061,17365,37404948,18933,69891142851,17365,79423912035,79425354243,69893208771,17365,39174420,38781380,19125,38781604,38781668,38781732,35963860,19125,38781924,38781940,38782468,79423913059,79423913395,79423913731,79424274707,38781604,38781908,38782804,39111156,19125,19301,19589,19653,19957,19973,20533,79427191763,0x822eb1461f22,17365,0x822eb1461f32,17365,0x822eb1461f42,0x822eb1461f62,17365,0x822eb1461f82,17365,0x822eb1461fb2,17365,0x822eb1462032,17365,0x87aeb1462102,0x758a31392112,70629337283,17061,17125,17189,17381,17397,17925,34127284,17061,17365,37404948,18661,18933,69891140499,17365,69891142819,17365,79423912643,38781908,86139453715,0x822eb1462142,17365,0x822eb1462162,0x87aeb14621d2,0x758a313921f2,70629337283,17061,17125]
def ns7_21 := numRows 1 0 [(537 * 2^60 + 0x3ac51887c328450),17381,17397,17925,34127284,17061,17365,37404948,18933,69891140499,17365,69891142819,17365,79423912643,38781908,86139453715,0x822eb1462242,17365,0x758b85462252,34126532,17365,0x822eb1462312,17365,0x758afd4623e2,32619204,19157,42057268,37404948,86131485683,0xeb1892e13,0x8eb045462482,0x8eb0454625c2,0x758be5462722,30816356,37403332,0x8eb0454627b2,0x8eb0455228c2,76605336467,76602027443,76605337107,69891141523,17365,69891141827,76605337891,76605338787,69889898227,69891143539,17365,69891143603,17365,0xeb1c63863,34486980,17061,17125,17189,17381,17397,17925,34127284,17061,17365,37404948,18933,69891143795,17365,69891143811,17365,76606781955,69893765827,17365,37765396,18661,37405124,18437,37405348,18661,37405412,37405476,35767252,18437,18661,37405668,37405684,37406212,76605340771,76605341107,18661,37405348,18661,37405652,18661,76605341235,76605702419,37405348,37405652,37766996,18661,18933,19301,19589,19653,19957,19973,20533,42060004,86138077859,42060004,79427191763,0x822eb1c32b92,17365,76605340355,37405652,86138077459,0x822eb1c334a2,17365,76605340355,37405652,86138077459,0x93f045d63862,38781908,86139453715,0x93f1d608bac2,79427191763,0xa0727e3ac112,0xa0727e3ac3d2,0x28c3e268c838661,0xeb1461f13,15061]
def ns7_22 := numRows 1 0 [(493 * 2^60 + 0xa8c3e241c330450),30812372,30813076,30813092,30815396,38779588,0xeb1461f23,0xeb1462113,0xeb14621f3,0xeb1462203,0xeb1c328c3,37403332,0x822eb1461f12,17365,0x28c3e268c838671,0xeb1461f13,15077,15797,30812388,30813076,30813108,30815396,38779588,0xeb1c328c3,37403332,0x758a30f89082,0x758a30f89272,0x758a30f89352,0x758a30f89362,0x822eb1461f12,17365,0x3ac5187c4838681,0x28c3e268c838691,0xeb1461f13,30812420,30813076,30813124,30815396,38779588,0xeb1461f33,0xeb1462113,0xeb14621f3,0xeb1462213,0xeb1c328c3,37403332,0x758a30f89092,0x758a30f89272,0x758a30f89352,0x758a30f89372,0x822eb1461f12,17365,0x3ac5187c48386a1,0x822eb1461f12,0x3ac5187c48386b1,76602026179,0x28c3e268c838781,0xeb1461f13,15525,15797,30812740,30813076,30815396,38779588,0xeb1462033,0xeb1462113,0xeb14621f3,0xeb1462233,0xeb1c328c3,37403332,0x758a30f89192,0x758a30f89272,0x758a30f89352,0x758a30f89392,0x822eb1461f12,17365,0x3ac5187c4838791,0x3ac5187c48387a1,0x3ac5187c48387b1,38779588,0x2b93e268c8387e1,0xeb14d9f13,32353172,30815140,39172804,0xeb15ca113,0xeb15ca1f3,0xeb15ca243,0xeb1c32b93,37403332,0x758ae4f89272,0x758ae4f89352,0xeb14621f3,0x758ae4f893a2,0x822eb15c9f12,17365,0x3ac5188f84a87f1,0x758a6cf89072,0x758a310f9352,0xeb14623e3,0x758a311f21f2,0x758a312323e2,0xeb15ca8c3,31668932,19301,0x3ac5187c4838851,31668932,18933,0x3ac5187c4838891,0x3ac5187c48388a1,0x758a30f89272,0x3ac5187c48388b1,0xeb1462113,0x3ac3e24d48388c1,0xeb10f9f13,30813076,31668932,19125,19301,0x28c3e268c838951,0xeb1461f13,15797,15925,30813076,30813172,30813364,30815396,38779588,0xeb1462113]
def ns7_23 := numRows 1 0 [(470 * 2^60 + 0x38651841c4a8450),37403332,0x758a30f89272,0x822eb1461f12,17365,0x3ac5187c4838961,0xeb1462113,0x3ac5187c4838971,0x758a30f89272,0x3ac5367c48389b1,0x758ae4f89352,30813716,0x758b855c9f12,0x3ac5187c4838a21,0x3ac5187c4838a31,0x3ac5187c4838a61,0xf19d628c3,18261,0x3ac5187c4838aa1,0x758a30f89272,0x3ac5184d4838ad1,0xeb14621f3,0xeb15ca8c3,31668932,18437,19301,0x28c3e268c838b31,0xeb1461f13,15797,16133,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1462253,0xeb1462303,0xeb1c328c3,37403332,0x758a30f89272,0x822eb1461f12,17365,0x3ac5187c4838b41,0x3ac5187c4838b61,0x758a30f89272,0x3ac5187c46a0ba1,0x758a310f9f12,0xeb15ca8c3,30814596,31668932,19301,0x3ac51887cf88bd1,0xeb15ca8c3,30814596,0x3ac5187c4cb8c01,0x78ceb1461f12,0x28c3e268c6b8c21,0xeb1461f13,0x5187c4d19352,0xeb1461f13,0x51887cf89a32,22849732,15461,19301,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x28c3e268c838c71,0xeb1461f13,0x3ac5187c4838d41,0x28c3e268c838d71,0xeb1461f13,0x3ac5367c4838d81,0x3ac5187c4838dd1,0x3ac5187c4838de1,0x758a30f89272,0x3c65187c49a8e31,16661,0x3ac5187c4838e61,15797,0x28c3e268c838e71,0xeb1461f13,15797,30813076,30813460,30813604,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1462313,0xeb1462383,0xeb1c328c3,37403332,0x758a30f89272,0x758a30f89352,0x822eb1461f12,17365,0x3ac5187c4838e81,15797,0x3ac5187c4838e91,0x758a30f89272,0x3ac5187c4838f41,76602026179,0x3ac5187c4838f51,30815396,0x3ac5187c4838f61,30815396,0x3ac5187c4838ff1,38779588,0x3ac5187c4839001,0xeb1c328c3,0x3ac5187c4839011,0xeb1c328c3,0x3ac5187c49a9051,0x96ca30f89a32,0x96ceb1461ef2,0x758a310f9f12,80964102307,0xeb15ca8c3,31668932,19301,19317,19333,19397,19989,39534004,80964103059]
def ns7_24 := numRows 1 0 [(603 * 2^60 + 0x3ac6947c4828450),80972069571,0x96ceb1462112,0x96ceb14621f2,0x96ceb1c328c2,80970693315,0x3ac5187c49a1061,0x758a310f9f12,0xeb15ca8c3,31668932,19301,19829,0x28c3e268c889071,0xeb1461f13,15285,15797,30812596,30815396,38779588,0xeb1461fb3,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89122,0x758a30f89132,0x758a30f89152,0xeb1462113,0x758a30f89162,0x5187c4d19172,0xeb1461f13,0x758a30f89182,0x758a30f891e2,0x758a30f89222,0x758a6cf89272,0x758a30f89312,15797,0x758a30f89322,30815396,0x758a30f89332,0xeb1c328c3,0x758a30f89342,0x758a30ad1352,0xeb14615d3,0xa30d19623,30812356,0x7c4d197d3,30809876,0xa30f898c3,0xd28f89a33,18933,21373204,29567172,18261,0xa30f89a43,0xeb1461ef3,0xeb1461f03,0xeb1451f13,30779588,15045,15061,15077,15157,15205,15285,15301,15525,15925,15989,16133,16181,17733,30812372,30812388,30812420,30812516,30812596,30812612,30812868,30813172,30813236,30813460,30813556,30814244,32355492,30815428,32881348,38781204,38782804,0xeb1461f23,0xeb1461f33,0xeb1461f83,0xeb1461fb3,0xeb1461fc3,0xeb1462033,0xf6d462113,30815396,38779588,0xeb1462143,0xeb15ca1f3,0xeb1462253,0xeb1462283,0xeb1462313,0xeb1462363,0xeb17ca8c3,30816180,32356452,30816372,30816388,33438404,18661,37404084,18661,37404948,38782804,0xeb1c334a3,37403332,79420602467,79427189443,86139455315,0x758a30f89362,0x758a30f89372,0x758a30f89392,0x758a6cf893b2,0xeb15ca1f3,30814500,0xeb1892b93,0x758a30f89422,0x758a30f89432]
def ns7_25 := numRows 1 0 [(470 * 2^60 + 0x28c3e2518838450),0x758a30f894a2,0xeb1462113,0x5187c4d19532,0xeb1461f13,15797,17733,30815396,38779588,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89542,0x758a30f89562,0xeb1462113,0x758a30ba15a2,0xeb15ca8c3,30813812,31668932,19301,0x758ae54615d2,30813812,0x758a30cb9602,0xf19d628c3,0x51868cbb9622,30812356,0xa310f9a33,22849732,15461,19301,0xeb14621f3,0xeb15ca8c3,31668932,19301,0x5187c4d19672,0xeb1461f13,0x758a30f89742,0x5187c4d19772,0xeb1461f13,0x758ae4f89782,0x7587c4cb97c2,0xf19d61f13,0x3e268cc497d2,30809876,0x87cf89a33,11157,15461,19301,0xeb10f9f13,30813076,31668932,19301,0x5187c4d19832,0xeb1461f13,0x758a30f89862,0x5187c4d19892,0xeb1461f13,0x5187c4d298c2,0xa310f9f13,22849732,19301,0x5187c4d19972,0xeb1461f13,19989,30813076,30815396,38779588,19125,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,18437,0x758a30f89992,0x5187c4e19a32,80954662643,0xa30fd9f13,21372948,27599348,18933,21374052,21374308,39528612,21866692,10901,11893,12677,13221,14197,15285,15461,16837,17125,18437,19125,19317,19333,19397,19829,19989,20197,30812596,20533,22850116,27601812,15461,18933,19301,31667364,19301,38780004,19125,39176692,19301,0xae5462113,15461,19301,0xe194621f3,15461,18261,19301,0xe195ca8c3,18261,31668324,19301,37403748,18437,37766996]
def ns7_26 := numRows 1 0 [(603 * 2^60 + 0x47551868c838450),0x51887cf89a42,22849732,19301,0x758a30f89a52,15797,0x758a30f89ae2,0x758a30f89b32,0x758a6cf89b42,0x758a30f89b92,0x758a30f89ba2,0xeb1462113,0x78ca310f9bf2,18261,0x758a30f89c22,15797,0x758a30f89c32,15797,30813076,30814244,30814388,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f89c42,15797,0x758a30f89c52,0xeb1462113,0x758a30f89d02,0x758a30f89d12,30815396,0x758a30f89d22,30815396,0x758a30f89d72,0x758a30f89e02,0x758a30f89e92,38779588,0x758a30f89ea2,0x758a30f89eb2,0x758a310f9ef2,80964102307,0xeb15ca8c3,31668932,19301,19317,19333,19397,19989,39534004,80964103059,80964105379,80972069571,0x758a310f1f02,0xeb15ca8c3,31668932,19301,19829,0x758a30fd9f12,15285,15797,30812596,30815396,38779588,0xeb1461fc3,0xeb1461fd3,0xeb1461ff3,0xeb1462003,0xeb1462013,0xeb1462023,0xeb1462083,0xeb14620c3,0xeb14da113,0xeb14621b3,15797,0xeb14621c3,30815396,0xeb14621d3,0xeb14621e3,0xeb14521f3,30779588,15045,15061,15077,15125,15205,15285,15317,15525,15925,15973,16133,17733,17781,30812372,30812388,30812420,30812484,30812596,30812628,30812868,30813172,30813220,30813460,30814244,30814340,32355492,30815428,32881348,38781204,38782804,0xeb1462203,0xeb1462213,0xeb1462233,0xeb14622b3,0xeb1462303,0xeb1462383,0xeb14da3e3,0xeb1462403,0xeb1462463,15797,30815396,38779588,0xeb14da483,0xeb14624b3,0xeb14624c3]
def ns7_27 := numRows 1 0 [(483 * 2^60 + 0x2b94a67c4838450),18933,0xeb1462563,15797,30813076,30815396,38779588,0xeb1462573,0xeb1462583,15797,0xeb14625a3,15797,0xeb1462633,0xeb1462663,0xeb1462673,0xeb14626c3,0xeb1462793,0xeb1462823,0xeb1462853,0xeb1462863,0xeb15ca873,0xeb15ca8a3,31668932,19301,19317,19333,19397,19989,39534004,0xeb14628b3,0xeb149a8c3,30812596,15285,15797,30812612,30812628,30812660,30812756,30812788,30812820,30812852,30812964,15797,30813028,30813060,30780308,15045,15061,15077,15125,15157,15285,15525,15701,15925,16133,16165,17733,17765,30813092,30813108,30813124,30813252,30813364,30813604,30813764,30813812,15797,30813908,30814212,30814388,30814548,30814596,15797,30814708,30814724,30814884,30815044,30815076,30815140,15797,30815284,30815412,30815460,30815636,30815764,30815860,30816004,30816036,30816116,15797,30816260,30816276,30816420,30816564,30816660,30816788,30816820,40942212,30816916,15797,31636148,19301,19829,31308484,15301,15317,15349,15365,15381,15397,15413,15429,15445,15461,15477,15493,15605,15701,15877,16005,16037,16229,16277,16501,16805,16837,17125]
def ns7_28 := numRows 1 0 [(539 * 2^60 + 0xbac5187c4838450),17285,17429,17525,17621,17829,17877,18101,18405,18437,18789,19045,19125,19189,19253,19269,19285,19301,19317,19333,19349,19397,19413,19445,19477,19781,19797,19829,19845,19861,19909,19989,20005,20021,20037,20053,20069,20085,20149,20165,20181,20197,20293,20325,20405,31668948,15477,19301,31668964,15493,19301,39533332,39533364,39533412,34126772,18261,18933,19301,20197,31800420,15925,16133,17733,19989,32521380,19301,39533812,20533,35077556,19317,19333,19397,19477,19829,19989,20197,32849460,19301,33242884,19301,36521284,19301,0xeb15ca8d3,30813092,31668932,19301,0xeb15ca8e3,30813108,31668932,19301,0xeb15ca903,30813124,31668932,19301,0xf19d62943,19301,0xf19d62963,19301,0xeb15229b3,30813076,30813716,30813764,30814500,30814548,30815284,30815396,30816356,31308484,15461,15797,16661,17365,18261,18933,19045,19301,19653,20197,20533,42056628,42057140,86131485123,86131485139,0xf19d629f3,20533,0xf6d5caa43,30813812,30814596]
def ns7_29 := numRows 1 0 [(470 * 2^60 + 0x33a5487c4838450),39172804,0xeb15caac3,31668932,19301,0xf6dd62b23,20533,42057140,0xeb15fab93,30813460,30814244,30815220,30815396,15797,30815428,30815444,32553668,16053,19093,19173,19301,19397,19493,19989,32357476,16661,18261,32554420,18933,19093,19301,38781204,38782804,0xeb165abf3,31668932,19301,0xeb16d2d13,31668932,19301,0xf19d62d43,0xeb1a52e73,38779588,0xeb185b023,31668932,19301,0xf19d63053,0xeb1a53183,38779588,0xeb1a53343,0xeb1a53363,0xeb1a533a3,30815428,31668932,18933,19301,19397,86131487795,0xeb1bbb4a3,31308484,15381,16837,17125,18437,19125,19317,19333,19397,19829,19989,20197,39534004,0xf19d634c3,19301,79420602227,79421094595,19045,32881764,16069,19125,39173652,39534260,38781380,38781668,38782980,39536916,39536964,39537108,39012852,19125,19317,19333,19397,19829,19989,20053,20197,20293,20325,42060388,39176852,39537332,86139452339,79422143587,38781204,38782804,79424274707,39176692,19301,79427553107,39176692,19301,0x758a310f9f22,0xeb1462203,0xeb15ca8c3,31668932,19301,0x758a310f9f32,0xeb1462213,0xeb15ca8c3,31668932,19301,0x758ae5461f62,31668932,19301,0x78ceb1461f82,19301,0x758a311f1fb2,0xeb14da8c3]
def ns7_30 := numRows 1 0 [(470 * 2^60 + 0x2b95187ec838450),30814500,30816356,31308484,15461,18261,19301,20197,42056628,86131485107,0x78ceb1461fd2,0x758a3108a022,80964102339,20533,0x758a310fa032,0xeb1462233,0xeb15ca8c3,31668932,19301,0x96ceb1462082,20533,0x96ceb14620b2,0x758ae54620c2,0x758a312b2112,80964102307,0xeb14da8c3,30812788,32353172,30813812,30815140,30816260,31308484,15365,16837,17125,19125,19317,19333,19397,19829,19989,20069,20197,39534004,86131485107,0xeb15caa43,0xeb1a52b93,31668932,18933,19301,0xf19d634a3,19301,79421455043,19125,39176692,19301,0x758a310fa142,0xeb15ca8c3,31668932,19301,0x758a3112a1f2,0xeb1462313,0xeb1462563,80964102307,0xeb17ca8c3,30816356,15797,30816388,33438404,19301,19333,19989,32357476,16661,18933,37404084,19301,37404948,38782804,0xf19d62b93,19301,0xeb1c334a3,31668932,18261,19301,79420602467,79421455043,19125,38782804,39537140,86139455315,0x78ceb1462242,19301,0x758a31182252,0xeb15ca8c3,31668932,19301,0x758ae5462272,0x758a311c2312,0xeb15ca8c3,31668932,19301,0x78ceb1462342,0x758e19462462,37403332,0x758be5462562,30814212,30816356,37403332,0x758e19462662,0x758e19462672,0x8eaeb1462822,0x96ceb1c328a2,80970693315,0x758e194da8c2,37403332,0xeb1c32b63,0xeb17cab93,30814196,30816180,32356452,30816372,30816388,33438404,18661,37404084,18661,37404948]
def ns7_31 := numRows 1 0 [(591 * 2^60 + 0xc75572a30838450),0xeb1c32e73,37403332,0xeb1802f93,31668932,19301,0xf19d62fb3,0xeb1c33183,37403332,0xeb1c333a3,37403332,0xeb1c33703,0xeb1c33723,0xeb1c33773,30816388,31668932,18261,19301,19333,0xeb1c037b3,31668932,19301,86131488771,0xeedd63863,15413,16837,17125,18437,19125,19317,19333,19397,19829,19989,20197,39534004,0xf19d63873,19301,0xf19d63883,19301,76602522307,18405,33438820,16357,18437,18661,18677,39534532,37405124,37405412,39536228,39536260,39536404,37701460,18437,19125,19317,19333,19397,19797,19829,19989,20021,20197,20325,39536644,39536868,86138076083,76603571299,37404948,38782804,77346815411,19301,39536868,76605702419,37766996,19301,79427553107,39176692,19301,0xa06eb1c329b2,86138075843,0x758e195caa42,37403332,0x758e19a52b92,37403332,0xf19d63863,18933,19301,76602882755,18437,38782804,19301,86139455315,0x78ceb1c334a2,19301,76602882755,18437,37766996,19301,0x93ef19d63862,19125,39176692,19301,0x93f1d5e33ac2,19125,38782980,19125,79427553107,39176692,19301,0xa0727e3abc62,0xa0727e404752,86139849203,42060644,0x3ac5187c49a9081,0x758a30f89362,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x3ac5187c49a9091,0x758a30f89372,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x3ac572a30f890c1]
def ns7_32 := numRows 1 0 [(483 * 2^60 + 0x3ac5187c4860450),19301,0x3ac51887cf890e1,0xf19d628c3,19301,0x3ac5187ecf89111,0xeb14621f3,0xeb14623e3,0xeb14da8c3,30813076,30813716,31308484,15461,16661,17365,19301,20197,42056628,86131485107,0xa06eb1461fb2,0x3ac51887cf89121,0x3c6758a30f89131,0x3ac5187c4939181,0x96ceb1461f12,20533,0x3ac5187c49a9191,0x758a30f89392,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x4b6758a30f891e1,20533,0x4b6758a30f89211,0x3ac572a30f89221,0x3ac5187c4a99271,0x758a30f89972,0x51887cf89a32,22849732,15461,19301,0x758a30f89c32,0x96ceb1461ef2,0x758a30fd9f12,0xeb1461ff3,0xf6d4621f3,30815396,38779588,0xeb1462563,80964102307,0xeb14da8c3,30812756,32353172,30814596,30815140,30816116,31308484,15349,17269,18437,19125,19317,19333,19397,19829,19989,20085,20197,39534004,86131485107,0xeb15caa43,0xeb1a52b93,31668932,18933,19301,0xf19d634a3,19301,79421455043,19125,39176692,19301,0x758ae5462112,31668932,19301,0x758e194621f2,31668932,18261,19301,0x758e195ca8c2,37403332,0xf19d63863,19301,76602882755,18437,37766996,19301,0x3ac5187c49a92a1,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x3ac5187c4a69351,0x758a30f89532,0x758a30f89972,0x78ca30f89a32,16661,17365,19301,0x758a30f89a82,0x758a30f89c32,0x758a30f89d92,0x96ceb1461ef2,0x758ae50f9f12,0xeb1462563,0xeb1462723,80964102307,72843929795,17397,17925,19301,19317,19989,32357476,18261,18933,34127284,17365,19301]
def ns7_33 := numRows 1 0 [(570 * 2^60 + 0xc115187c49a8450),18933,0xf19d62b93,19301,0xf19d634a3,16661,17365,19301,79421455043,19125,38781204,38781908,39537140,86139453715,0x78ceb1462112,16661,17365,19301,0x758ae54621f2,31668932,19301,86131485587,0x78ceb1c328c2,16661,17365,19301,76602882755,18437,37404948,37405652,39536468,86138077459,0x3c6758a30f893a1,19301,0x3c6758a30f89461,16661,0x3ac51887cf894d1,0xeb15ca8c3,31668932,16837,19301,0x3ac5187c4d41531,0x758a30f89b32,0x822eb1461f12,17365,0x411758a30f89971,16837,17365,0x41151887cf89a31,17365,69883177155,17365,34126948,16837,17365,34488596,19301,39535572,0x3ac5187c4d99a81,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x3ac572a30f89aa1,0x3ac51887cf89ab1,0x3ac5187c4ec9c31,0x758a30f89e02,0x822eb1461f12,17365,0x411758a30f89d01,0x3ac5187c4f01d91,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x3c6758a30f89dc1,0x3ac51887cf89de1,0x43d758a30f89ea1,0x43d758a30f89eb1,0x4b6822eb1461ef1,39535572,0x411758a30fd9f11,17365,0x87aeb14621d2,0x758a313921f2,71568861379,17189,17381,17397,17925,34127284,17061,17365,37404948,18933,69891142819,17365,79423912643,38781908,86139453715,0x822eb1462462,17365,0x758a31392562,0xeb1462793,69891139779,17365,0x822eb1462632,0x758a313ca722,0xeb15ca8c3,31668932,19301,0x78ceb1462742,0x758ae5462782,0x87aeb1462852,0x87aeb1462862,0x96d045d628a2,39535572,0x822eb14da8c2,17365,72843930499,71568862099,17189,17381,17397,17925,34127284,17061,17365]
def ns7_34 := numRows 1 0 [(570 * 2^60 + 0xc11572a30f88450),18933,69891141235,17365,69891142019,17365,69891142563,17365,69891143539,17365,72843934227,72843934259,69891635907,16805,17365,35568708,34487396,17061,17077,17125,17189,17381,17397,17925,17957,39534628,39534660,39534804,34423060,16837,17125,18437,19125,19317,19333,19397,19797,19829,19989,20005,20197,20293,35570116,19301,39535268,35570404,17397,19301,19317,35373860,19301,42058612,37766100,19125,19317,19333,19397,19829,19989,20197,39535588,39535604,39536132,86134799283,69892684899,37404948,18933,70632652211,19301,39535268,39535572,76605702419,18933,37766996,19301,39176692,19301,0xa07045d629b2,42058708,0x822eb15caa42,17365,0x822eb1a52b92,17365,69891996355,16837,17365,38781204,19301,38781908,19301,86139453715,0x822f19d634a2,16837,17365,34488596,19301,39535572,0x93f045e33ac2,19125,38781380,19125,38781908,19125,79424274707,39176692,19301,80233874387,19301,0xa0727e08bc62,0xa0727e0e4112,86139849203,42060644,0x411758ae5462111,17365,69891996355,16837,17365,34488596,19301,39535572,0x411758e194621f1,17365,69891996355,16837,17365,37404948,19301,37405652]
def ns7_35 := numRows 1 0 [(603 * 2^60 + 0x43d758a310f8450),86138077459,0x411758e195ca8c1,17365,76605340355,37405652,86138077459,0x822f19d63862,16837,17365,34488596,19301,39535572,0x8eb045e33ac2,18437,37405124,18437,37405652,18437,76605702419,37766996,19301,77346816979,19301,0xa071d608bc62,0xa071d60e4112,86138439507,42060644,(326 * 2^60 + 0x1f134641c328470),0xeb1461f13,15125,15797,15813,30812484,30813076,30815396,38779588,0xeb1461f63,0xeb1462113,0xeb1462123,0xeb14621f3,0xeb1c328c3,37403332,0x822eb1461f12,17365,0x3ac5187c49a9071,0x758a310f9f12,0xeb15ca8c3,31668932,19301,(326 * 2^60 + 0x1f134641c328490),0xeb1461f13,15157,15797,15829,30812516,30813076,30815396,38779588,0xeb1c328c3,37403332,0x758a30f890c2,0x758a30f89272,0x758a30f89282,0x758a30f89352,0x822eb1461f12,17365,0x3ac5187c49a9071,0x758a310f9f12,0xeb15ca8c3,31668932,19301,(470 * 2^60 + 0x28c3e241c3284a0),(326 * 2^60 + 0x1f134641c3284b0),0xeb1461f13,15205,15797,15845,30815396,38779588,0xeb1461f83,0xeb1462113,0xeb1462133,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f890e2,0x758a30f89272,0x758a30f89292,0x758a30f89352,0x822eb1461f12,17365,0x3ac5187c49a9071,0x758a310f9f12,0xf19d628c3,19301,(470 * 2^60 + 0x28c3e241c3284c0),(470 * 2^60 + 0x28c3e241c3284d0),(619 * 2^60 + 0xbac5187c4838560),82440498067,(470 * 2^60 + 0x28c3e241c378570),15797,0x3db5187c48387e1,0x3ac5187c4939071,0x758a31089f12,0xf6d5228c3,40254148,40254900,(470 * 2^60 + 0x28c3e249c838580),(470 * 2^60 + 0x28c4227c48385a0),(470 * 2^60 + 0x28c3e249c8385d0),30815396,0x758a31089f12,30815396,82440497347,82440500387,(470 * 2^60 + 0x28c3e249c838620),0xeb1c328c3,0x758a31089f12,82440497347,0x758e19462112,0x998eb1c328c2,(470 * 2^60 + 0x28c3e249c838640),0x758a31089f12,82440497347,0x43d758a30f89271,0x43d758a31089f11,0x9990f5d628c2]
def ns7_36 := numRows 1 0 [(326 * 2^60 + 0x1f134641c378650),0xeb1461f13,15461,15797,30812868,30813076,30815396,38779588,0xeb1462113,0xeb1462143,0xeb14621f3,0xeb1462223,0xeb1c328c3,37403332,0x758a30f89272,0x758a30f892a2,0x758a30f89352,0x758a30f89382,0x822eb1461f12,17365,0x3ac5187c4838701,0x822eb1461f12,0x3ac5187c4838711,76602026179,0x3ac5187c4838731,38779588,0x28c3e26308387e1,0xeed461f13,32353172,32355492,0xf6d462113,0xf6d4621f3,0xf6d462243,0xf6dc328c3,37404084,18661,0x7b6a30f89272,0xeb1462113,0x7b6a30f89352,0x7b6a30f893a2,0x822f6d461f12,17061,17365,0x3ac5188f84807f1,0x758a30f88a92,0x758a30a49072,0x758a31089272,0xeb14623e3,0x758a311f2112,0x758a3122a3e2,82440497347,0x3ac3e249c8388c1,0xeb1089f13,40254148,0x28c3e268c838901,0xeb1461f13,15797,15925,16085,30813076,30813172,30815396,38779588,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f89352,0x822eb1461f12,17365,0x3ac5187c4838911,0xeb14621f3,0x3ac5187c4838921,0x758a30f89352,0x3ac5487c4938a41,30813716,0x28c3e268c838a91,0xeb1461f13,15797,16133,16309,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1462253,0xeb14622d3,0xeb1c328c3,37403332,0x758a30f89272,0x758a30f89352,0x758b85461f12,34126532,17365,0x3ac5187c4838ab1,30813076,0x3ac5187c4838ac1,0x758a30f89352,0x3ac51849c838ad1,82440497347,0x3ac5187c4660ba1,0x758a31089f12,82440497347,0x758c49462112,0x3ac518844f88bb1,0x28c3e268c680c21,0xeb1461f13,0x518844f89a32,40249540,0x758a31089f12,82440497347,0x3ac5187c4838cc1,0x28c3e268c838d01,0xeb1461f13,0x3db5187c4938d81,16661,0x28c3e268c838e11,0xeb1461f13,30813076,30813460,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1462313,0xeb1462353,0xeb1c328c3,37403332]
def ns7_37 := numRows 1 0 [(470 * 2^60 + 0x28c3e24d4708650),0x87aeb1461f12,0x3ac5187c4838e21,0x3ac5187c4838ea1,0x758a30f89352,0x3ac5187c4938f01,30815396,0x3ac5187c4838f21,76602026179,0x3ac5187c4838f31,30815396,0x3ac5187c4838fb1,38779588,0x3ac5187c4838fd1,0xeb1c328c3,0x3ac5187c4838fe1,0xeb1c328c3,0x3ac5187c4909051,0x758a31089f12,82440497347,0x3ac5187c4939061,0x998a30f89a32,0x998eb1461f02,0x758a31089f12,82440464579,40254148,19669,19685,40254900,82440498067,82440500387,82448464579,0x998eb1462112,0x998eb14621f2,0x998eb1c328c2,82447088323,0x3ac5187c4909071,0x758a30f89262,0xeb1c328c3,0x758a30ad1272,0xeb14615b3,0xa30d19623,30812356,0xeb0f897b3,0x7c4d197d3,30809876,0xae4f89a33,13477,18933,21373428,29567172,18261,0xa30f89a43,0xeb1461ef3,0xeb1461f03,0xeb1451f13,30779588,15045,15077,15125,15157,15205,15285,15349,15525,15925,15957,16133,16261,17733,30812388,30812420,30812484,30812516,30812596,30812756,30812868,30813172,30813204,30813460,30813492,30814244,30815140,30815428,32881348,19125,38781204,38782804,0xeb1461f33,0xeb1461f63,0xeb1461f83,0xeb1461fb3,0xeb1461ff3,0xeb1462033,0xf6d462113,0xeb1462143,0xeb15ca1f3,30815396,38779588,0xeb1462253,0xeb14622a3,0xeb1462313,0xeb1462333,0xeb17ca8c3,30816116,30816372,30816388,33438404,18437,37404084,37404948,37405348,38782804,0xeb1c32b93,37403332,0xeb1c334a3,37403332,79420602467,79427189443,86139455315,0x758a30f89282,0x758a30f89292,0x758a30f89382,0x758a91089442,30814500,0x5187c4d19492,0xeb1461f13,15797]
def ns7_38 := numRows 1 0 [(554 * 2^60 + 0x28c3e2524838650),17909,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb18928c3,30816356,37403332,0x758a30f894b2,30813076,0x758a30f894c2,0xeb14621f3,0x758a30b615a2,82440497347,0x51868cb81622,30812356,82431056435,82440497347,0x758a30f896c2,0x5187c4d19702,0xeb1461f13,0x758844f897b2,30811220,0x4227c4d197d2,19653,0xeb1089f13,40254148,0x758a30f897f2,0x5187c4d218c2,0xa91461f13,19653,0x5187c4de9a32,82431057667,0xae5089f13,13477,18933,21374036,21374228,29206724,17189,19669,19685,40250260,40252580,40258036,0xa91462113,12581,14437,19653,82431058419,82439252163,40257364,0x518844f89a42,32352452,19653,0x758a30f89b02,0x7b6a31089b42,18261,0x758a30f89bd2,30813076,30814244,30815396,38779588,0xeb14621f3,0xeb1c328c3,0x758a30f89be2,0x758a30f89c62,0xeb14621f3,0x758a31089cc2,30815396,0x758a30f89ce2,0x758a30f89cf2,30815396,0x758a30f89d62,0x758a30f89dd2,0x758a30f89e52,38779588,0x758a30f89e72,0x758a30f89e82,0x758a31059ef2,82440497347,0x758a31089f02,82440464579,40254148,19669,19685,40254900,82440498067,82440500387,82448464579,0x758a31059f12,0xeb1462103,0xeb1452113,30779588,15045,15061,15125,15157,15205,15285,15365,15525,15925,15941,16133,17733,17861,30812372,30812420,30812484,30812516,30812596,30812788,30812868,30813172,30813188,30813460,30814244,30814276,30815140,30815428,32881348,19125,38781204,38782804,0xeb1462123]
def ns7_39 := numRows 1 0 [(470 * 2^60 + 0x28c4267c4838650),0xeb1462223,0xeb14622d3,0xeb1462353,0xeb1462453,30813076,30815396,38779588,0xf6d5224d3,0xeb1462513,15797,18933,30813076,30815396,0xeb1462523,0xeb1462593,30813076,0xeb1462603,0xeb14626b3,0xeb1462773,0xeb14627f3,84319545459,82440497315,0xf295228c3,32353236,30813892,30814180,32355316,30815780,30815876,30816180,30816468,30816676,32357044,19653,19669,19685,19733,34290372,17189,17477,17637,18341,18837,19237,19605,19621,19637,19653,19669,19685,19701,40254164,40254180,40254228,40254260,40254308,40254388,40254628,39271860,19653,19829,20101,40255028,40255236,40256836,82440497363,82440497379,82440497411,82440497475,82440497507,82440497587,0xf6d5caa43,32353812,32354596,32355492,82440497859,82440497923,0xf6d5eab93,30816180,40254132,35207876,19669,19685,40254900,82440498163,82440498451,82440499235,82440500131,0xeb1bdb4a3,40254132,35207876,19669,19685,40254900,82440500419,79420602291,82448431795,82442566339,38781732,40258020,40290804,19685,40258228,82448466195,82448467795,0x998eb1461f22,0x998eb1461f32,0x758a31089f62,0xeb1462123,82440497347,0x758a31089f82,0xeb1462133,82440497347,0x998eb1461fb2,0x758a3108a032,0xeb15228c3,40254148,0x758a310a2112,0xeb1462253,0xeb1462313,0xeb1462513,0xf6d5228c3,30814100,30814756,30815220,30816356,30816372]
def ns7_40 := numRows 1 0 [(470 * 2^60 + 0x397518844838650),40254132,40254148,19685,20101,40254900,0xeb15caa43,30813716,30815396,38779588,0xeb1892b93,30816356,40254148,0xeb1892e13,0xeb1a53123,38779588,0xeb1c334a3,40254148,79420602467,82448464579,0x758a31112142,82440497347,0x998eb1462182,0x998eb1462192,0x998eb14621e2,0x758a3128a1f2,0xf6d5228c3,40254132,35207876,19669,19685,40254900,82440498067,82440500387,82448464579,0x758a91462242,40254148,0x758a3116a252,82440497347,0x758a311aa312,82440497347,0x758c49462452,30816356,0x758be5462512,30814180,30816356,37403332,0x8eaeb14627f2,0x758ded5228c2,32356452,38222532,37404084,18661,0xeb17f2f93,40254148,0xeb1bdb123,82440501107,0xeb1c337b3,30816372,40254148,19685,82440468579,35207876,19669,19685,40254900,82440501363,82440501379,82447022771,40257364,82443123395,37405476,40257316,40257332,40257348,40290132,19685,40257540,40257764,82447089075,40257764,82447089939,82448467795,0x998eb1c32b92,82447088323,0x998eb1c334a2,82447088323,0x99927dd63862,0x99927e3abac2,0xa073324fc752,0x4cc758a30f89081,0x3ac518844f89091,82440497347,0x3ac5187c49390c1,0x758a30f89282,0x758a31089f12,82440497347,0x3ac5187c49390e1,0x758a30f89292,0x758a31089f12,82440497347,0x3ac518844f89111,82440497347,0x3ac518844f89151,0x3ac5187c4939191,0x758a31089f12,0xeb15228c3,40254148,0x3ac5187c4951271,0x758a30f89492,0x758b854615a2,0x548a30f89a32,11797,17365,19653,0x758a30f89a82,0x758a30f89bd2,0x758a30f89d92,0x998eb1461f02,0x7b6a31089f12,0xeb1462513,0xeb1462723,0xf6d5228c3,30814916,30815220,40254132,35568324,17381]
def ns7_41 := numRows 1 0 [(549 * 2^60 + 0xbac5187c4938650),19653,19669,20101,40254900,0xeb15caa43,30814500,30815396,38779588,0xeb170ab93,35568324,19653,0xeb1892e13,30815396,38779588,72843932835,19653,79425354435,40258036,0x758a91462112,32357060,19653,42057140,0x758a914621f2,30813716,35568324,19653,0x758e195228c2,37403332,0xeb1c32e13,37403332,72843933795,19653,76606782147,40257364,0x3ac5187c49c12a1,0x758a31089f12,82440497347,0x4cc758a30f892e1,0x4cc758a30f892f1,0x4cc758a30f89341,0x3ac5187c4a49351,0x518844f89a32,40249540,0x758a30f89bd2,0x998eb1461f02,0x758ae5089f12,30815396,38779588,0xeb1462513,0xf6d5228c3,30816180,40254132,40286916,19685,40254900,82440498067,82440500387,82448464579,0x758a91462112,30814500,30816356,40254148,0x998eb14621f2,0x998eb1c328c2,82447088323,0x3ac548a30f893a1,40254148,0x3ac5187c4d41491,0x758a30f89b02,0x822eb1461f12,17365,0x3ac518844f894d1,82440497347,0x411518844f89a31,17365,82443806915,40256468,0x3ac5187c4d81a81,0x758a31089f12,82440497347,0x3ac518844f89ad1,0x3ac5187c4ec9bd1,0x758a30f89dd2,0x822eb1461f12,17365,0x411758a30f89ce1,0x3ac5187c4ee9d91,0x758a31089f12,82440497347,0x3ac518844f89db1,0x43d758a30f89e71,0x43d758a30f89e81,0x4cc822eb1461f01,40256468,0x43d758a31081f11,0x758a31392112,70629337283,17125,17381,17397,17925,34127284,37404948,18661,18933,69891140499,17365,69891142819,17365,79423912643,38781908,86139453715,0x758b85462452,35568324,0x758a31392512,0xeb1462773,69891139779,17365,0x822eb1462602,0x758a313ba722,82440497347,0x854eb15228c2,17189,34127284,17061,17365,72105733651]
def ns7_42 := numRows 1 0 [(520 * 2^60 + 0xbac6f6a30f88650),17365,82443745971,40255764,40256468,82443713219,40255732,40255748,40288532,19685,40255940,40256164,40256228,35570468,17381,19653,19669,40289236,19685,40256484,40256500,40257028,82443812275,40256164,40256468,82447089939,40258036,0x999045d62b92,40256468,0x999045d634a2,40256468,0x99927e08bac2,82448466899,0xa073324fc112,0x411758a91462111,17365,69891141923,17365,69891143779,17365,82443811523,40256468,0x4cc822eb14621f1,40256468,0x4cc822eb1c328c1,40256468,0x9991d608bac2,82447090643,0xa073323ac112,(470 * 2^60 + 0x28c3e249c838660),0x758a31089f12,82440497347,(470 * 2^60 + 0x28c3e249c838670),0x758a31089f12,82440497347,(470 * 2^60 + 0x28c3e249c838690),0x758a31089f12,82440497347,(470 * 2^60 + 0x28c3e24d48386f0),0x758a310f9f12,0xeb15ca8c3,39533252,(470 * 2^60 + 0x28c3e249c838780),0x758a31089f12,82440497347,(470 * 2^60 + 0x2b93e249c8387e0),0x7b6a30f89352,0x758ae5089f12,0xf6d4621f3,0xf6d5ca8c3,39534004,0xf6dd62b93,19653,42057140,(470 * 2^60 + 0x28c3e249c8388a0),(470 * 2^60 + 0x28c4227c48388b0),(470 * 2^60 + 0x28c3e241c4a8900),0x3ac5187c49a9071,0x758a310f9f12,0xeb15ca8c3,31668932,19301,(470 * 2^60 + 0x28c43e7c4838910),(470 * 2^60 + 0x28c3e24d4838920),(470 * 2^60 + 0x28c3e249c838950),0x758a31089f12,82440497347,(470 * 2^60 + 0x28c4227c4838960),(470 * 2^60 + 0x28c3e249c838970),(470 * 2^60 + 0x28c3e241c598a90),0x3ac5187c49a9071,0x758a310f9f12,0xeb15ca8c3,31668932,19301,(470 * 2^60 + 0x28c3e249c838aa0),(470 * 2^60 + 0x2b95187c4838ab0),(470 * 2^60 + 0x28c3e24d4838ac0),(470 * 2^60 + 0x28c3e249c838b30),0x758a31089f12,82440497347,(470 * 2^60 + 0x28c3e249c838b60),(470 * 2^60 + 0x28c3e249c838de0),(470 * 2^60 + 0x28c3e241c738e10),0x3ac5187c49a9071,0x758a310f9f12,0xeb15ca8c3,31668932,19301,(483 * 2^60 + 0x3ac5187c4838e20),(470 * 2^60 + 0x28c3e249c838e70),0x758a31089f12,82440497347,(470 * 2^60 + 0x28c3e249c838e90),(470 * 2^60 + 0x28c3e24d4838ea0),(603 * 2^60 + 0x3ac5187c4909050),0x4b6758a31089f11,0x9992d9d628c2,(614 * 2^60 + 0x3ac5187c49a1060),0x4cc758a310f9f11,0x998eb15ca8c2,82441353923,40258404,40619204,(470 * 2^60 + 0x28c3e249c889070),0x758a31089f12,82440497347,0x3ac518844f89151]
def ns7_43 := numRows 1 0 [(470 * 2^60 + 0x28c3e249c8c1070),0x4b6758a30f89211,0x28c3e268c9a9271,0xeb1a51f13,38779588,0xeb1c328c3,37403332,0x758a30f89532,0x758a30f89972,0x51887cf89a32,22849732,15461,19301,0x758a30f89c32,0x96ceb1461ef2,0x758a30fd9f12,0xeb1461ff3,0xeb1a521f3,38779588,0xeb1462463,0xeb1462563,80964102307,0xeb14da8c3,30812756,30813812,30814596,30815140,30816116,31308484,15349,16837,17125,17269,18437,19125,19317,19333,19397,19829,19989,20085,20197,86131485107,0xeb15caa43,0xeb1a52b93,31668932,18933,19301,0xf19d634a3,19301,79421455043,19125,39176692,19301,0x758e194621f2,31668932,18261,19301,0x758e195ca8c2,37403332,0xf19d63863,19301,76602882755,18437,37766996,19301,0x4cc758a30f89341,0x3ac5187c4a49351,0x518844f89a32,40249540,0x758a30f89bd2,0x998eb1461f02,0x758d29089f12,38779588,0xeb1462453,0xeb1462513,0xf6d5228c3,30816180,40254132,35207876,19669,19685,40254900,82440500387,82448464579,0x758a91462112,30814500,30816356,40254148,0x998eb1c328c2,82447088323,0x3ac5187c4a99491,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x3ac518844f894a1,0x3ac572a30f894b1,0x3ac51887cf894c1,0x3ac518844f89531,82440497347,0x3ac518844f89561,0x3ac518844f89971,82440497347,0x28c43e844f89a31,22849732,15461,19301,82431058419,82432534723,40254564,40258404,40619204,0x3ac518844f89ba1,0x3ac5187c4e19bd1,0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x3c6758a30f89be1,0x3ac518844f89c31,82440497347,0x3ac518844f89c51,0x3ac51887cf89c61,0x4b6758a31059ef1,0x9992d9d628c2,0x4cc758a310f1f01,0x998eb15ca8c2]
def ns7_44 := numRows 1 0 [(614 * 2^60 + 0x3c6758a30f81070),40258404,40619204,0x3ac518844fd9f11,82440497347,0x758a3108a022,0x96ceb14620b2,0x758d290fa112,38779588,0xeb1462463,0xeb1462563,80964102307,0xeb14da8c3,30812788,30813812,30814596,30815140,30816116,30816260,31308484,15365,16837,17125,18437,19125,19317,19333,19397,19829,19989,20069,20197,86131485107,0xeb15caa43,0xeb1a52b93,31668932,18933,19301,0xf19d634a3,19301,79421455043,19125,39176692,19301,0x998eb14621e2,0x758a3122a1f2,0xeb1462513,0xf6d5228c3,30816180,40254132,35207876,19669,19685,40254900,82440500387,82448464579,0x758a31232452,0xeb15ca8c3,31668932,19301,0x998eb1462462,0x758a312b2512,0xeb15ca8c3,31668932,19301,0x78ceb1462522,0x998eb1462562,0x758ae5462592,0x998eb15ca872,0x9992d9d628a2,0x998eb14da8c2,0xf6d5caa43,40614596,39534004,82440497843,0xf6d5eab93,30816180,40254132,35207876,19669,19685,40254900,82440498803,82440499587,82440500131,82440501107,0xeb1c037b3,31668932,19301,82441321139,40258404,40619204,82440993475,40254548,35208292,19669,19685,40615348,40255940,40256228,35373860,19301,40257540,40258228,40291172,19685,40258420,40258436,40258500,40619204,19845,19861,19909,19989,20197,20405,40619220,19845,40619236,19861,40619284,41176436,82449218995,40619204,42061172,0xa07331d629b2,0x7b6eb15caa42,19653]
def ns7_45 := numRows 1 0 [(641 * 2^60 + 0xbdb572a90f89070),0x998eb1a52b92,82441353923,40258036,40258404,0x998f19d634a2,40258404,40619204,0x99927de33ac2,40258228,82448861683,40258404,40619204,0x3ac5188f90fa111,0xeb18928c3,30816356,37403332,0x758ae55228c2,31668932,19301,0xeb1892b93,30816356,40254148,0xeb18c3123,31668932,19301,0xf19d63863,19301,82441353923,40258404,40619204,0xa06eb15caa42,0x4cc758e194621f1,82441353923,40257364,40258404,0x4cc758e195ca8c1,82447088323,0x998f19d63862,40258404,40619204,0x9991d5e33ac2,40257540,82447451987,40258404,40619204,(470 * 2^60 + 0x28c47c7c49a9270),0xeb170a8c3,34126532,17365,0x3ac548a310f9f11,30813716,35568324,19653,0x758ae55228c2,31668932,19301,0xeb170ab93,35568324,19653,0xeb173ae13,31668932,19301,72844786371,19653,39535572,40258404,40619204,0xa06eb15caa42,(483 * 2^60 + 0x3ac518844f89350),16661,17365,19301,0x998f19d628c2,40255764,40256468,40258404,(520 * 2^60 + 0xbac51887d089f10),17365,0x822eb15ca8c2,17365,69891996355,16837,17365,34488596,19301,39535572,0x4cc822eb14621f1,40256468,0x4cc822eb15ca8c1,40256468,0x999045e33ac2,40255940,40256468,82444173587,40258404,40619204,82449220563,40619204,(962886 * 2^60 + 0x1f120e0e4028010),0x49f8ea41c328452,79423905556,76605335748,0x776a30f89073,30812597,0x49f7b67c4838652,0x3db78ca30f89072,(591 * 2^60 + 0xc113e2194228061),76605335748,0x4117b6a30f88652,(591 * 2^60 + 0xc7520e194228071),76605335748,0x4757b6a30838652,(470 * 2^60 + 0x28c3e241c228091),(326 * 2^60 + 0x21134641c228161),0xa30f89a44,0xead461f14,0x5187c4d19273,0x4cc7b6a30f89072,0x758a91462113,40254149,0x3ac548a30f89272,40254149,(470 * 2^60 + 0x2a4518844838241),0x3ac548a30f89272,(326 * 2^60 + 0x1f134841c228291),(470 * 2^60 + 0x34a3e241c228331),(326 * 2^60 + 0x1f134641c228391)]
def ns7_46 := numRows 1 0 [(962898 * 2^60 + 0x28c3e241c1c8010),40254149,(326 * 2^60 + 0x1f134841c3283e1),(326 * 2^60 + 0x1f1348308328451),0x756a30f89063,0x518690b11073,0x7c4d217d4,0xa30f89a44,37398725,0xead461f04,0xead461f14,30780309,32355237,38746805,38746821,76467775684,18262,37305029,18230,0x822a30f89a43,0x81eead461f13,16662,34028229,16630,0x8eb0455228c3,82447089940,0x3ac6747c48387e2,0x4d7758a30f89062,0x2b95187c4d21072,0x9aeeb1461f03,0x756ae5461f13,32355237,30815413,30816261,31636149,19830,31636165,15702,17270,19782,19830,20406,40615349,0xeb15229b4,32357061,19654,0xf6dd62b24,80427232148,80965645476,0x758a6d462113,31308485,19830,0x9af1d5d628c3,0x3ac536a30f89272,31308485,19830,0x4d7822eb1461f12,(614 * 2^60 + 0x3db5187c4838571),(614 * 2^60 + 0x3db5187c4830651),0x3db5187c4d21072,0x998f6d461f03,0x7b6cfd461f13,32357045,39271861,19654,19830,20102,82442038164,0x998f6d462113,0x8eaf6d5228c3,82447089076,40257765,0x4cc7b6a30f89272,0x998eb1462113,0x4117b6a91461f12,82443812276,40256165,(614 * 2^60 + 0x3db572a30f89071),83180239556,83188137396,42061173,(667896 * 2^60 + 0x9a420e194228020),0xead461f14,0x4d7758a30f89072,(614 * 2^60 + 0x3db5187c4838651),(667896 * 2^60 + 0x9a420e194228030),0xead461f14,0x4d7758a30f89072,(614 * 2^60 + 0x3db5187c4838651),(962886 * 2^60 + 0x1f120e0a80b0050),0x28c3e268c838452,0xeed461f14,30812421,30812597,38779589,0xeb1461f34,0xeb1461fb4,0xeb1462114,76602026180,0x758a30f89093,0x758a30f89113,0x758a30f89273,0x822eb1461f13,0x3ac5187c4939072,0x758a31089f13,0xf6dd628c4,(470 * 2^60 + 0x28c3e241c2281a1),(470 * 2^60 + 0x28c3e241c228201),(470 * 2^60 + 0x28c3e241c228211),(470 * 2^60 + 0x28c3e241c228241),(326 * 2^60 + 0x1f134641c228291),0xeb1461f14,(470 * 2^60 + 0x28c3e241c228391),0x3ac5187c4838652,30813077,0x3ac572a30f89072,42056389,(326 * 2^60 + 0x1f134641c3283e1),0xeb1461f14,(470 * 2^60 + 0x28c3e241c328421),(470 * 2^60 + 0x28c3e241c328441),(470 * 2^60 + 0x28c3e241c2b8451),0x3ac5187c48385d2,0x3ac5187c4838622,0x3ac5187c4838642,0x3ac5188f83f8652,0x758a30f88ba3,0x5187c4d18c23]
def ns7_47 := numRows 1 0 [(962886 * 2^60 + 0x1f1184194228050),0x758a30f89053,0x758a30f89063,0x758a30ad1073,0xa30d19624,30812357,0x7c4d197d4,30809877,0xa30f89a34,10502,18934,21372725,37398725,0xa30f89a44,0xeb1461ef4,0xeb1461f04,0xeb1451f14,30779589,15046,15286,15526,15926,16134,17734,30812421,30812597,30812869,30813125,30813173,30813461,30814245,38779589,19126,38780341,38781205,38782805,0xeb1461f34,30812421,30813077,38779589,0xeb1461fb4,0xeb1462034,0xeb1462144,0xeb15ca1f4,0xeb1462254,0xeb1462314,0xeb17ca8c4,37403333,37404949,38782805,76602026244,76602026900,79427189444,86139455316,0x5187c4d19093,0xeb1461f14,30812421,30813077,38779589,0xeb1461f34,76602026180,0x758a30f89113,0x758a30f89193,0x758a30f892a3,0x758ae4f89353,0xeb14621f4,0x822a30f89a33,0x758a30f89a83,0x758a30f89d93,0x758a31391f13,69891139780,37404949,18934,69891139844,69891140500,79423912644,86139453716,0x822eb1461f33,0x8eb045d628c3,86138077460,0x28c3e268c838692,0xeb1461f14,30812421,30813077,30813125,38779589,0xeb1461f34,76602026180,0x758a30f89093,0x822eb1461f13,0x3ac5187c4838782,0x3ac5727c48387e2,0x3ac5187c4838952,0x3ac5187c4838b32,0x3ac5187c4838e72,0x3ac5187c4a99072,0x572a30f89a33,15462,0x758a30f89c33,0x758a312b1f13,0xeb14da8c4,30813125,31308485,15462,19126,19830,20198,42056629,32357477,0xeb15ca904,30813125,31668933,86131485108,0xeb15caa44,0xeb1a52b94,31668933,18934,19302,79421455044,19126,39176693,0x758ae5461f33,31668933,0x8eaeb15ca8c3,76602882756,0x3ac572a30f89092,31668933,0x411758ae5461f12]
def ns7_48 := numRows 1 0 [(1066467 * 2^60 + 0x3ac5187c4228050),(493 * 2^60 + 0xbac5187c4838571),(470 * 2^60 + 0x28c3e241c378651),0x3ac5187c4838902,0x3ac5187c4838a92,0x3ac5187c4838e12,0x3ac5187c4a49072,0x7b6a30f89a33,0x758a30f89bd3,0x758a31289f13,0xf6de328c4,38780341,19654,0xf6dd62904,0xf6dd62b94,79422143172,86139452852,0x7b6eb1461f33,0x8eaf6dd628c3,0x3db758a30f89092,0x4117b6eb1461f12,(493 * 2^60 + 0xbac5187c4838691),(493 * 2^60 + 0xbac572a30f89071),0xf6de33ac4,86133029988,(962886 * 2^60 + 0x1f120e1140b0060),0x822eb1461f13,(326 * 2^60 + 0x1f134641c328451),0xeb1461f14,15062,30812437,30813077,38779589,38781205,0xeb1461f44,0xeb1462114,76602026180,37404949,0x758a30f89093,0x758a30f89353,0x822a30f89a33,0x822eb1461f13,16838,34126549,34127285,37404949,18934,69891139860,69891140500,79423912644,86139453716,0x822eb1461f43,0x822eb1462113,0x8eb045d628c3,86138077460,0x3ac5187c48386a2,0x822eb1461f13,0x3ac5187c49a9072,0x758ae5461f13,31668933,16838,0x411758a30f89352,0x411758ae5461f12,69891996356,34488597,(493 * 2^60 + 0xbac5187c4838651),34127285,0x4117b6eb1461f12,86134799796,(962886 * 2^60 + 0x1f120e1140b0070),76602026180,(326 * 2^60 + 0x1f134641c328451),37398725,0xeb1461f14,15078,30812453,30813077,38779589,38782805,0xeb1461f34,0xeb14621f4,76602026180,18438,37403365,37404085,37404949,38782805,76602026276,76602026900,79427189444,86139455316,0x758a30f890a3,76602026180,0x758a30f89273,76602026180,0x822eb1461f13,37404949,0x8eb045d628c3,86138077460,0x3ac5187c48386b2,76602026180,0x3ac51887cf89072,0xeb15ca8c4,31668933,18438,0x8eaeb14621f3,0x8eaeb15ca8c3,76602882756,37766997,(493 * 2^60 + 0xbac5187c4838651),37404085,0x8eaf6dd628c3,86138076596,(962886 * 2^60 + 0x1f120e194228080),76602026180,0x822eb1461f13,(962886 * 2^60 + 0x1f120e194228090),30813077,30815141,0x3ac572a30f89072,30815141,42056389,(667896 * 2^60 + 0x9a420e1942280a0),0xead461f14,0x5187c4d19273,0x4d7758a30f89072,(614 * 2^60 + 0x3db5187c4838651),0x3ac548a30f89272]
def ns7_49 := numRows 1 0 [(1257942 * 2^60 + 0x28c3e249c3280a0),(962886 * 2^60 + 0x1f120e1942280c0),(667912 * 2^60 + 0x9a320e1942280d0),0xa30f89a44,0xead461f14,0x4d7758a30f89072,(614 * 2^60 + 0x3db5187c4838651),0x758a91462113,40254149,(962886 * 2^60 + 0x1f120e1942280f0),(667896 * 2^60 + 0x9a420e194228110),0xead461f14,0x4d7758a30f89072,(614 * 2^60 + 0x3db5187c4838651),(962886 * 2^60 + 0x1f120e194228120),(667896 * 2^60 + 0x9a320e114150160),0x3ac548a30f89072,40254149,(326 * 2^60 + 0x1f134641c2283e1),(326 * 2^60 + 0x21134641c328451),0xa30f89a44,0xead461f14,0x5187c4d19273,0x3ac5187c4938da2,0x4cc758a30f89062,0x28c3e268c939072,0x7b6a30f898c3,0x5187c4d21a33,0xa31089f14,32352453,19654,0xeb1462114,20534,0x758a30f89a43,20534,0x758a31089b63,0x998eb1461f03,0x758a41461f13,30812741,15286,30813781,30814565,30815221,30816181,30816949,19654,20534,31800005,15798,17190,19654,19670,19686,19830,20102,20486,40254389,34127285,18262,19654,0xeb15229b4,32357061,19654,82440500388,79422143172,0x758a91461fb3,32357061,19654,0x758a6d462113,30812741,30813077,30813717,30814501,30814565,30815397,30816181,31308485,15798,16662,18262,18934,19654,0x8eaeb15228c3,76603570884,18662,38225749,19654,0x3ac548a30f89112,32357061,19654,0x3ac5187c4d19272,20534,0x758a6d461f13,30812741,30813077,30813717,30813781,30814501,30815397,31308485,15798,16662,17190,18262,18934,19654,0x411758a91461f12,69892684484,17062,34947349,19654,(614 * 2^60 + 0x3db5187c4838651),0x758a91462113,40254149,0x3ac548a30f89272,40254149,(470 * 2^60 + 0x2a45187c4939071),30813781,35207877,19654,0x3ac548a31089f12,30814565,30816181,40254149,0x7b6eb15228c3,82442042052,86140927412,0x503758a91462112]
def ns7_50 := numRows 1 0 [(1314406 * 2^60 + 0x3ac518844838160),(641 * 2^60 + 0xbac548a30f89271),86140926660,(667896 * 2^60 + 0x9a320e1942281a0),0x3ac5187c4d19072,0x758ae5461f13,31308485,19302,(493 * 2^60 + 0xbc6758a30f89071),(667896 * 2^60 + 0x9a320e1942281f0),0x4b6758a30f89072,80964105380,(493 * 2^60 + 0xbac5187c4838651),(667896 * 2^60 + 0x9a324e41c228200),0x758a91461f13,30813781,32357061,17190,19654,0x3ac548a30f89272,30813717,32357061,19654,(470 * 2^60 + 0x2a45187c4939071),(667912 * 2^60 + 0x9f134641c228210),0x758a91461f13,30814565,30816181,32357061,19654,0x758a91462113,30814501,32357061,19654,(470 * 2^60 + 0x2a4518844f89071),(962898 * 2^60 + 0x28c3e241c228240),30813781,30814565,30815221,32357061,19654,0xeb15229b4,0x758a91462113,0x8eaeb15228c3,0x3ac548a30f89272,0x411758a91461f12,(470 * 2^60 + 0x2a4518844838651),0x3ac548a30f89272,(470 * 2^60 + 0x2a45187c4939071),0x3ac548a31089f12,0x7b6eb15228c3,0x503758a91462112,(641 * 2^60 + 0xbac548a30f89271),(962898 * 2^60 + 0x28c3e241c228250),30813781,(962898 * 2^60 + 0x28c3e241c228270),30814565,(667896 * 2^60 + 0x9a320e1141f0290),(326 * 2^60 + 0x1f134641c270451),0x28c3e2690838652,0x28c3e268c939072,0x5187c4d21a33,0xa31089f14,32352453,19654,0x758a30f89a43,20534,0x758a91461f13,32357061,19654,(667896 * 2^60 + 0x9a420e1942282a0),0xead461f14,0x3bb758a30f89072,19830,(614 * 2^60 + 0x3db5187c4838651),(667896 * 2^60 + 0x9a320e1942282e0),0xeb1a51f14,79427184836,79427189444,0x93f045461f13,79423912644,(591 * 2^60 + 0xbdb7587c4838651),(667896 * 2^60 + 0x9a320e194228330),0xeb1a51f14,0x3ac572a30f89072,30815397,31668933,19654,19830,80964105380,20534,(493 * 2^60 + 0xbac5187c4838651),(619 * 2^60 + 0xccc758a30f89071),(667896 * 2^60 + 0x9a320e194228390),0xeb19d1f14,0x2b95187c4d19072,15046,20534,0x758a6d461f13,30812741,30813077,15702,30813141,30813717,30813813,30814501,30814597,30815141,30815397,32160453,15798,16662,18262,18934,19654,19782,0xeb15ca9b4,0xeb15caa44,0xeb1a52b94,38779589,0x758ae54620c3,0x758ae5462113,0x8eaeb15ca8c3,0x3ac572a30f89222,0x3ac572a30f89272,0x411758ae5461f12,(470 * 2^60 + 0x2a45187c4838651),30813141]
def ns7_51 := numRows 1 0 [(1257942 * 2^60 + 0x28c3e241c328390),0xeb15caa44,0xeb15eab94,40254149,(470 * 2^60 + 0x2b95187c48387e1),(470 * 2^60 + 0x2b95187c4939071),0x3ac572a31089f12,0x758ae55228c3,42056389,0xeb15eab94,40254149,86140926660,(962908 * 2^60 + 0xa8c3e241c2283a0),(962908 * 2^60 + 0xa8c3e241c2283c0),(667896 * 2^60 + 0x9a31841942283e0),0x51868cb11073,0x7c4d197d4,0xa30f89a34,18934,21373157,21373205,37398725,0xa30f89a44,0x5187c4d19243,0x5187c4d19273,0x822a30f89a33,0x2b95187c4d19072,15462,(326 * 2^60 + 0x1f134641c3f0651),0x28c3e268c939072,0x5187c4d21a33,0xa31089f14,0x758a30f89a43,20534,0x758a91461f13,40254149,20486,(962908 * 2^60 + 0xa8c3e241c2283f0),(667896 * 2^60 + 0x9a320e194228420),(470 * 2^60 + 0x2a15187c4838651),30812741,32258757,19654,19686,(667896 * 2^60 + 0x9a320e194228440),(470 * 2^60 + 0x2a35187c4838651),30812741,32324293,19654,19670,(667896 * 2^60 + 0x9a320e194238450),(326 * 2^60 + 0x1f134641c328491),(326 * 2^60 + 0x1f134641c3284b1),(326 * 2^60 + 0x1f134641c3284e1),(326 * 2^60 + 0x1f134841c3284f1),0xead461f14,0x4d7758a30f89072,(326 * 2^60 + 0x1f134641c328501),(469 * 2^60 + 0xa8c3e241c328561),0x4d7758a30f89072,82440498068,(493 * 2^60 + 0xa8c3e2630838571),0x7b6a30f89a33,0x758a91461f13,32357061,19654,34127285,18262,19654,0xf6dd62b24,79422143172,0x7b6eb1462113,0x7b6eb14621b3,0x8eaf6dd628c3,18662,0x3db758a30f89272,0x3db758a30f89312,0x4117b6eb1461f12,17062,(493 * 2^60 + 0xbac5187c4838581),0x42a7b6eb1461f12,(493 * 2^60 + 0xbac5187c48385a1),0x91cf6dd628c3,(470 * 2^60 + 0x2a45187c48385d1),32357061,19654,82440500388,(470 * 2^60 + 0x2a45187c48385f1),32357061,(470 * 2^60 + 0x2a45187c4838621),32357061,19654,(470 * 2^60 + 0x2a45187c4838641),32357061,19654,(326 * 2^60 + 0x1f134641c348651),0x28c3e268c8386f2,0x28c3e268c6107e2,0x51868cb11073,0x7c4d197d4,0xa30f898c4,0xa31089a34,37398725,0xa30f89a44,0xead461f14,30815141,79427184836,0x5187c4d19273,0x5187c4d19353,0x5187c4d193a3,0x822a30f89a33,0x93f045461f13,0x28c3e26908387f2,0xead461f14,0x758a914623e3,32357061,19654,0x28c3e268c838902,0x28c3e26908389b2,0xead461f14,0x3db5187c4838a02,0x28c3e268c838a92,0x3db5187c4838ad2,0xeb1462114,78279747780,37404085,0x3ac5187c4838af2,76602026180]
def ns7_52 := numRows 1 0 [(962898 * 2^60 + 0x28c3e22e8328450),30814565,32357061,19654,0x758c49462113,0x3ac548a30f88bb2,30814565,0x3db5187c4c60c12,0x7b6eb1461f13,0x28c3e268c680c22,0x5187c4d21073,0x5187c4d21a33,0xa31089f14,32352453,19654,0x758a30f89a43,20534,0x758a91461f13,32357061,19654,0x3ac624a30f88cc2,0x28c3e268c838d02,0x28c3e2690838d82,0xead461f14,0x28c3e268c838da2,0x28c3e268c838e12,0x4ae758a30f89042,0x3ac548a30f89052,32357061,19654,0x3ab5187c4839062,0x998a30f89a33,0x998eb1461f03,0x758a91461f13,30816949,19654,20534,32357061,19654,19670,19686,19830,20102,40254901,82440498068,82440500388,0x998eb1462113,0x9991d5d628c3,0x28c3e268c849072,0x51868cb11273,0x7c4d197d4,0xa31089a34,37398725,0xa30f89a44,0xead461f14,30815141,79427184836,79427189444,0x5187c4d21353,0xead461f14,0x5187c4d193a3,0x5187c4d213b3,0xead461f14,0x7b6a30f89403,0x5187c4d19493,0x7b6a30f894d3,0x758a30f894f3,0x758a914615a3,30813781,32357061,19654,0x758a914615b3,30813781,0x7b6a30c61613,0xf6dd628c4,0x51868cb81623,0xa30d21a34,32352453,19654,0xa30f89a44,30812357,20534,0xeb15228c4,32357061,19654,0x758b854616c3,0x5187c4d19703,0x3e268cc117d3,30809877,0x7c4d21a34,17342229,15798,19654,0xa30f89a44,15046,20534,0xf6dd61f14,19654,0x5187c4d19823,0xeb1461f14,0x5187c4d218c3,0xa91461f14,15798,15894,19654,32353173,0xf6d462114,76603566276,18662,0x758a30f899d3,0x5187c4d21a33,18934,37398725,0xa30f89a74,0xa30f89b24,0xa30f89b64,0xa30f89bd4,82431057668,0xa30f99f14,22847765,21373509,21373685,21374037,21374101,21374229,29206725,15030,15798]
def ns7_53 := numRows 1 0 [(1100102 * 2^60 + 0x1f134641c328450),19654,19670,19686,40250261,0xa310fa114,22161605,12582,14438,15798,19654,76593375428,37404085,18662,40257365,0x5187c4d31a43,0xa30f89a74,0xa30f89b14,0xa30f89b24,0xa30f89b44,0xa31089f14,21373429,21373669,21373685,21373925,21374085,22161605,11158,11398,11414,11798,12582,13478,14438,15030,15046,15462,15798,16662,17366,18262,18934,19302,19654,20534,38779589,76602026180,42059605,0x7b6a30f89a53,0x7b6a30f89a63,0x758a30f89a73,0x7b6a30f89ac3,0x7b6a30f89b13,0x758a30f89b23,0x756a30f89b43,0x95ceb1461ee3,0x758a91461ef3,32357061,19654,0x756a30f89f03,0xeb15228c4,30816949,19654,20534,32357061,19654,19670,19686,19830,20102,40254901,82440498068,82440500388,0x756a31089f13,30815141,0xead4621f4,0xf6d462294,0xeb14622f4,0xead4623e4,0xead462484,0xeb1462614,0xeb1462624,0xeb1462804,0xeb1462814,0xead462874,41171653,0xeb14d28a4,30812741,32357061,19654,0xeb14628b4,0xeb14828c4,30812437,30812453,30812469,30812581,30812661,30812693,30812725,30779973,15046,15062,15078,15286,15526,15926,16134,16150,17734,17750,30812773,30812805,30812885,30812981,30780309,15702,30813125,30813141,32353365,30813301,32353413,30813333,30813493,30813541,30780949,30813733,30813781,30813829]
def ns7_54 := numRows 1 0 [(962946 * 2^60 + 0x28c3e241c328450),30814325,30781733,30814517,30814565,30814613,30814693,30814741,30814901,30814981,32355093,30815125,32355237,30815221,15798,30815349,30782629,30815413,30815509,30815685,30815781,30815829,30815877,30815973,32356085,30816101,30816181,15798,30816261,30816325,30783589,30816469,30816613,30816677,30816709,30816757,32356869,30816885,32356997,30816949,15446,15462,15798,16630,16662,17366,18230,18262,18918,18934,19302,19654,19670,19686,19734,19830,20102,20486,20534,31242949,15446,15702,15750,15782,15798,16086,16310,16614,16630,16742,17110,17190,17270,17334,17478,17574,17638,17670,17910,18214,18230,18342,18822,18838,18918,19174,19206,19222,19238,19254,19382,19510,19606,19622,19638,19654,19670,19686,19702,19782,19830,19846,19862,19894,20102,20118,20134,20150,20406,20438,20470,20486,32357077,19654,32357093,19654,32357141,32357173,32357221,40254389,40254629,32619957,16134,17190,17734,19174,19590,19654]
def ns7_55 := numRows 1 0 [(1258989 * 2^60 + 0xa8c3e241c328450),19686,19734,19830,20102,32947765,19654,33406725,19654,36685125,19654,0xeb15ca904,30813717,30814501,30815397,41958085,0xeb1522944,0xeb1522964,0xeb15229b4,32357061,19654,0xeb1562a44,30813173,30813461,30814245,30815141,41171653,0xeb159aac4,32357061,19654,0xf6dd62b24,0xeb15e2b94,30813141,30813781,30813829,30814565,30814613,30815125,32355237,30815221,30816181,30816949,19654,20534,32160453,17190,19174,19654,19670,19686,19782,19830,20102,20406,20486,34127285,18262,19654,0xeb19d2bd4,0xeb163abf4,32357061,19654,0xeb16b2d14,32357061,19654,0xeb183b024,32357061,19654,0xf6dd633a4,19654,42057141,84319548404,0xeb1bdb4a4,40254133,35207877,19654,19670,19686,19830,20102,38780341,19302,19654,82440500420,79353494196,18934,40258021,20534,80227449540,40255157,40258021,20534,41175541,20486,79423913396,38782805,0x758a91461f23,32357061,19654,0x758a41461f33,30812741,30814501,30816357,32357061,19654,20486,0x758a91461fb3,32357061,19654,0x758a91462033,32357061,19654,0x758a6d462113,30813141,30813781,30814597,30815221,40254133,31308485,19174,19654,19686,19830,20102,34127285,18262,19654,0xeb15caa44]
def ns7_56 := numRows 1 0 [(962910 * 2^60 + 0xab942241c328450),30814501,30814597,32357061,18262,19654,0xeb1a53124,38779589,82440500388,79422143172,0x758a91462143,32357061,19654,0x7b6eb14621b3,0x998eb14621e3,0x758ded4621f3,39271109,19686,19830,37404085,0xeb15caa44,0xeb15eab94,32357061,19654,0x95ceb1462243,0x758a91462253,32357061,19654,0x758a91462263,0x758a91462313,32357061,19654,0x7b6eb1462323,0x8eaeb14828c3,76602026276,0xeb17caa44,30814117,38222533,37404085,37404949,38782805,19094,76603566996,76602026964,76603567636,76602027604,0xf6dd62f94,19654,0xf6dd62fc4,76603568420,76602029044,76603569316,76603570276,76467813044,18262,40257333,20534,40257365,20534,78281292484,38224549,37405477,37406501,19654,20534,40257333,20534,40257349,39274325,19654,19670,19686,19830,20102,20438,20486,39110885,19654,76603570916,76605341108,18662,37766997,18662,18934,19590,19654,40257765,82447089940,82448467796,0x8eaeb15caa43,0x8eaeb15eab93,76603570884,18662,40257365,0x998eb1c334a3,82447088324,0x93f1d5edbac3,38783205,82448467796,0x3ac548a30f89082,32357061,19654,0x3ac520a30f89092,30812741,30813717,32357061,17366,19654,20486,0x3ac548a30f89112,32357061,19654,0x3ac548a30f89192,32357061,19654,0x28c3e268c9a9272,0x758a30f894d3,0x758b854615a3,0x7b6a30f898c3,0x518844f89a33,22161605,11798,15798,17366,19654,0x998eb1461f03,0x758a6d461f13,30813141]
def ns7_57 := numRows 1 0 [(962931 * 2^60 + 0xa8c3e249c328450),30814565,30815221,40254133,31308485,19174,19654,19670,19830,20102,34127285,18262,19654,0xeb15caa44,0xeb15eab94,30813717,30813813,32357061,16662,19654,0xeb1a52e14,38779589,82440500388,79422143172,0x758b85462113,30814501,34126533,18262,19654,0x8eaeb15228c3,76602027540,76603570884,38225749,19654,0x3ac548a30f892a2,32357061,19654,0x3db758a30f89312,0x4cc758a30f89342,0x432758a30f89352,19174,19670,19830,34127285,0xeb15caa44,0xeb15eab94,32357061,19654,0x758a914621f3,32357061,19654,0x4ae758a30f893a2,0x42a758a30f894d2,34127285,0x411758a30f894f2,0x4117b6a30f898c2,17062,0x4115187c4d21a32,0x822a31089f13,69882489028,34127285,17062,40255765,0x411758a30f89a42,42058005,0x3ac548a30f89a82,32357061,19654,0x3ac548a30f89a92,0x3ac548a30f89d92,32357061,19654,0x3db758a30f89da2,0x4cc822eb1461f02,0x49f822a31089f12,79423912644,0x758a91462723,32357061,19654,0x758a91462733,0x7b6eb1462753,0x822eb14828c3,69891139860,71568861764,34127285,37404949,18934,19094,69892680596,69891140564,69892681236,69892682020,69891141988,69891142644,69892682916,69891143604,69756926644,16662,40255733,20534,40255765,20534,71570406084,34128101,19654,20534,40255733,20534,40255749,39272725,19654,19670,19686,19830,20102,20470,20486,38224549,19094,19654,69892684500,70632652212,17062,17366,18262,18934,19590,19654]
def ns7_58 := numRows 1 0 [(1168917 * 2^60 + 0x3db5187c4328450),19654,82447089940,40258037,0x822eb15caa43,0x822eb15eab93,69892684484,17062,40255765,0x999045d634a3,40256469,0x93f045edbac3,38781605,82448466196,0x411758a91462112,69891141924,69892684484,34947349,19654,0x475822eb15228c2,86138077460,0x8eb045edbac3,18662,37405349,82447089940,0xa073323ac113,(470 * 2^60 + 0x2b95187c4838691),39533253,20486,(470 * 2^60 + 0x2a45187c4838781),32357061,19654,(326 * 2^60 + 0x1f13464d48387e1),0x572a30f89a33,0x758ce9461f13,40614597,0xeb15caa44,0xeb15eab94,30813717,30813813,30814501,30814597,30815141,32357061,19126,19174,19654,86131487652,80964105380,0x758ae5462113,0x758ae54621f3,0x758ae5462243,0x8eaeb15ca8c3,0x3ac572a30f89272,0x3ac572a30f89352,0x3ac572a30f893a2,0x411758ae5461f12,(619 * 2^60 + 0xbac5187c48387f1),(470 * 2^60 + 0x2a45187c4838951),32357061,19654,(619 * 2^60 + 0xbac5187c48389b1),(470 * 2^60 + 0x2a45187c4838b31),32357061,19654,(619 * 2^60 + 0xbac5187c4838d81),(470 * 2^60 + 0x2a45187c4838e71),32357061,19654,(614 * 2^60 + 0x4b6758a30f89051),(619 * 2^60 + 0xbac5187c4839061),0x4cc758a30f89342,0x4cc758ae5461f12,82449218244,40619205,42061173,(493 * 2^60 + 0xbac5187c4889071),19654,0x28c3e268c9a9272,0x572a30f89a33,0x758a6d461f13,30815141,31308485,17270,19830,80964105380,0x3db758a30f89312,0x4cc758a30f89342,0x432758a30f89352,19670,19830,34127285,0x4d7758a30f893b2,0x3ac548a30f89532,32357061,19654,0x3db5187c4d298c2,0x7b6ae5461f13,39534005,0x2b95187c4d21a32,15462,0x51887d089f13,22849733,0xf6d5ca8c4,19654,40614597,40258405,40619205,0xeb15caa44,0x3ac572a30f89a42,20534,31668933,0x3db758a30f89a52,0x4d7758a30f89b42,0x3ac548a30f89c32,32357061,19654,0x4cc96ceb1461ef2,0x4d7758a30f89f02,0x998eb14621e3,0x998eb15ca8c3,82449218244,40619205,42061173,0x3db758a30fd9f12,19654,0x758a6d462113,30815141]
def ns7_59 := numRows 1 0 [(963008 * 2^60 + 0x28c4227c4838450),31308485,19830,80964105380,0x7b6eb14621b3,0x998eb14621e3,0x758ded4621f3,40319685,19830,37404085,0x9aeeb14623e3,0x9aeeb1462483,0x758a91462563,32357061,19654,0x758ae5462583,32357061,0x7b6eb14625a3,0x9aeeb1462873,82440498068,0x9992d9d628a3,0x758ae54828c3,0xeb15229b4,32357061,19654,0xeb19d2a44,30815413,40614597,20198,82440497844,0xf6dd62b24,0xeb15e2b94,30813141,30813781,30813829,30814565,30814613,30815125,32355237,30815221,30816181,30816949,19654,20534,32160453,17190,19174,19654,19670,19686,19782,19830,20102,20406,20486,32357477,34127285,18262,18934,19654,0xeb19d2bd4,83178696212,83178696996,0xf6dd633a4,19654,42057141,0xeb1a5b3f4,83178697892,39534005,86131487924,0xeb1c037b4,39533253,86131488772,83178698852,0xf15d63ab4,19830,40254549,20534,40258405,40619205,42061173,0xf6dddbac4,19654,40254549,20534,40615013,20486,42057045,39173557,19478,19830,20198,40616213,35373861,19302,42058613,40616917,40617813,40618485,40618725,40258405,19670,19686,19830,20102,40258421,40258437,40258501,40619205,19990,20198,20406,40619221,19846,40619237,19862,40619285,42061125,40652149,19862,19910,20102,20406,20534,41799301,42061749,69892684900,18262]
def ns7_60 := numRows 1 0 [(1235437 * 2^60 + 0xbc65187c4838450),70632652212,37766997,40258405,40619205,42061173,0x758ae55229b3,42056389,86133029572,42060997,0x758af55caa43,30813717,30813781,30813813,30814501,30814565,30814597,30815141,30815221,30815397,31668933,15798,18934,19094,19126,19302,19654,80964105380,0xa06f6dd62b23,0x758d295eab93,31668933,18934,19302,0xf6dd634a4,19654,0xf6de33ac4,19654,32554421,18934,19094,19302,40258037,42060517,40258405,0x96cf6dd634a3,40258405,40619205,86140206516,0x93ef6de33ac3,19126,80233872820,0x475758a310fa112,0xa06eb14da8c3,0xeb15caa44,0xeb15eab94,30814501,30814597,32357061,19654,86131980996,32357477,40258405,40619205,42061173,0x475758ae55228c2,0x8eaeb15eab93,76603570884,18662,40257365,0x8eaf6de33ac3,18662,82449221460,40619205,42061173,(520 * 2^60 + 0xbac5187c49a9271),0x503758a6d461f12,0xeb15caa44,0xeb15eab94,30813717,30813813,32357061,19654,86131980996,32357477,40258405,40619205,42061173,(520 * 2^60 + 0xbac572a91461f11),0x822eb15eab93,69892684484,17062,40255765,0x822f6de33ac3,17062,82449219860,40619205,42061173,(962898 * 2^60 + 0x28c3e241c328470),32357061,19654,(962898 * 2^60 + 0x28c3e241c328490),32357061,19654,(0xf6dd6 * 2^60 + 0x28c3e241c3284b0),19654,(1257965 * 2^60 + 0xa8c3e241c3284f0),(1257965 * 2^60 + 0xa8c3e241c328560),(1257965 * 2^60 + 0xa8c3e241c328570),(493 * 2^60 + 0xbac548a30f89071),82442042052,86140927412,(962898 * 2^60 + 0x28c3e241c378650),30812981,39402181,19654,(326 * 2^60 + 0x1f134649c8387e1),0x7b6a30f898c3,0x518844f89a33,32352453,19654,0x95cf6d461f13,19654,(614 * 2^60 + 0x3db5187c48387f1),(470 * 2^60 + 0x2a45187c4838901),30813301,32357061,16086,18838]
def ns7_61 := numRows 1 0 [(1257942 * 2^60 + 0x28c3e241c480650),(614 * 2^60 + 0x3db5187c48389b1),(470 * 2^60 + 0x2a45187c4838a91),32357061,16310,18342,19654,0x3ac548a30f89272,(614 * 2^60 + 0x3db5187c4838d81),(614 * 2^60 + 0x3db5187c4838d91),(470 * 2^60 + 0x2a45187c4838e11),30813541,36125381,19654,(614 * 2^60 + 0x3db5187c4839061),0x4cc7b6eb1461f12,86140927412,(326 * 2^60 + 0x2113e268c939071),32352453,0x758c59461f13,40614597,40254901,0xeb15caa44,0xeb15eab94,40254149,0x758a91462113,40254149,0x8eaeb15228c3,0x4cc7b6a30f89352,0x4cc7b6a30f893b2,0x3ac548a30f89492,32357061,16742,17910,19654,0x758a91462113,0x3db5187c4d218c2,0x7b6a91461f13,40254901,0x3db5187c4d21a32,0x7b6a31089f13,0xf6d5228c4,40254901,0x3db758a30f89a42,42057141,0x4cc7b6a30f89b42,0x4cc7b6a30f89b52,0x3ac548a30f89bd2,30814325,30816677,40254149,0x4cc7b6a30f89f02,0x998f6dd628c3,86140927412,0x3ac5caa31089f12,40614597,40254901,0xeb15caa44,0xeb15eab94,40254149,0x998f6d4621f3,0x998f6d4623e3,0x758a91462453,0x998f6d462483,0x998f6d4624d3,0x758a91462513,30815781,40254149,0x998f6d462873,0x7b6eb14828c3,0xf6d9faa44,32357477,34127285,18262,18934,19654,82442038164,0xf6dd62bd4,82442038804,0xf6dd62e54,82442039588,0xf6dd63164,0xf6dd633f4,42057141,82442040484,0xf6dd637b4,82442041444,0xf6dd63ab4,40254901,20534,72107276996,19174,19654,19670,19686,19830,20102,20486,82442042468,82442239412,40255765,40256165,40256469,40257365,40257765,40258037,40258197,42060517,40258405,40291525,19686,19734,19830,20102,20534,42061173,42061445,0x7b6eb15caa43,0x7b6eb15eab93,82442042052,86140927412,0x99927dedbac3,0x3ac57aa91462112,30813781,30814501,30815221,30816357,32357061]
def ns7_62 := numRows 1 0 [(1222102 * 2^60 + 0x2a4518844838650),19654,82440501348,82442042052,86140927412,0x4757b6eb15228c2,18662,86138076596,0x9991d5edbac3,40257765,0xa073323abdb3,86140930276,(470 * 2^60 + 0x2a4518844f89271),40254149,0x758af55228c3,30813717,30814565,30815221,32357061,17366,19094,19654,82442042052,40256469,86140927412,0x503998eb1462112,(520 * 2^60 + 0xbac548a31089f11),0x4117b6eb15228c2,17062,86134799796,0x999045edbac3,40256165,0xa0733208bdb3,86140928676,(962908 * 2^60 + 0xa8c3e249c8387e0),0x3ac572a31089f12,0x7b6eb15ca8c3,(962908 * 2^60 + 0xaa45187c4939070),82449218244,(470 * 2^60 + 0x2b9548a31089f11),82449218244,0x3db758ae55228c2,0x7b6eb15eab93,82442042052,86140927412,0x9af331edbac3,42061173,0xa0735e663db3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_0 : keyClosed 7 (keyMem 9 128 ns7_0) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_1 : keyClosed 7 (keyMem 9 128 ns7_1) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_2 : keyClosed 7 (keyMem 9 128 ns7_2) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_3 : keyClosed 7 (keyMem 9 128 ns7_3) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_4 : keyClosed 7 (keyMem 9 128 ns7_4) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_5 : keyClosed 7 (keyMem 9 128 ns7_5) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_6 : keyClosed 7 (keyMem 9 128 ns7_6) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_7 : keyClosed 7 (keyMem 9 128 ns7_7) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_8 : keyClosed 7 (keyMem 9 128 ns7_8) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_9 : keyClosed 7 (keyMem 9 128 ns7_9) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_10 : keyClosed 7 (keyMem 9 128 ns7_10) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_11 : keyClosed 7 (keyMem 9 128 ns7_11) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_12 : keyClosed 7 (keyMem 9 128 ns7_12) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_13 : keyClosed 7 (keyMem 9 128 ns7_13) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_14 : keyClosed 7 (keyMem 9 128 ns7_14) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_15 : keyClosed 7 (keyMem 9 128 ns7_15) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_16 : keyClosed 7 (keyMem 9 128 ns7_16) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_17 : keyClosed 7 (keyMem 9 128 ns7_17) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_18 : keyClosed 7 (keyMem 9 128 ns7_18) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_19 : keyClosed 7 (keyMem 9 128 ns7_19) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_20 : keyClosed 7 (keyMem 9 128 ns7_20) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_21 : keyClosed 7 (keyMem 9 128 ns7_21) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_22 : keyClosed 7 (keyMem 9 128 ns7_22) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_23 : keyClosed 7 (keyMem 9 128 ns7_23) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_24 : keyClosed 7 (keyMem 9 128 ns7_24) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_25 : keyClosed 7 (keyMem 9 128 ns7_25) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_26 : keyClosed 7 (keyMem 9 128 ns7_26) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_27 : keyClosed 7 (keyMem 9 128 ns7_27) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_28 : keyClosed 7 (keyMem 9 128 ns7_28) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_29 : keyClosed 7 (keyMem 9 128 ns7_29) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_30 : keyClosed 7 (keyMem 9 128 ns7_30) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_31 : keyClosed 7 (keyMem 9 128 ns7_31) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_32 : keyClosed 7 (keyMem 9 128 ns7_32) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_33 : keyClosed 7 (keyMem 9 128 ns7_33) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_34 : keyClosed 7 (keyMem 9 128 ns7_34) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_35 : keyClosed 7 (keyMem 9 128 ns7_35) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_36 : keyClosed 7 (keyMem 9 128 ns7_36) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_37 : keyClosed 7 (keyMem 9 128 ns7_37) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_38 : keyClosed 7 (keyMem 9 128 ns7_38) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_39 : keyClosed 7 (keyMem 9 128 ns7_39) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_40 : keyClosed 7 (keyMem 9 128 ns7_40) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_41 : keyClosed 7 (keyMem 9 128 ns7_41) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_42 : keyClosed 7 (keyMem 9 128 ns7_42) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_43 : keyClosed 7 (keyMem 9 128 ns7_43) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_44 : keyClosed 7 (keyMem 9 128 ns7_44) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_45 : keyClosed 7 (keyMem 9 128 ns7_45) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_46 : keyClosed 7 (keyMem 9 128 ns7_46) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_47 : keyClosed 7 (keyMem 9 128 ns7_47) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_48 : keyClosed 7 (keyMem 9 128 ns7_48) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_49 : keyClosed 7 (keyMem 9 128 ns7_49) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_50 : keyClosed 7 (keyMem 9 128 ns7_50) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_51 : keyClosed 7 (keyMem 9 128 ns7_51) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_52 : keyClosed 7 (keyMem 9 128 ns7_52) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_53 : keyClosed 7 (keyMem 9 128 ns7_53) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_54 : keyClosed 7 (keyMem 9 128 ns7_54) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_55 : keyClosed 7 (keyMem 9 128 ns7_55) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_56 : keyClosed 7 (keyMem 9 128 ns7_56) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_57 : keyClosed 7 (keyMem 9 128 ns7_57) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_58 : keyClosed 7 (keyMem 9 128 ns7_58) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_59 : keyClosed 7 (keyMem 9 128 ns7_59) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_60 : keyClosed 7 (keyMem 9 128 ns7_60) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_61 : keyClosed 7 (keyMem 9 128 ns7_61) := num_page_ok validKey6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn7_62 : keyClosed 7 (keyMem 9 48 ns7_62) := num_page_ok validKey6 (by decide +kernel)
def book7 := (splitKey (ns7_31.headD 0) (splitKey (ns7_15.headD 0) (splitKey (ns7_7.headD 0) (splitKey (ns7_3.headD 0) (splitKey (ns7_1.headD 0) (keyMem 9 128 ns7_0) (splitKey (ns7_2.headD 0) (keyMem 9 128 ns7_1) (keyMem 9 128 ns7_2))) (splitKey (ns7_5.headD 0) (splitKey (ns7_4.headD 0) (keyMem 9 128 ns7_3) (keyMem 9 128 ns7_4)) (splitKey (ns7_6.headD 0) (keyMem 9 128 ns7_5) (keyMem 9 128 ns7_6)))) (splitKey (ns7_11.headD 0) (splitKey (ns7_9.headD 0) (splitKey (ns7_8.headD 0) (keyMem 9 128 ns7_7) (keyMem 9 128 ns7_8)) (splitKey (ns7_10.headD 0) (keyMem 9 128 ns7_9) (keyMem 9 128 ns7_10))) (splitKey (ns7_13.headD 0) (splitKey (ns7_12.headD 0) (keyMem 9 128 ns7_11) (keyMem 9 128 ns7_12)) (splitKey (ns7_14.headD 0) (keyMem 9 128 ns7_13) (keyMem 9 128 ns7_14))))) (splitKey (ns7_23.headD 0) (splitKey (ns7_19.headD 0) (splitKey (ns7_17.headD 0) (splitKey (ns7_16.headD 0) (keyMem 9 128 ns7_15) (keyMem 9 128 ns7_16)) (splitKey (ns7_18.headD 0) (keyMem 9 128 ns7_17) (keyMem 9 128 ns7_18))) (splitKey (ns7_21.headD 0) (splitKey (ns7_20.headD 0) (keyMem 9 128 ns7_19) (keyMem 9 128 ns7_20)) (splitKey (ns7_22.headD 0) (keyMem 9 128 ns7_21) (keyMem 9 128 ns7_22)))) (splitKey (ns7_27.headD 0) (splitKey (ns7_25.headD 0) (splitKey (ns7_24.headD 0) (keyMem 9 128 ns7_23) (keyMem 9 128 ns7_24)) (splitKey (ns7_26.headD 0) (keyMem 9 128 ns7_25) (keyMem 9 128 ns7_26))) (splitKey (ns7_29.headD 0) (splitKey (ns7_28.headD 0) (keyMem 9 128 ns7_27) (keyMem 9 128 ns7_28)) (splitKey (ns7_30.headD 0) (keyMem 9 128 ns7_29) (keyMem 9 128 ns7_30)))))) (splitKey (ns7_47.headD 0) (splitKey (ns7_39.headD 0) (splitKey (ns7_35.headD 0) (splitKey (ns7_33.headD 0) (splitKey (ns7_32.headD 0) (keyMem 9 128 ns7_31) (keyMem 9 128 ns7_32)) (splitKey (ns7_34.headD 0) (keyMem 9 128 ns7_33) (keyMem 9 128 ns7_34))) (splitKey (ns7_37.headD 0) (splitKey (ns7_36.headD 0) (keyMem 9 128 ns7_35) (keyMem 9 128 ns7_36)) (splitKey (ns7_38.headD 0) (keyMem 9 128 ns7_37) (keyMem 9 128 ns7_38)))) (splitKey (ns7_43.headD 0) (splitKey (ns7_41.headD 0) (splitKey (ns7_40.headD 0) (keyMem 9 128 ns7_39) (keyMem 9 128 ns7_40)) (splitKey (ns7_42.headD 0) (keyMem 9 128 ns7_41) (keyMem 9 128 ns7_42))) (splitKey (ns7_45.headD 0) (splitKey (ns7_44.headD 0) (keyMem 9 128 ns7_43) (keyMem 9 128 ns7_44)) (splitKey (ns7_46.headD 0) (keyMem 9 128 ns7_45) (keyMem 9 128 ns7_46))))) (splitKey (ns7_55.headD 0) (splitKey (ns7_51.headD 0) (splitKey (ns7_49.headD 0) (splitKey (ns7_48.headD 0) (keyMem 9 128 ns7_47) (keyMem 9 128 ns7_48)) (splitKey (ns7_50.headD 0) (keyMem 9 128 ns7_49) (keyMem 9 128 ns7_50))) (splitKey (ns7_53.headD 0) (splitKey (ns7_52.headD 0) (keyMem 9 128 ns7_51) (keyMem 9 128 ns7_52)) (splitKey (ns7_54.headD 0) (keyMem 9 128 ns7_53) (keyMem 9 128 ns7_54)))) (splitKey (ns7_59.headD 0) (splitKey (ns7_57.headD 0) (splitKey (ns7_56.headD 0) (keyMem 9 128 ns7_55) (keyMem 9 128 ns7_56)) (splitKey (ns7_58.headD 0) (keyMem 9 128 ns7_57) (keyMem 9 128 ns7_58))) (splitKey (ns7_61.headD 0) (splitKey (ns7_60.headD 0) (keyMem 9 128 ns7_59) (keyMem 9 128 ns7_60)) (splitKey (ns7_62.headD 0) (keyMem 9 128 ns7_61) (keyMem 9 48 ns7_62)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem validKey7 : keyClosed 7 book7 := (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok kn7_0 (splitKey_ok kn7_1 kn7_2)) (splitKey_ok (splitKey_ok kn7_3 kn7_4) (splitKey_ok kn7_5 kn7_6))) (splitKey_ok (splitKey_ok (splitKey_ok kn7_7 kn7_8) (splitKey_ok kn7_9 kn7_10)) (splitKey_ok (splitKey_ok kn7_11 kn7_12) (splitKey_ok kn7_13 kn7_14)))) (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok kn7_15 kn7_16) (splitKey_ok kn7_17 kn7_18)) (splitKey_ok (splitKey_ok kn7_19 kn7_20) (splitKey_ok kn7_21 kn7_22))) (splitKey_ok (splitKey_ok (splitKey_ok kn7_23 kn7_24) (splitKey_ok kn7_25 kn7_26)) (splitKey_ok (splitKey_ok kn7_27 kn7_28) (splitKey_ok kn7_29 kn7_30))))) (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok kn7_31 kn7_32) (splitKey_ok kn7_33 kn7_34)) (splitKey_ok (splitKey_ok kn7_35 kn7_36) (splitKey_ok kn7_37 kn7_38))) (splitKey_ok (splitKey_ok (splitKey_ok kn7_39 kn7_40) (splitKey_ok kn7_41 kn7_42)) (splitKey_ok (splitKey_ok kn7_43 kn7_44) (splitKey_ok kn7_45 kn7_46)))) (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok kn7_47 kn7_48) (splitKey_ok kn7_49 kn7_50)) (splitKey_ok (splitKey_ok kn7_51 kn7_52) (splitKey_ok kn7_53 kn7_54))) (splitKey_ok (splitKey_ok (splitKey_ok kn7_55 kn7_56) (splitKey_ok kn7_57 kn7_58)) (splitKey_ok (splitKey_ok kn7_59 kn7_60) (splitKey_ok kn7_61 kn7_62))))))
def ns8_0 := numRows 1 0 [0x49f8ea41c328450,79423905554,76605335746,0x758a6cf89071,(591 * 2^60 + 0xc7520e194228010),79423905555,76605335747,0x758a6cf89072,(326 * 2^60 + 0x1f134641c228160),0xeed461f13,15797,30812596,30815396,38779588,0xeb1461fb3,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89112,0x758a30f89272,0x822eb1461f12,17365,0x3ac5187c4939071,0x758a31089f12,82440497347,(470 * 2^60 + 0x28c3e241c228170),(470 * 2^60 + 0x28c3e241c228180),(470 * 2^60 + 0x28c3e241c2281a0),(470 * 2^60 + 0x28c3e241c228200),0x758a30f89272,0x3ac5187c4939071,(470 * 2^60 + 0x28c3e241c228210),0xeb1462113,0x3ac518844f89071,(470 * 2^60 + 0x28c3e241c228240),(326 * 2^60 + 0x1f134641c228290),0xeb1461f13,(470 * 2^60 + 0x28c3e241c228330),(470 * 2^60 + 0x28c3e241c228390),(470 * 2^60 + 0x28c3e241c328420),0xeb1c328c3,(470 * 2^60 + 0x28c3e241c328440),0x87aeb1461f12,(470 * 2^60 + 0x28c3e241c2b8450),15797,0x3ac5187c48385d1,30815396,0x3ac5187c4838621,0xeb1c328c3,0x3ac5187c4838641,0x87aeb1461f12,0x3ac5188f83f8651,0x7587c48388c2,0x758a30838ad2,0x758a30f88ba2,0x5187c4d18c22,0xeb1461f13,0x758a30f89052,0x758a30f89062,0x758a30ad1072,0xa30d19623,30812356,0x7c4d197d3,30809876,0xa30f898c3,0xae4f89a33,13477,18933,21373204,21373428,29567172,18261,0xa30f89a43,0xeb1461ef3,0xeb1461f03,0xeb1451f13,30779588,15045,15061,15077,15125,15157,15205,15285,15525,15925,16133,17733,30812372,30812388,30812420,30812484,30812516,30812596,30812868,32353172,30813172,30813460,30814244,30815140,32355492,30815428,32881348,19125,38781204,38782804,0xeb1461f23,0xeb1461f33,0xeb1461f63,0xeb1461f83,0xeb1461fb3,0xeb1462033,0xf6d462113,30813076,30815396,38779588,0xeb1462143,0xf6d4621f3,30813076,30815396,38779588,0xeb1462243,0xeb1462253,0xeb1462313,0xeb17ca8c3,30816116,30816180,32356452]
def ns8_1 := numRows 1 0 [(470 * 2^60 + 0x38751841c328450),30816388,33438404,18437,18661,37404084,18661,37404948,38782804,0xeb1c32b93,37403332,0xeb1c334a3,37403332,79420602467,79427189443,86139455315,0x758a30f89082,0x758a30f89092,0x758a30f890c2,0x758a30f890e2,0x758a30f89112,0x758a30f89192,0x5187c4d19272,0xf6d461f13,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f892a2,0x5187c4d19352,0xf6d461f13,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f893a2,0x758a30f894d2,0x822a30f89a32,17365,0x758a30f89a82,0x758a30f89d92,0x758a31391f12,70629337283,17061,17125,17189,17381,17397,17925,34127284,17061,17365,37404948,18933,69891140499,17365,69891142819,17365,79423912643,38781908,86139453715,0x822eb1462112,17365,0x822eb14621f2,17365,0x822eb1c328c2,17365,76605340355,37405652,86138077459,0x3ac5187c4838661,0x3ac5187c4838671,0x3ac5187c4838691,0x3ac5187c4838781,0x3ac5727c48387e1,0x3ac5187c4838951,0x3ac5187c4838b31,0x3ac5187c4838e71,0x4b6758a30f89051,0x3ac5187c4889071,0x5187c4d19352,0xf6d461f13,30815396,38779588,0xeb1462113,0xeb1c328c3,37403332,0x758a30f89532,0x758a30f89972,0x51887cf89a32,22849732,15461,19301,0x758a30f89c32,0x96ceb1461ef2,0x758a30fd9f12,0xf6d4621f3,30815396,38779588,0xeb1462463,0xeb1462563,80964102307,0xeb14da8c3,32353172,30813812,30814596,30815140,30816116,31308484,16837,17125,18437,19125,19317,19333,19397,19829,19989,20197,39534004,86131485107,0xeb15caa43]
def ns8_2 := numRows 1 0 [(470 * 2^60 + 0x34a5727c4838450),31668932,18933,19301,0xf19d634a3,19301,79421455043,19125,39176692,19301,0x758ae5462112,31668932,19301,0x758e194621f2,31668932,18261,19301,0x758e195ca8c2,37403332,0xf19d63863,19301,76602882755,18437,37766996,19301,0x3ac51887cf89271,0xeb15ca8c3,31668932,19301,0x3c6758a30f89351,16661,17365,19301,0x411758a310f9f11,17365,0x822eb15ca8c2,17365,69891996355,16837,17365,34488596,19301,39535572,(470 * 2^60 + 0x28c3e241c328470),(470 * 2^60 + 0x28c3e241c328490),(470 * 2^60 + 0x28c3e241c3284b0),(470 * 2^60 + 0x28c3e241c378650),0x3db5187c48387e1,0x3ac5187c4838901,0x3ac5187c4838a91,0x3ac5187c4838e11,0x4cc758a30f89061,0x28c3e268c939071,0xeb15c9f13,30815396,38779588,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f89492,0x518844f89a32,40249540,0x758a30f89bd2,0x998eb1461f02,0x758ae5089f12,30815396,38779588,0xeb1462453,0xeb1462513,0xf6d5228c3,30816180,40254132,35207876,19669,19685,40254900,82440498067,82440500387,82448464579,0x758a91462112,30814500,30816356,40254148,0x998eb14621f2,0x998eb1c328c2,82447088323,0x3ac548a30f89271,30813716,35568324,19653,0x3ac518844f89351,82440497347,0x411758a31089f11,17365,0x999045d628c2,40256468,(470 * 2^60 + 0x28c3e24d4939070),0x758a310f9f12,0xeb15ca8c3,31668932,19301,0x3ac518844f89351,82440497347,0x3ac51887d089f11,0xeb15ca8c3,31668932,19301,0x998eb14621f2,0x998eb15ca8c2,82441353923,40258404,40619204,(667896 * 2^60 + 0x9a320e1140b0010),0xeb1461f14,15286,15798,30812597,30815397,38779589,0xeb1461fb4,0xeb1462114,0xeb1c328c4,37403333,0x758a30f89113,0x758a30f89273,0x822eb1461f13,17366,0x3ac5187c4939072]
def ns8_3 := numRows 1 0 [(962886 * 2^60 + 0x2113e241c0b0010),82440497348,(470 * 2^60 + 0x28c3e241c228171),(470 * 2^60 + 0x28c3e241c228181),(470 * 2^60 + 0x28c3e241c2281a1),(470 * 2^60 + 0x28c3e241c228201),0x758a30f89273,0x3ac5187c4939072,(470 * 2^60 + 0x28c3e241c228211),0xeb1462114,0x3ac518844f89072,(470 * 2^60 + 0x28c3e241c228241),(326 * 2^60 + 0x1f134641c228291),0xeb1461f14,(470 * 2^60 + 0x28c3e241c228331),(470 * 2^60 + 0x28c3e241c228391),(470 * 2^60 + 0x28c3e241c328421),0xeb1c328c4,(470 * 2^60 + 0x28c3e241c328441),0x87aeb1461f13,(470 * 2^60 + 0x28c3e241c2b8451),15798,0x3ac5187c48385d2,30815397,0x3ac5187c4838622,0xeb1c328c4,0x3ac5187c4838642,0x87aeb1461f13,0x3ac5188f83f8652,0x7587c48388c3,0x758a30838ad3,0x758a30f88ba3,0x5187c4d18c23,0xeb1461f14,0x758a30f89053,0x758a30f89063,0x758a30ad1073,0xa30d19624,30812357,0x7c4d197d4,30809877,0xa30f898c4,0xa30f89a34,11158,13478,18934,21373205,21373429,29567173,18262,0xa30f89a44,0xeb1461ef4,0xeb1461f04,0xeb1451f14,30779589,15046,15062,15078,15126,15158,15206,15286,15526,15798,15926,16134,17734,30812373,30812389,30812421,30812485,30812517,30812597,30812869,30813077,15798,30813173,30813461,30814245,30815141,30815397,15798,30815429,32881349,18934,19126,38781205,38782805,0xeb1461f24,0xeb1461f34,0xeb1461f64,0xeb1461f84,0xeb1461fb4,0xeb1462034,0xeb1462114,15798,30813077,30815397,38779589,0xeb1462144,0xeb14621f4,15798,30813077,30815397,38779589,0xeb1462244,0xeb1462254,0xeb1462314,0xeb17ca8c4,30816117,30816181,30816357,15798,30816373,30816389,33438405,18262,18438,18662,37404085,18662,37404949,38782805,0xeb1c32b94,37403333,0xeb1c334a4,37403333,79420602468]
def ns8_4 := numRows 1 0 [(1211962 * 2^60 + 0xbac20e194228010),86139455316,0x758a30f89083,0x758a30f89093,0x758a30f890c3,0x758a30f890e3,0x758a30f89113,0x758a30f89193,0x5187c4d19273,0xeb1461f14,15798,30813077,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f892a3,0x5187c4d19353,0xeb1461f14,15798,30813077,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f893a3,0x758a30f894d3,0x822a30f89a33,17366,0x758a30f89a83,0x758a30f89d93,0x758a31391f13,69891139780,16838,17062,17126,17190,17366,17382,17398,17926,34127285,17062,17366,37404949,18934,69891140500,17366,69891142820,17366,79423912644,38781909,86139453716,0x822eb1462113,17366,0x822eb14621f3,17366,0x822eb1c328c3,17366,76605340356,37405653,86138077460,0x3ac5187c4838662,0x3ac5187c4838672,0x3ac5187c4838692,0x3ac5187c4838782,0x3ac5727c48387e2,0x3ac5187c4838952,0x3ac5187c4838b32,0x3ac5187c4838e72,0x4b6758a30f89052,0x3ac5187c4889072,0x5187c4d19353,0xeb1461f14,15798,30815397,38779589,0xeb1462114,0xeb1c328c4,37403333,0x758a30f89533,0x758a30f89973,0x51887cf89a33,22849733,15462,19302,0x758a30f89c33,0x96ceb1461ef3,0x758a30fd9f13,0xeb14621f4,15798,30815397,38779589,0xeb1462464,0xeb1462564,80964102308,0xeb14da8c4,30813077,15798,30813813,30814597,30815141,30816117,31308485,15462,16838,17126,18438,19126,19302,19318,19334,19398,19830,19990,20198,39534005,86131485108,0xeb15caa44,0xeb1a52b94,31668933,18934,19302,0xf19d634a4]
def ns8_5 := numRows 1 0 [(1235414 * 2^60 + 0x34a3e241c228010),79421455044,19126,39176693,19302,0x758ae5462113,31668933,19302,0x758e194621f3,31668933,18262,19302,0x758e195ca8c3,37403333,0xf19d63864,19302,76602882756,18438,37766997,19302,0x3ac51887cf89272,0xeb15ca8c4,31668933,19302,0x3c6758a30f89352,16662,17366,19302,0x411758a310f9f12,17366,0x822eb15ca8c3,17366,69891996356,16838,17366,34488597,19302,39535573,(470 * 2^60 + 0x28c3e241c328471),(470 * 2^60 + 0x28c3e241c328491),(470 * 2^60 + 0x28c3e241c3284b1),(470 * 2^60 + 0x28c3e241c378651),0x3db5187c48387e2,0x3ac5187c4838902,0x3ac5187c4838a92,0x3ac5187c4838e12,0x4cc758a30f89062,0x28c3e268c939072,0xeb1461f14,30813077,30815397,38779589,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89493,0x518844f89a33,40249541,0x758a30f89bd3,0x998eb1461f03,0x758a31089f13,30813077,30815397,38779589,0xeb1462454,0xeb1462514,0xf6d5228c4,30816181,40254133,35207877,19654,19670,19686,40254901,82440498068,82440500388,82448464580,0x758a91462113,30814501,30816357,40254149,0x998eb14621f3,0x998eb1c328c3,82447088324,0x3ac548a30f89272,30813717,35568325,19654,0x3ac518844f89352,82440497348,0x411758a31089f12,17366,0x999045d628c3,40256469,(470 * 2^60 + 0x28c3e24d4939071),0x758a310f9f13,0xeb15ca8c4,31668933,19302,0x3ac518844f89352,82440497348,0x3ac51887d089f12,0xeb15ca8c4,31668933,19302,0x998eb14621f3,0x998eb15ca8c3,82441353924,40258405,40619205,(962886 * 2^60 + 0x1f120e1140b0020),(326 * 2^60 + 0x1f134641c328451),0xeb5461f14,15798,30812373,30813077,30815397,38779589,0xeb1461f24,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c4838662]
def ns8_6 := numRows 1 0 [(962886 * 2^60 + 0x1f126a41c228020),0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e249c838651),0x758a31089f13,82440497348,(962886 * 2^60 + 0x1f120e1140b0030),(326 * 2^60 + 0x1f134641c328451),0xeb9461f14,15798,30812389,30813077,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89083,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c4838672,0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e249c838651),0x758a31089f13,82440497348,(962886 * 2^60 + 0x1f120e194228040),(962886 * 2^60 + 0x1f120e1140b0050),(326 * 2^60 + 0x1f134641c328451),0xf6d461f14,30812421,30813077,30815397,38779589,0xeb1461f34,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89093,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c4838692,0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e249c838651),0x758a31089f13,0xf6dd628c4,19654,(962886 * 2^60 + 0x1f120e194228060),0x822eb1461f13,(962886 * 2^60 + 0x1f120e194228070),76602026180,(962886 * 2^60 + 0x1f120e1140b00a0),(326 * 2^60 + 0x1f134641c328451),0xec5461f14,15798,30812485,30813077,30815397,38779589,0xeb1461f64,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e241c328471),(470 * 2^60 + 0x28c3e249c838651),0x758a31089f13,82440497348,(962886 * 2^60 + 0x1f120e1942280b0),(962886 * 2^60 + 0x1f120e1140b00d0),(326 * 2^60 + 0x1f134641c328451),0xecd461f14,15798,30812517,30813077,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f890c3,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e241c328491),(470 * 2^60 + 0x28c3e249c838651),0x758a31089f13,82440497348,(962886 * 2^60 + 0x1f120e1942280e0),(962886 * 2^60 + 0x1f120e194228100),(962886 * 2^60 + 0x1f120e1140b0110),(326 * 2^60 + 0x1f134641c328451),0xed9461f14,15798,30813077,30815397,38779589]
def ns8_7 := numRows 1 0 [(962886 * 2^60 + 0x1f820e194228110),0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f890e3,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e241c3284b1),(470 * 2^60 + 0x28c3e249c838651),0x758a31089f13,82440497348,(962886 * 2^60 + 0x1f120e194228130),(962886 * 2^60 + 0x1f120e194228140),(962886 * 2^60 + 0x1f120e114150160),(470 * 2^60 + 0x28c3e241c278451),0x28c3e268c838652,0xeed461f14,15798,30812597,30813077,30815397,38779589,0xeb1461fb4,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89113,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c48387e2,0x3ac5187c48387f2,0x3ac5187c48389b2,0x3ac5187c4838d82,0x3ac5187c4889072,0x758a30f89273,0x758a30f89353,0x758a30f893b3,0x758a30f89a33,20534,0x758a30f89b43,0x758a30fd9f13,0xeb1462114,0xeb14621f4,0xeb14623e4,0xeb1462484,0xeb14da8c4,30812741,30813077,30813717,30814501,30815397,30816357,31308485,15462,15798,16662,17366,18262,18934,19302,19654,20198,20534,42056629,42057141,86131485108,86131487908,86139452100,0xa06eb1461fb3,0xa06eb1462113,0xa06eb1c328c3,86138075844,0x503758a30f89112,0x503758a30f89272,0x503822eb1461f12,42058709,(470 * 2^60 + 0x28c3e241c3f0651),0x3ac5187c4939072,0x758a31089f13,82440497348,(641 * 2^60 + 0xbac5187c4939071),0x503758a31089f12,0xa07331d628c3,(962886 * 2^60 + 0x1f120e194228170),0x758a30f89353,0x3ac5187c49a9072,0xa06eb1461f13,(962886 * 2^60 + 0x1f120e194228180),0xeb14621f4,0x3ac51887cf89072,86131484868,(962886 * 2^60 + 0x1f120e1942281a0),0x3c6758a30f89072,20534,(962886 * 2^60 + 0x1f120e1942281f0),30815397,(962886 * 2^60 + 0x1f120e194228200),0x758a30f89273,0x3ac5187c4939072,0xa06eb1461f13,0x503758a30f89272,(470 * 2^60 + 0x28c3e249c838651),(641 * 2^60 + 0xbac5187c4939071),(962886 * 2^60 + 0x1f120e194228210),0xeb1462114,0x3ac518844f89072,86131484868,0xa06eb1462113,(470 * 2^60 + 0x28c4227c4838651),(641 * 2^60 + 0xbac518844f89071),(962886 * 2^60 + 0x1f120e194228240),0x3ac548a30f89072,42056389,(667896 * 2^60 + 0x9a320e194228290),0xeb1461f14,0x3ac5187c4d19072,20534]
def ns8_8 := numRows 1 0 [(1314262 * 2^60 + 0x28c3e241c228290),(667896 * 2^60 + 0x9a320e1942282a0),0xf29461f14,15798,30812741,30813077,30815397,38779589,0xeb1462034,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89193,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c4838782,0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e249c838651),0x758a31089f13,0xeb15228c4,40254149,(962886 * 2^60 + 0x1f120e1942282b0),(962886 * 2^60 + 0x1f120e1942282c0),(962886 * 2^60 + 0x1f120e1942282e0),38779589,(962886 * 2^60 + 0x1f120e194228330),0x4b6758a30f89072,20534,(962886 * 2^60 + 0x1f120e194228360),(962886 * 2^60 + 0x1f120e194228390),30813077,0x3ac572a30f89072,42056389,(667896 * 2^60 + 0x9a320e1942283e0),0xeb1461f14,(962886 * 2^60 + 0x1f120e194228420),0xeb1c328c4,(470 * 2^60 + 0x3865187c4838651),42056389,0xa06eb1c328c3,(962886 * 2^60 + 0x1f120e194228440),0x87aeb1461f13,(542 * 2^60 + 0xbac5187c4838651),20534,0x50387aeb1461f12,(962886 * 2^60 + 0x1f120e194238450),(470 * 2^60 + 0x28c3e241c328491),(470 * 2^60 + 0x28c3e241c3284b1),(326 * 2^60 + 0x1f134641c3284f1),0xf19461f14,15798,30812869,30813077,30815397,38779589,0xeb1462114,0xeb1462144,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89273,0x758a30f892a3,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e241c328501),(470 * 2^60 + 0x28c3e241c328511),0x822eb1461f13,(470 * 2^60 + 0x28c3e241c328531),76602026180,(470 * 2^60 + 0x28c3e241c328551),38779589,(470 * 2^60 + 0x28c3e241c328561),(470 * 2^60 + 0x28c3e241c328571),15798,0x3db758a30f89072,20534,42057141,(470 * 2^60 + 0x28c3e241c3285d1),30815397,0x3ac694a30f89072,42056389,86131487908,(470 * 2^60 + 0x28c3e241c328621),0xeb1c328c4,0x3ac70ca30f89072,42056389,0xa06eb1c328c3,(470 * 2^60 + 0x28c3e241c328641),0x87aeb1461f13,0x43d758a30f89072,20534,0x50387aeb1461f12,(470 * 2^60 + 0x28c3e241c330651),0x3ac5187c4838672,0x3ac5187c4838692,0x3ac5187c48386f2,0x3ac5187c4838782,0x28c3e268c8387e2,0xf6d461f14,30813077,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1462244,0xeb1c328c4,37403333,0x758a30f89273,0x758a30f89353,0x758a30f893a3,0x822eb1461f13,17366,0x3ac5187c44d87f2,0x758a309d9073,0xa30f89a34]
def ns8_9 := numRows 1 0 [(0xf6d46 * 2^60 + 0x1f120e1fc328450),15926,30813077,30813173,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb14623e4,0xeb1c328c4,37403333,0x758a30f89273,0x758a30f89353,0x758a311f1f13,69891139780,17366,0xa06eb14623e3,0x3ac5187c4838802,0xeb1462114,0x3ac5187c4838812,0x758a30f89273,0x3ac5187c4838832,0xeb14621f4,0x3ac5187c4838842,0x758a30f89353,0x3ac5187c48388c2,38779589,20534,0x3ac5187c4838902,0x3ac5187c4838952,0x28c3e268c8389b2,0xf6d461f14,16134,30813077,30813717,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1462254,0xeb1c328c4,37403333,0x758a30f89273,0x758a30f89353,0x758b85461f13,34126533,17366,0x3ac5187c48389c2,0x3ac5187c48389e2,30813077,0x3ac5187c48389f2,0x758a30f89353,0x3ac5187c4838a42,0x758a30f89273,0x3ac5187c4838a92,0x3ac5187c4838ad2,76602026180,20534,0x3ac5187c4838b32,0x3ac5187c4838ba2,0x758c49461f13,42056389,0x28c3e268c838c22,0xeb1461f14,0x758a30f89a33,20534,0xa06eb1461f13,0x28c3e268c838d82,0xf6d461f14,16662,30813077,30813461,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1462314,0xeb1c328c4,37403333,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c4838d92,15798,0x3ac5187c4838da2,0x758a30f89273,0x3ac5187c4838db2,0x3ac5187c4838e12,0x3ac5187c4838e32,0x758a30f89353,0x3ac5187c4838e72,0x3ac5187c4838ec2,76602026180,0x3ac5187c4838f02,30815397,0x3ac5187c4838f72,38779589,0x3ac5187c4838f92,0xeb1c328c4,0x3ac5187c4839052,0x96ceb1461f13,20534,0x3ac5187c4839062,0x998eb1461f13,20534,0x3ac5187c4841072,0x758a30f89093,0x758a30f890c3,0x758a30f890e3,0x758a30f89113,0x758a30f89193,0x5187c4d19273,0xf6d461f14,30813077,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f892a3,0x5187c4d19353,0xf6d461f14,30813077,30815397,38779589,0xeb1462114]
def ns8_10 := numRows 1 0 [(962886 * 2^60 + 0x21f26a41c328450),0xeb1c328c4,37403333,0x758a30f893a3,0x5187c4d193b3,0xf6d461f14,17734,30813077,30814501,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb18928c4,30816357,37403333,0x758a30f893c3,0x758a30f893e3,30813077,0x758a30f893f3,0xeb14621f4,0x758a30f89443,0xeb1462114,0x758a30f89493,0x758a30f894d3,0x758a30f89533,0x758a30f895a3,0xeb170a8c4,42056389,0x5187c4d19623,30812357,20534,0xeb1461f14,86131484868,0x758a30f89783,0x5187c4d197d3,15046,20534,0xeb1461f14,42056389,0x758a30f898c3,15798,20534,0x758a30f89973,0x5187c4d21a33,0xa30f89a64,0xa30f89b14,0xa30f89b44,0xa31089f14,21373429,21373669,21373925,21374085,22161605,11158,11398,11798,12582,13478,14438,15046,15462,15798,16662,17366,18262,18934,19302,19654,20534,30813077,20534,30815397,20534,38779589,42060277,0xeb1462114,20534,0xeb14621f4,20534,0xeb1c328c4,20534,37403333,42059605,0x758a30f89a43,20534,0x758a30f89a63,0x758a30f89a83,0x758a30f89b13,0x7b6a30f89b43,18262,30813077,30814245,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89b53,15798,0x758a30f89b63,0xeb1462114,0x758a30f89b73,0x758a30f89bd3,0x758a30f89bf3,0xeb14621f4,0x758a30f89c33,0x758a30f89c83,0x758a30f89cc3,30815397,0x758a30f89d33,0x758a30f89d93,0x758a30f89e13,38779589,0x758a30f89e33,0x758a30f89ef3,80964102340,20534,0x758a30f89f03,82440497348,20534,0x758a30f91f13,0xeb1461f34,0xeb1461f64,0xeb1461f84,0xeb1461fb4,0xeb1462034]
def ns8_11 := numRows 1 0 [(0xf6d46 * 2^60 + 0x2113e241c328450),30813077,30815397,38779589,0xeb1462144,0xf6d4621f4,30813077,30815397,38779589,0xeb1462244,0xeb1462254,0xeb14622e4,0xeb1462314,0xf6d4623e4,30813077,30815397,38779589,0xeb1462454,0xeb1462464,0xf6d462484,18934,30813077,30815397,38779589,0xeb1462494,0xeb14624a4,0xeb14624d4,15798,0xeb1462514,0xeb1462534,30813077,0xeb1462564,0xeb14625c4,0xeb14625f4,0xeb1462684,0xeb1462724,0xeb14627b4,0xeb14627e4,0xeb1462874,0xeb14628a4,39533253,20534,0xeb146a8c4,30812389,30812421,30812485,30812517,30812597,32352837,30812869,32353173,30813141,30813173,30813317,30813461,32353813,30813781,30813813,30813845,30814101,30814245,32354597,30814565,30814597,30814677,30814757,30814917,30814997,30815141,30815221,30815397,15798,30815429,30815445,30815541,30815717,30815845,30815909,30815989,30816117,30816181,30816357,15798,30816373,30816389,30816501,30816629,30816741,30816773,30816901,30816949,19654,20534,30849733,15078,15126,15158,15206,15286,15526,15894,15926,16054,16134,16326,16838,17062,17094,17126,17190,17366,17382,17398,17510,17590,17702,17734,17926,18438,18662,18694,19094,19126,19158,19174,19302,19318,19334]
def ns8_12 := numRows 1 0 [(1241558 * 2^60 + 0x28c3e241c328450),19494,19526,19590,19654,19670,19686,19734,19830,19926,19958,19974,19990,20102,20198,20358,20374,20390,20486,20502,20518,20534,42056405,42056421,42056469,42056501,42056549,42056629,32357477,16662,18262,18934,42056869,32554421,16662,17062,17366,18262,18662,18934,19094,19302,19654,20534,42057269,42057477,37404949,18934,42059077,38782805,86131484884,86131484900,86131484932,86131484996,86131485028,86131485108,0xeb15caa44,30813717,30814501,30815397,38779589,86131485380,0xeb15eab94,30813717,30813813,30814501,30814597,30815141,30815397,30816357,31668933,15798,16662,17366,18262,18934,19126,19302,19654,20534,42057141,86131485684,86131485972,0xeb1892e14,30815397,38779589,86131486756,0xeb1a53124,38779589,0xeb1a53314,86131487652,0xeb1a634a4,30815445,30815541,30815717,30816357,31668933,15798,16054,16662,17366,18262,18934,19302,19654,20534,42057141,86131487940,79420602468,79421455044,19126,38780341,42057397,38781205,38781909,38782805,39111157,19126,19302,19654,19958,19974,20534,42060469,86139453716,86139455316,0xa06eb1461f23,0xa06eb1461f33]
def ns8_13 := numRows 1 0 [(1314262 * 2^60 + 0x28c3ec41c328450),0xa06eb1461f83,0xa06eb1461fb3,0xa06eb1462033,0x758a310fa113,0xeb1462244,0xeb14623e4,0xeb1462454,0xeb1462484,0xeb15228c4,30813077,30813717,30814501,30814565,30815397,30816181,30816357,31668933,15798,16662,17366,18262,18662,18934,19302,19654,20534,42057141,86131485588,86131487908,86139452100,0xa06eb1462143,0x758a311221f3,0xeb14623e4,0xeb1462464,0xeb1462484,0xeb15228c4,30813077,30813717,30814501,30814597,30815397,30816117,30816357,31668933,15798,16662,17366,18262,18438,18934,19302,19654,20534,42057141,86131485588,86131487908,86139452100,0xa06eb1462243,0xa06eb1462253,0xa06eb1462313,0x758c494623e3,30816357,37403333,0x758be5462483,30816357,37403333,0x758e194625f3,0x8eaeb14627b3,0x758e195228c3,37403333,0xeb1c32b94,37403333,0xeb1c32e14,37403333,86131486612,0xeb1c33124,37403333,0xeb1c334a4,37403333,0xeb1c336f4,86131488628,86131488692,0xeb1c3b864,30816389,30816501,30816629,31668933,15798,16326,16662,17366,18262,18934,19302,19654,20534,42057141,86131488884,86131488900,76602882756,18438,37404085,18662,42057669,37404949,37405653,37766997,18662,18934,19302,19590,19654,19974,20534,42059781,42060005,86138076596,42060005,86138077460,86139455316,0xa06eb1c32b93,86138075844,0xa06eb1c334a3,86138075844,0xa0727dd63863,0xa0727e3abac3,0x503758a30f89082]
def ns8_14 := numRows 1 0 [(1314262 * 2^60 + 0x28c3e2424328450),0x503758a30f890c2,0x503758a30f890e2,0x503758a30f89112,0x503758a30f89192,0x3ac5187c49a9272,0x758a30f893a3,0x758a30f893b3,0x758a30f89a33,20534,0x758a30f89b43,0x758a31089f13,0xeb14621f4,0xeb14623e4,0xeb1462454,0xeb1462484,0xeb15228c4,30813077,30813717,30813781,30814501,30815397,30816357,31668933,15798,16662,17062,17190,17366,18262,18934,19302,19654,20534,42057141,86131485588,86131487908,86139452100,0xa06eb1462113,0xa06eb14621f3,0xa06eb1c328c3,86138075844,0x503758a30f892a2,0x3ac5187c49d1352,0x758a30f893b3,0x758a30f89a33,20534,0x758a30f89b43,0x758a31089f13,0xeb14621f4,0xeb14623e4,0xeb1462464,0xeb1462484,0xeb15228c4,30813077,30813717,30813813,30814501,30815397,30816357,31668933,15798,16662,16838,17126,17366,18262,18934,19302,19654,20534,42057141,86131485588,86131487908,86139452100,0xa06eb1462113,0xa06eb14621f3,0xa06eb1c328c3,86138075844,0x503758a30f893a2,0x3ac5187c4d413b2,0x822eb1461f13,17366,0x411758a30f894d2,20534,0x411758a30f89a32,17366,42058005,42058709,0x503758a30f89a82,0x3ac5187c4ec9b42,0x822eb1461f13,17366,0x411758a30f89c82,0x503758a30f89d92,0x43d758a30f89e32,0x411758a31089f12,17366,0x822eb14621f3,17366,0x758b854623e3,34126533,17366,0x758a31392483,69891139780,17366,0x822eb14625c3,0xa06eb1462723,0x87aeb14627e3,0x822eb15228c3,17366,69891140500,17366,69891141140,17366,69891141924,17366,69891142820,17366,69891143780,17366,72843934212,69891996356,16838,17366,34127285,17062,17366]
def ns8_15 := numRows 1 0 [(1077768 * 2^60 + 0xbac5187c4328450),17062,17366,18262,18934,19302,19590,19654,19958,20534,42058181,42058405,42058469,42058533,35603413,17398,17510,17590,17926,18262,18934,19302,19654,20534,42058725,42058741,42059269,86134799796,42058405,42058709,86138077460,42060277,0xa07045d62b93,42058709,0xa07045d634a3,42058709,0xa0727e08bac3,86139454420,0x503822eb1462112,42058709,0x503822eb14621f2,42058709,0x503822eb1c328c2,42058709,0xa071d608bac3,86138078164,(641 * 2^60 + 0xbac5187c4838661),(641 * 2^60 + 0xbac5187c4838671),(641 * 2^60 + 0xbac5187c4838691),(641 * 2^60 + 0xbac5187c4838781),(470 * 2^60 + 0x28c3e24d48387e1),0x758a310f9f13,0xeb15ca8c4,31668933,19302,86131485588,(470 * 2^60 + 0x28c3e241c4a87f1),0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c43e7c4838831),(470 * 2^60 + 0x28c3e24d4838841),(641 * 2^60 + 0xbac5187c4838951),(470 * 2^60 + 0x28c3e241c5989b1),0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x2b95187c48389e1),(470 * 2^60 + 0x28c3e24d48389f1),(641 * 2^60 + 0xbac5187c4838b31),(470 * 2^60 + 0x28c3e241c738d81),0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(483 * 2^60 + 0x3ac5187c4838db1),(470 * 2^60 + 0x28c3e24d4838e31),(641 * 2^60 + 0xbac5187c4838e71),(603 * 2^60 + 0x3ac5187c4839051),0x50396ceb1461f12,(641 * 2^60 + 0xbac5187c4889071),0x3ac5187c49a9272,0x758a310f9f13,0xeb15ca8c4,31668933,19302,0x3ac5187c49d1352,0x758a30f893b3,0x758a30f89a33,20534,0x758a30f89b43,0x758a31089f13,0xeb14621f4,0xeb14623e4,0xeb1462464,0xeb1462484,0xeb15228c4,30813077,30813717,30813813,30814501,30815397,30816357,31668933,15798,16662,16838,17126,17366,18262,18934,19302,19654,20534,42057141,86131487908,86139452100,0xa06eb1462113,0xa06eb1c328c3,86138075844,0x3ac5187c4a993b2,0x758a310f9f13,0xeb15ca8c4]
def ns8_16 := numRows 1 0 [(989654 * 2^60 + 0x28c3e24ec838450),19302,0x3ac572a30f893e2,0x3ac51887cf893f2,0x503758a30f89532,0x3c6758a30f89972,20534,0x3ac51887cf89a32,20534,0xeb15ca8c4,20534,31668933,19302,42056805,42060645,0x3ac5187c4e19b42,0x758a310f9f13,0xeb15ca8c4,31668933,19302,0x3c6758a30f89b72,0x3ac51887cf89bf2,0x503758a30f89c32,0x4b6758a30f89ef2,0xa072d9d628c3,0x503758a30fd9f12,0x758a310fa113,0xeb15ca8c4,31668933,19302,0x758a311221f3,0xeb14623e4,0xeb1462464,0xeb1462484,0xeb15228c4,30813077,30813717,30814501,30814597,30815397,30816117,30816357,31668933,15798,16662,17366,18262,18438,18934,19302,19654,20534,42057141,86131487908,86139452100,0x758a312323e3,0xeb15ca8c4,31668933,19302,0xa06eb1462463,0x758a312b2483,0xeb15ca8c4,31668933,19302,0x78ceb14624a3,0x758ae5462533,0xa06eb1462563,0x96ceb14628a3,86140205764,0xa06eb14da8c3,0xeb15caa44,31668933,19302,0xeb15eab94,30813717,30813813,30814501,30814597,30815141,30815397,30816357,31668933,15798,16662,17366,18262,18934,19126,19302,19654,20534,42057141,0xeb173ae14,31668933,19302,86131486324,0xeb18c3124,31668933,19302,86131487108,86131487652,0xf19d634a4,19302,86131488628,0xf19d63864,19302,80964106884,86131980996,32357477,15894,16662,16838,17366,18262,18438,18934,19126,19302,19654,20534,39534005,34488597,19302,42058181,42058469,39535573,37766997,19302]
def ns8_17 := numRows 1 0 [(1314368 * 2^60 + 0x3ac5187c4838450),39176693,19302,42060469,39570277,19334,19398,19494,19654,19990,20534,42060661,42060677,42060741,40619205,42061173,42061333,42061541,86140206516,0xa06eb15caa43,0xa06eb1a52b93,86132341444,42060277,42060645,0xa06f19d634a3,42060645,0xa0727de33ac3,42060469,86139849204,42060645,0x503758ae5462112,86132341444,42060645,0x503758e194621f2,86132341444,42059605,42060645,0x503758e195ca8c2,86138075844,0xa06f19d63863,42060645,0xa071d5e33ac3,42059781,86138439508,42060645,(641 * 2^60 + 0xbac51887cf89271),0xa06eb15ca8c3,86132341444,42060645,(641 * 2^60 + 0xbc6758a30f89351),42058005,42058709,42060645,(641 * 2^60 + 0xc11758a310f9f11),42058709,0x503822eb15ca8c2,42058709,0xa07045e33ac3,42058181,42058709,86135161108,42060645,86140208084,(1314262 * 2^60 + 0x28c3e241c328470),(1314262 * 2^60 + 0x28c3e241c328490),(1314262 * 2^60 + 0x28c3e241c3284b0),(962886 * 2^60 + 0x1f120e1bc3284f0),0x3ac5187c4939072,0x758a31089f13,82440497348,(1257942 * 2^60 + 0x28c3e241c328560),(1314262 * 2^60 + 0x28c3e241c378650),(470 * 2^60 + 0x28c3e249c8387e1),0x758a31089f13,0xeb15228c4,32357061,19654,42057141,(470 * 2^60 + 0x28c3e241c4807f1),0x3ac5187c4939072,0x758a31089f13,82440497348,(470 * 2^60 + 0x28c4227c4838801),(470 * 2^60 + 0x28c3e249c838811),(641 * 2^60 + 0xbac5187c4838901),(470 * 2^60 + 0x28c3e241c5489b1),0x3ac5187c4939072,0x758a31089f13,82440497348,(470 * 2^60 + 0x28c3e249c838a41),(641 * 2^60 + 0xbac5187c4838a91),(470 * 2^60 + 0x28c3e241c708d81),0x3ac5187c4939072,0x758a31089f13,82440497348,(470 * 2^60 + 0x28c3e249c838da1),(641 * 2^60 + 0xbac5187c4838e11),(614 * 2^60 + 0x3ac5187c4839061),0x503998eb1461f12,(470 * 2^60 + 0x28c3e24d4939071),0x758a30f893a3,0x758a30f893b3,0x758a30f89a33,20534,0x758a30f89b43,0x758a31089f13,0xeb14621f4,0xeb14623e4,0xeb1462454,0xeb1462484,0xeb15228c4,30813077,30813717,30813781,30814501,30815397,30816357,31668933,15798,16662,17062,17190,17366,18262,18934,19302,19654,20534]
def ns8_18 := numRows 1 0 [(1314262 * 2^60 + 0x2b93e249c838650),86131487908,86139452100,0xa06eb14621f3,0xa06eb1c328c3,86138075844,0x3ac518844f89352,82440497348,0x3ac5187c4a493b2,0x758a31089f13,82440497348,0x3ac518844f89442,0x503758a30f89492,0x3ac518844f89a32,20534,82440497348,42060997,0x3ac5187c4de9b42,0x758a31089f13,82440497348,0x3ac518844f89b62,0x503758a30f89bd2,0x4cc758a30f89f02,0xa07331d628c3,0x3ac51887d089f12,0xeb1462244,0xeb14623e4,0xeb1462454,0xeb1462484,0xeb15228c4,30813077,30813717,30814501,30814565,30815397,30816181,30816357,31668933,15798,16662,17366,18262,18662,18934,19302,19654,20534,86131485588,86131487908,86139452100,0x998eb14621f3,0x758a3122a3e3,82440497348,0xa06eb1462453,0x758a3128a483,82440497348,0xa06eb1462513,0x998eb1462873,0x7b6eb15228c3,19654,42057141,82440498068,82440498708,82440499492,82440500388,86131488692,82440501348,82440501940,42060997,82441353924,40254901,40255765,42058533,40256469,40257365,40258037,40258405,40291525,19686,19734,19830,20102,20534,42061013,42061029,86140927412,0xa07331d62b93,0xa07331d634a3,0xa073324fbac3,0x503758a91462112,86131487012,86131488868,86140926660,0x503998eb14621f2,0x503998eb1c328c2,0xa073323abac3,(641 * 2^60 + 0xbac548a30f89271),86131486228,86136240836,42060997,(641 * 2^60 + 0xbac518844f89351),0xa07331d628c3,(641 * 2^60 + 0xc11758a31089f11),42058709,0x503999045d628c2,86140928980,(1314262 * 2^60 + 0x28c3e24d4939070),0x503758a310f9f12,0xa06eb15ca8c3,86132341444,42060645,(641 * 2^60 + 0xbac518844f89351),0xa07331d628c3,(641 * 2^60 + 0xbac51887d089f11),0xa06eb15ca8c3,86132341444,42060645,0x503998eb14621f2,0x503998eb15ca8c2,0xa07331e33ac3,86140930916,86141291716,(0x758a30f8 * 2^60 + 0x90708a058028010),(326 * 2^60 + 0x1f134641c328452),0xeb1461f15,30812422,30813078,38779590]
def ns8_19 := numRows 1 0 [(0x758a30f9 * 2^60 + 0x9070ca114028010),76602026181,0x758a30f89094,0x822eb1461f14,0x3ac5187c4838693,0x3ac572a30f89073,31668934,(493 * 2^60 + 0xbac5187c4838652),(962886 * 2^60 + 0x1f120e194228061),0x822eb1461f14,(962886 * 2^60 + 0x1f120e194228071),76602026181,(962898 * 2^60 + 0x28c3e241c228161),32357062,19655,(962898 * 2^60 + 0x28c3e241c228241),(962908 * 2^60 + 0xa8c3e241c228391),(667896 * 2^60 + 0x9a320e1942283e1),(0xf6dd6 * 2^60 + 0x28c3e241c2b8451),(326 * 2^60 + 0x1f134641c3f0652),0x4cc758a30f89063,0x28c3e268c939073,0x7b6a30f898c4,0x5187c4d21a34,0xa31089f15,32352454,19655,0x758a30f89a44,20535,0x998eb1461f04,0x758a41461f14,30812742,30813142,30813782,30814566,30815222,30816182,30816950,19655,20535,32357062,17191,19175,19655,19671,19687,19831,20103,20487,34127286,18263,19655,0xeb15caa45,0xeb15eab95,32357062,19655,82440500389,79422143173,0x758a91462114,30814502,32357062,19655,0x8eaeb15228c4,76603570885,18663,40257366,0x3ac548a30f89273,30813718,32357062,19655,0x411758a91461f13,69892684485,17063,40255766,(470 * 2^60 + 0x2b95187c48387e2),(470 * 2^60 + 0x2b9548a30f89072),0xeb15eab95,32357062,19655,0xf6de33ac5,40258406,40619206,42061174,(962898 * 2^60 + 0x28c3e249c838651),0x3ac548a31089f13,0x7b6eb15228c4,82442042053,86140927413,(0x758a30f8 * 2^60 + 0x9070ca114028020),(962898 * 2^60 + 0x28c3e241c328451),32357062,19655,(0x758a30f8 * 2^60 + 0x9070ca114028030),(962898 * 2^60 + 0x28c3e241c328451),32357062,19655,(0x758a30f8 * 2^60 + 0x9070ca114050050),(962886 * 2^60 + 0x1f120e1942280d1),(962886 * 2^60 + 0x1f120e194228111),(962886 * 2^60 + 0x1f120e194228161),0x503758a30f89073,(962886 * 2^60 + 0x1f120e1942282a1),(962886 * 2^60 + 0x1f120e194278451),(470 * 2^60 + 0x28c3e241c348652),0x3ac5187c48387e3,0x3ac5187c48387f3,0x3ac5187c48389b3,0x3ac5187c4838d83,0x3ac5187c4849073,0x758a30f89274,0x758a30f89354,0x758a30f893b4,0x758a30f89a34,20535,0x758a30f89b44,0x758a30f99f14,0xeb1462115,0xeb14621f5,0xeb14623e5,0xeb1462485,0xeb14828c5,30812742,30813078,30813718,30814502,30815398,30816358,31668934]
def ns8_20 := numRows 1 0 [(0x7b6eb146 * 2^60 + 0x1f120e194228050),16663,17367,18263,18935,19303,19655,20487,20535,86131484933,86131485589,86139452101,0xa06eb1461f34,0xa071d5d628c4,0x503758a30f89093,0x503822eb1461f13,(641 * 2^60 + 0xbac5187c4838692),(641 * 2^60 + 0xbac572a30f89072),86132341445,(1314285 * 2^60 + 0xbac5187c4838651),(0x822eb146 * 2^60 + 0x1f120e194228060),20535,0x503822eb1461f13,(0x8eaeb146 * 2^60 + 0x1f120e194228070),20535,0xa071d5d628c4,(0x758a9146 * 2^60 + 0x1f120e1942280a0),32357062,19655,(0x758a9146 * 2^60 + 0x1f120e1942280d0),32357062,19655,(0x758a9146 * 2^60 + 0x1f120e194228110),32357062,19655,(0x758a9146 * 2^60 + 0x1f120e194228160),32357062,19655,(641 * 2^60 + 0xbac548a30f89072),86133029573,42060998,(0x758d2946 * 2^60 + 0x1f120e1942281f0),(0x758a9146 * 2^60 + 0x1f120e194228240),(641 * 2^60 + 0xbac548a30f89072),(0x758a9146 * 2^60 + 0x1f120e1942282a0),32357062,19655,(0x93eeb146 * 2^60 + 0x1f120e1942282e0),(0x758ae546 * 2^60 + 0x1f120e194228390),(641 * 2^60 + 0xbac572a30f89072),(0x758a30f8 * 2^60 + 0x9a320e1942283e0),20535,(0x758a9146 * 2^60 + 0x1f120e194278450),32357062,19655,(1257942 * 2^60 + 0x28c3e241c328561),(0xf6dd6 * 2^60 + 0x28c3e241c328571),(641 * 2^60 + 0xbdb758a30f89072),(962886 * 2^60 + 0x1f134641c3f0651),20535,0x758a91461f14,30813078,30813142,30813718,30814502,30815398,32357062,18935,19175,19655,(470 * 2^60 + 0x2a45187c48387f2),32357062,19655,(470 * 2^60 + 0x2a45187c48389b2),32357062,19655,(470 * 2^60 + 0x2a45187c48389c2),(470 * 2^60 + 0x2a45187c4838d82),32357062,19655,(493 * 2^60 + 0xbac5187c4838d92),(470 * 2^60 + 0x28c3e249c838da2),(614 * 2^60 + 0x3ac5187c4839062),0x503998eb1461f13,(470 * 2^60 + 0x28c3e268c939072),20535,0x758a91461f14,30813078,30813718,30813782,30814502,30815398,32357062,16663,17191,18263,18935,19655,0x3ac548a30f89353,32357062,19655,0x3ac548a30f893b3,32357062,19655,0x3ac548a30f893c3,0x3db758a30f898c3,42057142,0x3ac5187c4d21a33,20535,0x758a31089f14,20535,0xeb15228c5,32357062,19655,42057142,42060998,0x503758a30f89a43,0x3ac548a30f89b43,32357062,19655,0x3db758a30f89b53,0x3ac518844f89b63,0x4cc758a30f89f03,0xa07331d628c4,0x3ac548a31089f13,30813078,30813718,30814502]
def ns8_21 := numRows 1 0 [(0x758c5946 * 2^60 + 0x2113e241c328450),30815398,30816182,32357062,16663,18263,18935,19655,0x758a914621f4,32357062,19655,0x758a914623e4,32357062,19655,0x758a91462484,32357062,19655,0x758a91462494,0x7b6eb14624d4,0x998eb1462874,0xa06eb14828c4,0xeb15caa45,30813142,30813718,30813782,30814502,30814566,30815222,30815398,30816358,31668934,15799,16663,17367,18263,18935,19095,19303,19655,20535,0xeb15eab95,32357062,19655,86131485653,0xeb172ae15,32357062,19655,86131486293,0xeb18b3125,32357062,19655,86131487077,86131487733,0xf6dd634a5,19655,86131488693,0xf6dd63865,19655,82440501941,20535,42060998,0xf6de33ac5,19655,32554422,16663,17063,17367,18263,18663,18935,19095,19303,19655,20535,40255766,42058534,40256470,40257366,40258038,42060518,40258406,40291526,19687,19735,19831,20103,20535,42061014,42061030,42061174,42061446,42061830,86134799797,42059606,42060998,0xa06eb15caa44,0xa06eb15eab94,86133029573,42060998,0xa07331d634a4,0xa0727dedbac4,0x503758a91462113,86131487013,86133029573,42060998,0x5038eaeb15228c3,0xa071d5edbac4,42060006,86140929877,(641 * 2^60 + 0xbac548a30f89272),86131486229,86133029573,42060998,(641 * 2^60 + 0xc11758a91461f12),0xa07045edbac4,42058406,86140928277,(1314262 * 2^60 + 0x2b95187c48387e1),(1314262 * 2^60 + 0x2b9548a30f89071),0xa06eb15eab94,86133029573,42060998,0xa06f6de33ac4,86140930917,86141291717,(0xa06eb152 * 2^60 + 0x28c3e249c838650),(641 * 2^60 + 0xbac548a31089f12),0x5037b6eb15228c3]
def ns8_22 := numRows 1 0 [(0xa07331ed * 2^60 + 0xbac5187c4838650)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_0 : keyClosed 8 (keyMem 9 128 ns8_0) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_1 : keyClosed 8 (keyMem 9 128 ns8_1) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_2 : keyClosed 8 (keyMem 9 128 ns8_2) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_3 : keyClosed 8 (keyMem 9 128 ns8_3) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_4 : keyClosed 8 (keyMem 9 128 ns8_4) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_5 : keyClosed 8 (keyMem 9 128 ns8_5) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_6 : keyClosed 8 (keyMem 9 128 ns8_6) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_7 : keyClosed 8 (keyMem 9 128 ns8_7) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_8 : keyClosed 8 (keyMem 9 128 ns8_8) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_9 : keyClosed 8 (keyMem 9 128 ns8_9) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_10 : keyClosed 8 (keyMem 9 128 ns8_10) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_11 : keyClosed 8 (keyMem 9 128 ns8_11) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_12 : keyClosed 8 (keyMem 9 128 ns8_12) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_13 : keyClosed 8 (keyMem 9 128 ns8_13) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_14 : keyClosed 8 (keyMem 9 128 ns8_14) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_15 : keyClosed 8 (keyMem 9 128 ns8_15) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_16 : keyClosed 8 (keyMem 9 128 ns8_16) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_17 : keyClosed 8 (keyMem 9 128 ns8_17) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_18 : keyClosed 8 (keyMem 9 128 ns8_18) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_19 : keyClosed 8 (keyMem 9 128 ns8_19) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_20 : keyClosed 8 (keyMem 9 128 ns8_20) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_21 : keyClosed 8 (keyMem 9 128 ns8_21) := num_page_ok validKey7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn8_22 : keyClosed 8 (keyMem 9 1 ns8_22) := num_page_ok validKey7 (by decide +kernel)
def book8 := (splitKey (ns8_11.headD 0) (splitKey (ns8_5.headD 0) (splitKey (ns8_2.headD 0) (splitKey (ns8_1.headD 0) (keyMem 9 128 ns8_0) (keyMem 9 128 ns8_1)) (splitKey (ns8_3.headD 0) (keyMem 9 128 ns8_2) (splitKey (ns8_4.headD 0) (keyMem 9 128 ns8_3) (keyMem 9 128 ns8_4)))) (splitKey (ns8_8.headD 0) (splitKey (ns8_6.headD 0) (keyMem 9 128 ns8_5) (splitKey (ns8_7.headD 0) (keyMem 9 128 ns8_6) (keyMem 9 128 ns8_7))) (splitKey (ns8_9.headD 0) (keyMem 9 128 ns8_8) (splitKey (ns8_10.headD 0) (keyMem 9 128 ns8_9) (keyMem 9 128 ns8_10))))) (splitKey (ns8_17.headD 0) (splitKey (ns8_14.headD 0) (splitKey (ns8_12.headD 0) (keyMem 9 128 ns8_11) (splitKey (ns8_13.headD 0) (keyMem 9 128 ns8_12) (keyMem 9 128 ns8_13))) (splitKey (ns8_15.headD 0) (keyMem 9 128 ns8_14) (splitKey (ns8_16.headD 0) (keyMem 9 128 ns8_15) (keyMem 9 128 ns8_16)))) (splitKey (ns8_20.headD 0) (splitKey (ns8_18.headD 0) (keyMem 9 128 ns8_17) (splitKey (ns8_19.headD 0) (keyMem 9 128 ns8_18) (keyMem 9 128 ns8_19))) (splitKey (ns8_21.headD 0) (keyMem 9 128 ns8_20) (splitKey (ns8_22.headD 0) (keyMem 9 128 ns8_21) (keyMem 9 1 ns8_22))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem validKey8 : keyClosed 8 book8 := (splitKey_ok (splitKey_ok (splitKey_ok (splitKey_ok kn8_0 kn8_1) (splitKey_ok kn8_2 (splitKey_ok kn8_3 kn8_4))) (splitKey_ok (splitKey_ok kn8_5 (splitKey_ok kn8_6 kn8_7)) (splitKey_ok kn8_8 (splitKey_ok kn8_9 kn8_10)))) (splitKey_ok (splitKey_ok (splitKey_ok kn8_11 (splitKey_ok kn8_12 kn8_13)) (splitKey_ok kn8_14 (splitKey_ok kn8_15 kn8_16))) (splitKey_ok (splitKey_ok kn8_17 (splitKey_ok kn8_18 kn8_19)) (splitKey_ok kn8_20 (splitKey_ok kn8_21 kn8_22)))))
def ns9_0 := numRows 1 0 [(470 * 2^60 + 0x28c3e241c228160),(326 * 2^60 + 0x1f134641c328450),0xf6d461f13,30813076,30815396,38779588,0xeb1462113,0xeb14621f3,0xeb1c328c3,37403332,0x758a30f89272,0x758a30f89352,0x822eb1461f12,17365,0x3ac5187c49a9071,0x758a310f9f12,0xeb15ca8c3,31668932,19301,(470 * 2^60 + 0x28c3e249c838650),0x758a31089f12,82440497347,(962886 * 2^60 + 0x1f120e1140b0010),(326 * 2^60 + 0x1f134641c328451),0xeb1461f14,15798,30813077,30815397,38779589,0xeb1462114,0xeb14621f4,0xeb1c328c4,37403333,0x758a30f89273,0x758a30f89353,0x822eb1461f13,17366,0x3ac5187c49a9072,0x758a310f9f13,0xeb15ca8c4,31668933,19302,(470 * 2^60 + 0x28c3e249c838651),0x758a31089f13,82440497348,(962886 * 2^60 + 0x1f120e194228020),(962886 * 2^60 + 0x1f120e194228030),(962886 * 2^60 + 0x1f120e194228050),(962886 * 2^60 + 0x1f120e1942280a0),(962886 * 2^60 + 0x1f120e1942280d0),(962886 * 2^60 + 0x1f120e194228110),(962886 * 2^60 + 0x1f120e194228160),0x503758a30f89072,(962886 * 2^60 + 0x1f120e1942282a0),(962886 * 2^60 + 0x1f120e194278450),(470 * 2^60 + 0x28c3e241c3f0651),0x3ac5187c48387f2,0x3ac5187c48389b2,0x3ac5187c4838d82,0x3ac5187c4939072,0x758a30f89353,0x758a30f893b3,0x758a30f89a33,20534,0x758a30f89b43,0x758a31089f13,0xeb14621f4,0xeb14623e4,0xeb1462484,0xeb15228c4,30813077,30813717,30814501,30815397,30816357,31668933,15798,16662,17366,18262,18934,19302,19654,20534,42057141,86131485588,86131487908,86139452100,0xa06eb1462113,0xa06eb14621f3,0xa06eb1c328c3,86138075844,0x503758a30f89272,0x503758a30f89352,0x503822eb1461f12,42058709,(641 * 2^60 + 0xbac5187c49a9071),0x503758a310f9f12,0xa06eb15ca8c3,86132341444,42060645,(1314262 * 2^60 + 0x28c3e249c838650),0x503758a31089f12,0xa07331d628c3,(0x758a30f8 * 2^60 + 0x9070ca114010010),(962886 * 2^60 + 0x1f120e194228031),(962886 * 2^60 + 0x1f120e194228051),(962886 * 2^60 + 0x1f120e1942280a1),(962886 * 2^60 + 0x1f120e1942280d1),(962886 * 2^60 + 0x1f120e194228111),(962886 * 2^60 + 0x1f120e194228161),0x503758a30f89073,(962886 * 2^60 + 0x1f120e1942282a1),(962886 * 2^60 + 0x1f120e194278451),(470 * 2^60 + 0x28c3e241c3f0652),0x3ac5187c48387f3,0x3ac5187c48389b3,0x3ac5187c4838d83,0x3ac5187c4939073,0x758a30f89354,0x758a30f893b4,0x758a30f89a34,20535,0x758a30f89b44,0x758a31089f14,0xeb14621f5,0xeb14623e5,0xeb1462485]
def ns9_1 := numRows 1 0 [(0x758a9146 * 2^60 + 0x1f120e194228010),30813078,30813718,30814502,30815398,30816358,31668934,15799,16663,17367,18263,18935,19303,19655,20535,42057142,86131485589,86131487909,86139452101,0xa06eb1462114,0xa06eb14621f4,0xa06eb1c328c4,86138075845,0x503758a30f89273,0x503758a30f89353,0x503822eb1461f13,42058710,(641 * 2^60 + 0xbac5187c49a9072),0x503758a310f9f13,0xa06eb15ca8c4,86132341445,42060646,(1314262 * 2^60 + 0x28c3e249c838651),0x503758a31089f13,0xa07331d628c4,(0xa06eb146 * 2^60 + 0x1f120e194228020),(0xa06eb146 * 2^60 + 0x1f120e194228030),(0xa06eb146 * 2^60 + 0x1f120e194228050),(0xa06eb146 * 2^60 + 0x1f120e1942280a0),(0xa06eb146 * 2^60 + 0x1f120e1942280d0),(0xa06eb146 * 2^60 + 0x1f120e194228110),(0xa06eb146 * 2^60 + 0x1f120e194228160),(0xa06eb146 * 2^60 + 0x1f120e1942282a0),(0xa06eb146 * 2^60 + 0x1f120e194278450),(1314262 * 2^60 + 0x28c3e241c3f0651),(641 * 2^60 + 0xbac5187c48387f2),(641 * 2^60 + 0xbac5187c48389b2),(641 * 2^60 + 0xbac5187c4838d82),(641 * 2^60 + 0xbac5187c4939072),0x503758a30f89353,0x503758a30f893b3,0x503758a30f89a33,0x503758a30f89b43,0x503758a31089f13,0xa06eb14621f4,0xa06eb14623e4,0xa06eb1462484,0xa06eb15228c4,86131485589,86131486229,86131487013,86131487909,86131488869,86132341445,42057142,42058006,42058710,42059606,42060278,42060646,42060998,(0x503758a30f8 * 2^60 + 0x9070ca114028010),(0xa06eb152 * 2^60 + 0x28c3e241c328451),86133029574,42060999]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn9_0 : keyClosed 9 (keyMem 9 128 ns9_0) := num_page_ok validKey8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem kn9_1 : keyClosed 9 (keyMem 9 75 ns9_1) := num_page_ok validKey8 (by decide +kernel)
def book9 := (splitKey (ns9_1.headD 0) (keyMem 9 128 ns9_0) (keyMem 9 75 ns9_1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 90000000 in
theorem validKey9 : keyClosed 9 book9 := (splitKey_ok kn9_0 kn9_1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem boundAtlas (k : Nat) (dest : List Nat → Bool) (down : closed k dest)
    (checks : (roots (k+1)).all (verifyStep k dest) = true) :
    ¬ ∃ C : Circuit, FanInTwo C ∧ C.size ≤ k+1 ∧ ∀ i j : Fin 6,
      C.eval (List.ofFn fun x : Fin 6 => decide (x = i ∨ x = j)) =
        (270550957 : Nat).testBit (6 * min i.val j.val + max i.val j.val) := by
  rintro ⟨C,hC,hs,hr⟩
  refine coreLive (E.map twoRow) 6 ?_ (E.map (twoGoal 270550957)) true (k+1) 241 G MK I
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ C (fun g hg => ⟨hC g hg, by simp⟩) hs ?_
  · intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    simp [twoRow]
  · intro l hm hn hl
    have hv : viable (k+1) l := ⟨hn,hl⟩
    have hm : l ∈ roots (k+1) := List.mem_filter.mpr ⟨hm,passes_of hv⟩
    exact verify_edge down (List.all_eq_true.mp checks l hm) hv
  · rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact hr p.1 p.2

end PEqualNP.Outside.L_meta_60710.Aux

set_option maxRecDepth 200000 in
set_option maxHeartbeats 90000000 in
theorem PEqualNP.Outside.L_meta_60710 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270550957 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  apply PEqualNP.Outside.L_meta_60710.Aux.boundAtlas 9 (PEqualNP.Outside.L_meta_60710.Aux.acceptKey PEqualNP.Outside.L_meta_60710.Aux.book9) (PEqualNP.Outside.L_meta_60710.Aux.liftClosed PEqualNP.Outside.L_meta_60710.Aux.validKey9)
  decide +kernel
