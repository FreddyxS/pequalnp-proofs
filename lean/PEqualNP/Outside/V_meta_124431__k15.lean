import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124431__k15_aux

namespace KnownLower

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

theorem build_mono {ops : α → α → Finset α} {goal : α} {k : ℕ} {s t : Finset α}
    (hsub : s ⊆ t) (h : build ops goal k s) : build ops goal k t := by
  induction k generalizing s t with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩

def liveChain (ops : α → α → Finset α) (goal : α) : List (α × α × α) → Finset α → Prop
  | [], s => s = {goal}
  | (a, b, z) :: gs, s =>
    a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ ops a b ∧ z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ liveChain ops goal gs (insert z rest)

theorem compress_chain {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ ∃ s ⊆ available, liveChain ops goal gs s := by
  induction k generalizing available with
  | zero =>
    exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨gs, hlen, s, hs, hrun⟩ := ih skip
      exact ⟨gs, Nat.le_succ_of_le hlen, s, hs, hrun⟩
    · obtain ⟨gs, hlen, t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨gs, Nat.le_succ_of_le hlen, t, sub, hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨(a, b, z) :: gs, Nat.succ_le_succ hlen, s, hs,
          by simp [s], by simp [s], hab, hz, fun h => hzout (hs h), rest, rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem chain_to_build {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : build ops goal gs.length s := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [build, h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, _, rest, hs, tail⟩
    refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ (ih tail)⟩
    intro u hu
    rw [hs]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

theorem chain_card {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : s.card ≤ gs.length + 1 := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, _, hout, rest, rfl, tail⟩
    have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
    have htail := ih tail
    rw [Finset.card_insert_of_notMem hzrest] at htail
    have h₁ := Finset.card_insert_le a (insert b rest)
    have h₂ := Finset.card_insert_le b rest
    simp only [List.length_cons]
    omega

theorem chain_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {gs : List (α × α × α)} {s : Finset α} (h : liveChain ops goal gs s) : ∃ w ∈ s, D w := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, _, hz, _, rest, rfl, tail⟩
    obtain ⟨w, hw, hD⟩ := ih tail
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops a b w hz hD with h | h
      · exact ⟨a, ha, h⟩
      · exact ⟨b, hb, h⟩
    · exact ⟨w, by simp [hw], hD⟩

theorem swap_two {ops : α → α → Finset α} {goal : α}
    {g₁ g₂ : α × α × α} {gs : List (α × α × α)} {s₀ : Finset α}
    (h : liveChain ops goal (g₁ :: g₂ :: gs) s₀)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (g₂ :: g₁ :: gs) s₀ ∨ build ops goal (gs.length + 1) s₀ := by
  rcases g₁ with ⟨a₁, b₁, z₁⟩
  rcases g₂ with ⟨a₂, b₂, z₂⟩
  rcases h with ⟨ha₁, hb₁, hab₁, hz₁, hout₁, rest₁, hs₀,
                 ha₂, hb₂, hab₂, hz₂, hout₂, rest₂, hs₁, tail⟩
  dsimp only at h1 h2
  have hz₁_r₂ : z₁ ∈ rest₂ := by
    have hm : z₁ ∈ insert a₂ (insert b₂ rest₂) := hs₁ ▸ Finset.mem_insert_self z₁ rest₁
    rcases Finset.mem_insert.mp hm with h | hm
    · exact absurd h.symm h1
    · rcases Finset.mem_insert.mp hm with h | hm
      · exact absurd h.symm h2
      · exact hm
  let core := rest₂.erase z₁
  have hcore_eq : insert z₁ core = rest₂ := Finset.insert_erase hz₁_r₂
  have hz₁_core : z₁ ∉ core := Finset.notMem_erase z₁ rest₂
  have hz₁_r₁ : z₁ ∉ rest₁ := fun hm => hout₁ (hs₀ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hr₁ : rest₁ = insert a₂ (insert b₂ core) := by
    ext u
    by_cases hu : u = z₁
    · subst hu
      simp [hz₁_r₁, h1.symm, h2.symm, hz₁_core]
    · have hmem : u ∈ insert z₁ rest₁ ↔ u ∈ insert a₂ (insert b₂ (insert z₁ core)) := by
        rw [hcore_eq, hs₁]
      simp [hu] at hmem
      simpa using hmem
  by_cases hz₂_s₀ : z₂ ∈ s₀
  · right
    refine Or.inr ⟨a₁, ha₁, b₁, hb₁, hab₁, z₁, hz₁, build_mono ?_ (chain_to_build tail)⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_of_mem hz₂_s₀
    · rw [← hcore_eq] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u s₀
      · rw [hs₀, hr₁]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))))
  · left
    have hs₀' : s₀ = insert a₂ (insert b₂ (insert a₁ (insert b₁ core))) := by
      rw [hs₀, hr₁]
      ext u; simp [or_left_comm]
    have ha₂_s₀ : a₂ ∈ s₀ := by rw [hs₀']; simp
    have hb₂_s₀ : b₂ ∈ s₀ := by rw [hs₀']; simp
    have hz₁_ne_z₂ : z₁ ≠ z₂ := fun heq => hout₂ (heq ▸ Finset.mem_insert_self z₁ rest₁)
    have hs₁' : insert z₂ (insert a₁ (insert b₁ core)) = insert a₁ (insert b₁ (insert z₂ core)) := by
      ext u; simp [or_left_comm]
    have hz₁_out' : z₁ ∉ insert z₂ (insert a₁ (insert b₁ core)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | hm
      · exact hz₁_ne_z₂ h
      · exact hout₁ (hs₀' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    refine ⟨ha₂_s₀, hb₂_s₀, hab₂, hz₂, hz₂_s₀, insert a₁ (insert b₁ core), hs₀',
            by rw [hs₁']; simp, by rw [hs₁']; simp, hab₁, hz₁, hz₁_out', insert z₂ core, hs₁', ?_⟩
    have hs₂' : insert z₁ (insert z₂ core) = insert z₂ rest₂ := by
      rw [← hcore_eq, Finset.insert_comm]
    simpa only [hs₂'] using tail

def chainOrd (key : α → ℕ) : ℕ → List (α × α × α) → Prop
  | _, [] => True
  | last, (a, b, z) :: gs =>
    (key a = last ∨ key b = last ∨ last ≤ key z) ∧ chainOrd key (key z) gs

def invCount (key : α → ℕ) : List (α × α × α) → ℕ
  | [] => 0
  | g :: gs => (gs.filter (fun h => decide (key h.2.2 < key g.2.2))).length + invCount key gs

theorem invCount_swap_lt (key : α → ℕ) (pre suf : List (α × α × α)) (g₁ g₂ : α × α × α)
    (hlt : key g₂.2.2 < key g₁.2.2) :
    invCount key (pre ++ g₂ :: g₁ :: suf) < invCount key (pre ++ g₁ :: g₂ :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, invCount, List.filter_cons]
    have h1 : decide (key g₂.2.2 < key g₁.2.2) = true := decide_eq_true hlt
    have h2 : decide (key g₁.2.2 < key g₂.2.2) = false := decide_eq_false (by omega)
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, invCount]
    have hperm : (xs ++ g₂ :: g₁ :: suf).Perm (xs ++ g₁ :: g₂ :: suf) :=
      List.Perm.append_left xs (List.Perm.swap g₁ g₂ suf)
    have hlen : ((xs ++ g₂ :: g₁ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length =
                ((xs ++ g₁ :: g₂ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length :=
      (hperm.filter _).length_eq
    omega

theorem swap_in_chain {ops : α → α → Finset α} {goal : α}
    (pre : List (α × α × α)) (g₁ g₂ : α × α × α) (suf : List (α × α × α)) {s : Finset α}
    (h : liveChain ops goal (pre ++ g₁ :: g₂ :: suf) s)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (pre ++ g₂ :: g₁ :: suf) s ∨ build ops goal (pre.length + suf.length + 1) s := by
  induction pre generalizing s with
  | nil =>
    simpa using swap_two h h1 h2
  | cons g pre ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, hout, rest, hs, tail⟩
    rcases ih tail with hswap | hshort
    · exact Or.inl ⟨ha, hb, hab, hz, hout, rest, hs, hswap⟩
    · right
      have hlen : ((a, b, z) :: pre).length + suf.length + 1 = (pre.length + suf.length + 1) + 1 := by
        simp; omega
      rw [hlen]
      refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ hshort⟩
      intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

omit [DecidableEq α] in
theorem find_violation (key : α → ℕ) (last : ℕ) (gs : List (α × α × α))
    (hstart : ∀ g gs', gs = g :: gs' → key g.1 = last ∨ key g.2.1 = last ∨ last ≤ key g.2.2) :
    chainOrd key last gs ∨
    ∃ pre g₁ g₂ suf, gs = pre ++ g₁ :: g₂ :: suf ∧
      key g₂.1 ≠ key g₁.2.2 ∧ key g₂.2.1 ≠ key g₁.2.2 ∧ key g₂.2.2 < key g₁.2.2 := by
  induction gs generalizing last with
  | nil => exact Or.inl trivial
  | cons g₁ rest ih =>
    have hg₁ := hstart g₁ rest rfl
    cases rest with
    | nil => exact Or.inl ⟨hg₁, trivial⟩
    | cons g₂ suf =>
      by_cases hok : key g₂.1 = key g₁.2.2 ∨ key g₂.2.1 = key g₁.2.2 ∨ key g₁.2.2 ≤ key g₂.2.2
      · rcases ih (key g₁.2.2) (fun g gs' heq => by cases heq; exact hok) with hord | ⟨pre, a, b, s', heq, h1, h2, hlt⟩
        · exact Or.inl ⟨hg₁, hord⟩
        · exact Or.inr ⟨g₁ :: pre, a, b, s', by simp [heq], h1, h2, hlt⟩
      · push_neg at hok
        exact Or.inr ⟨[], g₁, g₂, suf, rfl, hok.1, hok.2.1, hok.2.2⟩

theorem normalize_aux {ops : α → α → Finset α} {goal : α} (key : α → ℕ) (av : Finset α) :
    ∀ (m inv : ℕ) (gs : List (α × α × α)) (s : Finset α),
      gs.length ≤ m → invCount key gs ≤ inv → s ⊆ av → liveChain ops goal gs s →
      ∃ gs' : List (α × α × α), gs'.length ≤ m ∧ chainOrd key 0 gs' ∧
        ∃ s' ⊆ av, liveChain ops goal gs' s' := by
  intro m
  induction m with
  | zero =>
    intro inv gs s hlen _ hsub hrun
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], Nat.le_refl 0, trivial, s, hsub, hrun⟩
  | succ m ihm =>
    intro inv
    induction inv with
    | zero =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · exfalso
        have hpos : 0 < invCount key (pre ++ g₁ :: g₂ :: suf) :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (invCount_swap_lt key pre suf g₁ g₂ hlt)
        omega
    | succ inv ihi =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · have hne1 : g₂.1 ≠ g₁.2.2 := fun heq => h1 (congrArg key heq)
        have hne2 : g₂.2.1 ≠ g₁.2.2 := fun heq => h2 (congrArg key heq)
        rcases swap_in_chain pre g₁ g₂ suf hrun hne1 hne2 with hswap | hshort
        · have hlt' := invCount_swap_lt key pre suf g₁ g₂ hlt
          have hlen' : (pre ++ g₂ :: g₁ :: suf).length ≤ m + 1 := by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          exact ihi (pre ++ g₂ :: g₁ :: suf) s hlen' (by omega) hsub hswap
        · have hbm : build ops goal m av := by
            have hle : pre.length + suf.length + 1 ≤ m := by
              simp only [List.length_append, List.length_cons] at hlen; omega
            have hb1 : build ops goal (pre.length + suf.length + 1) av := build_mono hsub hshort
            clear hshort hsub hrun hlen ihm ihi hinv h1 h2 hlt hne1 hne2
            induction hle with
            | refl => exact hb1
            | step _ ih => exact Or.inl ih
          obtain ⟨gs', hlen', s', hsub', hrun'⟩ := compress_chain hbm
          obtain ⟨gs'', hlen'', hord'', s'', hsub'', hrun''⟩ :=
            ihm (invCount key gs') gs' s' hlen' (Nat.le_refl _) hsub' hrun'
          exact ⟨gs'', Nat.le_succ_of_le hlen'', hord'', s'', hsub'', hrun''⟩

theorem normalize_build {ops : α → α → Finset α} {goal : α} (key : α → ℕ)
    {k : ℕ} {av : Finset α} (h : build ops goal k av) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ chainOrd key 0 gs ∧
      ∃ s ⊆ av, liveChain ops goal gs s := by
  obtain ⟨gs, hlen, s, hsub, hrun⟩ := compress_chain h
  exact normalize_aux key av k (invCount key gs) gs s hlen (Nat.le_refl _) hsub hrun

theorem chain_score {ops : α → α → Finset α} {goal : α} (val : α → Nat)
    (sub : ∀ a b, ∀ z ∈ ops a b, val z ≤ val a + val b)
    {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) (hc : s.card = gs.length + 1) :
    val goal ≤ s.sum val := by
  induction gs generalizing s with
  | nil =>
    change s = {goal} at h
    simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, hgate, hout, rest, rfl, tail⟩
    have hz : z ∉ rest := fun hm => hout (by simp [hm])
    have hnext := chain_card tail
    rw [Finset.card_insert_of_notMem hz] at hnext
    simp only [List.length_cons] at hc
    have ha₀ := Finset.card_insert_le a (insert b rest)
    have hb₀ := Finset.card_insert_le b rest
    have ha : a ∉ insert b rest := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at hc
      omega
    have hb : b ∉ rest := by
      intro hm
      rw [Finset.insert_eq_of_mem hm] at ha₀
      rw [Finset.insert_eq_of_mem hm] at hc
      omega
    have ih' := ih tail (by rw [Finset.card_insert_of_notMem hz]; omega)
    rw [Finset.sum_insert hz] at ih'
    rw [Finset.sum_insert ha, Finset.sum_insert hb]
    have hz' := sub a b z hgate
    omega

theorem sum_list_score (val : α → Nat) {ws : List α} (hn : ws.Nodup) :
    ws.toFinset.sum val = (ws.map val).sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ := List.nodup_cons.mp hn
    simp [Finset.sum_insert, hw, ih hws]

end Live

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y].filter (fun z => z != 0 && z != BitVec.allOnes 128)

def sep (x : W) : BitVec 64 := ((x >>> 64) &&& ~~~x).setWidth 64

def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28]

def inputs : List W := rawInputs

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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (64 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (64 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 64, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 128 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {gs : List (W × W × W)} {ws : List W} (h : liveChain basicOps goal gs ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := chain_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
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

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 128 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 128, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 128 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 128 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x &&& y = 0
      · exact .inl h0
      · by_cases h1 : x &&& y = BitVec.allOnes 128
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x ||| y = 0
      · exact .inl h0
      · by_cases h1 : x ||| y = BitVec.allOnes 128
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 128) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 128 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra last : ℕ) (next : ℕ → ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w == a || w == b || r.elem w || (a.toNat != last && b.toNat != last && w.toNat < last) then false
    else
      let v := sep w ||| base
      let wn := w.toNat
      ((v == -1) && next extra wn (w :: r)) ||
      ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) wn (w :: a :: r)) ||
                         ((v ||| sep b == -1) && next (extra - 1) wn (w :: b :: r)))) ||
      ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) wn (w :: a :: b :: r))

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

structure ScorePoints where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def wireScore (q : ScorePoints) (w : W) : Nat :=
  let x := w.toNat
  value6 (x.testBit q.a) (x.testBit q.b) (x.testBit q.c)
    (x.testBit q.d) (x.testBit q.e) (x.testBit q.f)

theorem score_ops (q : ScorePoints) (a b : W) (z : W) (hz : z ∈ basicOps a b) :
    wireScore q z ≤ wireScore q a + wireScore q b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz.1 with rfl | rfl
  · simpa only [wireScore, BitVec.toNat_and, Nat.testBit_and] using value6_and
      (a.toNat.testBit q.a) (a.toNat.testBit q.b) (a.toNat.testBit q.c)
      (a.toNat.testBit q.d) (a.toNat.testBit q.e) (a.toNat.testBit q.f)
      (b.toNat.testBit q.a) (b.toNat.testBit q.b) (b.toNat.testBit q.c)
      (b.toNat.testBit q.d) (b.toNat.testBit q.e) (b.toNat.testBit q.f)
  · simpa only [wireScore, BitVec.toNat_or, Nat.testBit_or] using value6_or
      (a.toNat.testBit q.a) (a.toNat.testBit q.b) (a.toNat.testBit q.c)
      (a.toNat.testBit q.d) (a.toNat.testBit q.e) (a.toNat.testBit q.f)
      (b.toNat.testBit q.a) (b.toNat.testBit q.b) (b.toNat.testBit q.c)
      (b.toNat.testBit q.d) (b.toNat.testBit q.e) (b.toNat.testBit q.f)

def enoughScore (q : ScorePoints) : List W → Nat → Bool
  | [], need => need == 0
  | w :: ws, need =>
    let v := wireScore q w
    if need ≤ v then true else enoughScore q ws (need - v)

theorem enoughScore_of_sum (q : ScorePoints) (ws : List W) (need : Nat)
    (h : need ≤ (ws.map (wireScore q)).sum) : enoughScore q ws need = true := by
  induction ws generalizing need with
  | nil => simp at h; simp [enoughScore, h]
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons] at h
    dsimp only [enoughScore]
    split
    · rfl
    · apply ih; omega

def scorePool : List ScorePoints :=
  [⟨112, 64, 118, 0, 1, 4⟩,
   ⟨82, 88, 106, 3, 1, 4⟩,
   ⟨76, 64, 88, 1, 0, 5⟩,
   ⟨100, 106, 118, 4, 0, 3⟩,
   ⟨94, 106, 112, 4, 1, 3⟩,
   ⟨70, 64, 82, 1, 0, 4⟩]

theorem pool_score : ∀ q ∈ scorePool, wireScore q goal = 3 := by
  intro q hq
  simp only [scorePool, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def scoreGuard (extra : Nat) (ws : List W) : Bool :=
  extra != 0 || scorePool.all (fun q => enoughScore q ws 3)

theorem scoreGuard_ok {n extra : Nat} {ws : List W} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ n) (room : extra + ws.length = n + 1)
    (h : liveChain basicOps goal gs ws.toFinset) : scoreGuard extra ws = true := by
  by_cases he : extra = 0
  · subst extra
    simp only [scoreGuard, ne_eq, bne_self_eq_false, Bool.false_or, List.all_eq_true]
    intro q hq
    apply enoughScore_of_sum
    have hcard := chain_card h
    rw [List.toFinset_card_of_nodup hn] at hcard
    have exactCard : ws.toFinset.card = gs.length + 1 := by
      rw [List.toFinset_card_of_nodup hn]
      omega
    have hsum := chain_score (wireScore q) (score_ops q) h exactCard
    rw [sum_list_score _ hn, pool_score q hq] at hsum
    exact hsum
  · simp [scoreGuard, he]

def optimized : ℕ → ℕ → ℕ → List W → Bool
  | 0, _, _, ws => ws == [goal]
  | 1, _, _, [a] => a == goal
  | 1, _, _, [a, b] => (a &&& b == goal) || (a ||| b == goal)
  | 1, _, _, _ => false
  | 2, _, _, [a] => a == goal
  | 2, _, _, [a, b] => a == goal || b == goal || (a &&& b == goal) || (a ||| b == goal)
  | 2, _, _, [a, b, c] =>
    (a &&& b &&& c == goal) || (a ||| b ||| c == goal) ||
    ((a &&& b) ||| c == goal) || ((a ||| b) &&& c == goal) ||
    ((a &&& c) ||| b == goal) || ((a ||| c) &&& b == goal) ||
    ((b &&& c) ||| a == goal) || ((b ||| c) &&& a == goal)
  | 2, _, _, _ => false
  | k + 3, extra, last, ws => scoreGuard extra ws && (ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra last (optimized (k + 2)) a b r))

theorem dispatch_complete {k extra last : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hna : z ≠ a) (hnb : z ≠ b) (hnr : z ∉ r)
    (hord : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat)
    (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) z.toNat (z :: kept) = true) :
    dispatch extra last next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have hordb : (a.toNat != last && b.toNat != last && decide (z.toNat < last)) = false := by
    rcases hord with h | h | h
    · simp [h]
    · simp [h]
    · have : ¬ (z.toNat < last) := by omega
      simp [this]
  have hcond : (z == a || z == b || r.elem z || (a.toNat != last && b.toNat != last && decide (z.toNat < last))) = false := by
    simp [hna, hnb, hnr, hordb]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem chain_one_pair {a b : W} {gs : List (W × W × W)}
    (h : liveChain basicOps goal gs {a, b}) (hab : a ≠ b) (hlen : gs.length ≤ 1) :
    goal ∈ basicOps a b := by
  cases gs with
  | nil =>
    change ({a, b} : Finset W) = {goal} at h
    have hc := congrArg Finset.card h
    rw [Finset.card_pair hab, Finset.card_singleton] at hc
    omega
  | cons g gs' =>
    cases gs' with
    | cons => simp at hlen
    | nil =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      change insert z rest = {goal} at tail
      have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzg ▸ hz
      · rw [ops_swap]; exact hzg ▸ hz

theorem optimized_one {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 1) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 1 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := by
        have hm : a ∈ ({goal} : Finset W) := h ▸ Finset.mem_singleton_self a
        exact Finset.mem_singleton.mp hm
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    have hzg := chain_one_pair h hab hlen
    simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hzg
    simp only [optimized, Bool.or_eq_true, beq_iff_eq]
    exact hzg.1.imp Eq.symm Eq.symm
  | _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem abs_ops {a b z : W} (hz : z ∈ basicOps a b) (w : W) (hw : w ∈ basicOps z a ∨ w ∈ basicOps z b) :
    w = a ∨ w = b ∨ w = (a &&& b) ∨ w = (a ||| b) := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz hw
  rcases hz.1 with rfl | rfl <;> rcases hw with (⟨rfl | rfl, _⟩) | (⟨rfl | rfl, _⟩)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)

theorem optimized_two {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 2) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 2 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a)
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    cases gs with
    | nil =>
      change ({a, b} : Finset W) = {goal} at h
      have hcard := congrArg Finset.card h
      rw [Finset.card_pair hab, Finset.card_singleton] at hcard
      omega
    | cons g gs' =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      have hz_ab : z ∈ basicOps a b := by
        rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rw [ops_swap]; exact hz
      cases gs' with
      | nil =>
        change insert z rest = {goal} at tail
        have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
        have hmem : goal ∈ basicOps a b := hzg ▸ hz_ab
        simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [optimized, Bool.or_eq_true, beq_iff_eq]
        rcases hmem.1 with h1 | h2
        · left; right; exact h1.symm
        · right; exact h2.symm
      | cons g2 gs'' =>
        cases gs'' with
        | cons => simp at hlen
        | nil =>
          have hsub : rest ⊆ {a, b} := by
            intro u hu; rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
          have hcard2 := chain_card tail
          have hzrest : z ∉ rest := fun hm => hout (hsub hm)
          rw [Finset.card_insert_of_notMem hzrest] at hcard2
          simp only [List.length_singleton] at hcard2
          have hrest1 : rest.card = 1 := by
            by_cases he : rest = ∅
            · subst he
              rcases g2 with ⟨u, v, _⟩
              rcases tail with ⟨hu, hv, huv, _⟩
              simp at hu hv
              exact absurd (hu.trans hv.symm) huv
            · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
          rw [hw] at tail hsub
          have hw_ab : w = a ∨ w = b := by
            have := hsub (Finset.mem_singleton_self w); simpa using this
          have hzw : z ≠ w := fun heq => hout (heq ▸ hsub (Finset.mem_singleton_self w))
          have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
          have hres := abs_ops hz_ab goal (hw_ab.elim (fun h => .inl (h ▸ hzg)) (fun h => .inr (h ▸ hzg)))
          simp only [optimized, Bool.or_eq_true, beq_iff_eq]
          rcases hres with h1 | h2 | h3 | h4
          · left; left; left; exact h1.symm
          · left; left; right; exact h2.symm
          · left; right; exact h3.symm
          · right; exact h4.symm
  | [a, b, c], hn, _, h =>
    have hnd1 := List.nodup_cons.mp hn
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun heq => hnd1.1 (by simp [heq])
    have hac : a ≠ c := fun heq => hnd1.1 (by simp [heq])
    have hbc : b ≠ c := fun heq => hnd2.1 (by simp [heq])
    have hlen2 : gs.length = 2 := by
      have hc' := chain_card h
      rw [List.toFinset_card_of_nodup hn] at hc'
      simp at hc'; omega
    match gs, hlen2, h with
    | [(x, y, z), g2], _, h =>
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hcard2 := chain_card tail
      have hzrest : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzrest] at hcard2
      simp only [List.length_singleton] at hcard2
      have hset3 : ([a, b, c] : List W).toFinset = {a, b, c} := by simp
      rw [hset3] at hs hx hy hout
      have hcard3 : ({a, b, c} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hrest1 : rest.card = 1 := by
        have h1 := Finset.card_insert_le x (insert y rest)
        have h2 := Finset.card_insert_le y rest
        rw [← hs, hcard3] at h1
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
      rw [hw] at hs tail
      have hzw : z ≠ w := fun heq => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ Finset.mem_singleton_self w)))
      have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
      have htri : (z ∈ basicOps a b ∧ w = c) ∨ (z ∈ basicOps a c ∧ w = b) ∨ (z ∈ basicOps b c ∧ w = a) := by
        have hwx : w ≠ x := by
          intro heq; subst heq
          have : (insert w (insert y ({w} : Finset W))).card ≤ 2 := by
            rw [Finset.insert_comm, show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le y {w}
          rw [← hs, hcard3] at this; omega
        have hwy : w ≠ y := by
          intro heq; subst heq
          have : (insert x (insert w ({w} : Finset W))).card ≤ 2 := by
            rw [show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le x {w}
          rw [← hs, hcard3] at this; omega
        have hwm : w ∈ ({a, b, c} : Finset W) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hwm
        rcases hwm with rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact absurd rfl hxy
            · exact .inr (.inr ⟨hz, rfl⟩)
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact .inr (.inr ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd rfl hwy
            · exact .inr (.inl ⟨hz, rfl⟩)
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact .inr (.inl ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hwy
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact .inl ⟨hz, rfl⟩
            · exact absurd rfl hwy
          · rcases hy with rfl | rfl | rfl
            · exact .inl ⟨ops_swap _ _ ▸ hz, rfl⟩
            · exact absurd rfl hxy
            · exact absurd rfl hwy
          · exact absurd rfl hwx
      simp only [basicOps, ops, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at htri hzg
      simp only [optimized, Bool.or_eq_true, beq_iff_eq]
      rcases htri with ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ <;>
        (subst hz1; rcases hzg.1 with hzg | hzg)
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr hzg.symm)))))
      · exact .inl (.inl (.inl (.inl (.inr hzg.symm))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inr hzg.symm)))
      · exact .inl (.inl (.inr hzg.symm))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inr hzg.symm)
      · exact .inr hzg.symm
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
  | _ :: _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem optimized_complete (n : ℕ) (ws : List W) (extra last : ℕ) (gs : List (W × W × W))
    (hn : ws.Nodup) (hlen : gs.length ≤ n)
    (room : extra + ws.length = n + 1)
    (hord : chainOrd BitVec.toNat last gs)
    (h : liveChain basicOps goal gs ws.toFinset) :
    optimized n extra last ws = true := by
  induction n generalizing ws extra last gs with
  | zero =>
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [optimized, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact optimized_one hn hlen h
    | succ m =>
      cases m with
      | zero => exact optimized_two hn hlen h
      | succ p =>
        have pass := scoreGuard_ok hn hlen room h
        cases gs with
        | nil =>
          simp only [optimized, pass, Bool.true_and]
          simp [singleton_list hn h]
        | cons g gs' =>
          rcases g with ⟨a, b, z⟩
          rcases h with ⟨ha, hb, hab, hz, hout, needed, hs, tail⟩
          rcases hord with ⟨hg_ord, hgs_ord⟩
          obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
          have go {a b : W} (perm : ws.Perm (a :: b :: r))
              (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b)
              (hord' : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat) :
              dispatch extra last (optimized (p + 2)) a b r = true := by
            obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
            have hzws : z ∉ a :: b :: r := fun hu => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hu))
            have hna : z ≠ a := fun h => hzws (h ▸ List.mem_cons_self)
            have hnb : z ≠ b := fun h => hzws (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
            have hnr : z ∉ r := fun h => hzws (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            have hznew : z ∉ kept := by
              intro hu
              apply hout
              rw [hset]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
            have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
            have hl : liveChain basicOps goal gs' (z :: kept).toFinset := by
              simpa [hfin] using tail
            have hlen' : gs'.length ≤ p + 2 := by simp at hlen; omega
            have hc := chain_card hl
            rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
            have len := perm.length_eq
            simp only [List.length_cons] at len
            apply dispatch_complete (k := p + 2) (extra := extra) (last := last) (optimized (p + 2))
              hop hna hnb hnr hord' hk (by omega) (by omega) (cuts_full hl)
            apply ih _ _ _ gs' hnd hlen' _ hgs_ord hl
            simp; omega
          simp only [optimized, pass, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
          right
          rcases hm with direct | swap
          · exact ⟨(a, b, r), direct, go hp hs hz hg_ord⟩
          · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
              (ops_swap a b ▸ hz) (by rcases hg_ord with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))⟩

def A : Fin 4 → Fin 4 → Bool := fun u v : Fin 4 => (14285 : ℕ).testBit (4 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) := [(0, 0), (0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1)]

def negL : List (Fin 4 × Fin 4) := [(0, 1), (1, 0), (1, 1), (2, 3), (3, 2), (3, 3)]

def samp (k : Fin 128) : Fin 4 × Fin 4 :=
  if k.val < 64 then negL.getD (k.val % 6) (0, 0) else posL.getD (((k.val - 64) / 6) % 10) (0, 0)

theorem input_rows : ∀ k : Fin 128,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 128, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 128) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem inputs_nodup : inputs.Nodup := by decide +kernel


abbrev SearchState := Nat × Nat × List W
def stateResult (d : Nat) (s : SearchState) : Bool := optimized d s.1 s.2.1 s.2.2

def coverNext (d : Nat) (states : List SearchState) (e l : Nat) (ws : List W) : Bool :=
  if (e,l,ws) ∈ states then false else optimized d e l ws

theorem coverNext_eq {d : Nat} {states : List SearchState}
    (h : states.all (fun s => !(stateResult d s)) = true) :
    coverNext d states = optimized d := by
  funext e l ws
  unfold coverNext
  split
  next hm =>
    have hh := List.all_eq_true.mp h (e,l,ws) hm
    change !(optimized d e l ws) = true at hh
    cases hc : optimized d e l ws
    · rfl
    · simp [hc] at hh
  next => rfl

def coverLayer (d : Nat) (s : SearchState) (states : List SearchState) : Bool :=
  scoreGuard s.1 s.2.2 && (s.2.2 == [goal] ||
    (pairs s.2.2).any (fun (a,b,r) => dispatch s.1 s.2.1 (coverNext d states) a b r))

theorem coverResult {k : Nat} {s : SearchState} {states : List SearchState}
    (h : states.all (fun w => !(stateResult (k+2) w)) = true)
    (hl : coverLayer (k+2) s states = false) : stateResult (k+3) s = false := by
  unfold coverLayer at hl
  rw [coverNext_eq h] at hl
  exact hl

def cw0 : W := 0xf00000000000003f0000000000000000
def cw1 : W := 0xf00000000003ffff1041041041041041
def cw2 : W := 0xf03f000fc000003f2082082082082082
def cw3 : W := 0x3ffc00006186186186186186
def cw4 : W := 0xffffc00000008208208208208208
def cw5 : W := 0xfff0000000000000c30c30c30c30c30
def cw6 : W := 0xfc003f0000000005145145145145145
def cw7 : W := 0xfc0000fc0fc00410410410410410
def cw8 : W := 0x3f03f0008a28a28a28a28a28
def cw9 : W := 0xf00000003ffc003f6186186186186186
def cw10 : W := 0xf000ffffc000003f8208208208208208
def cw11 : W := 0xffff00000000003f0c30c30c30c30c30
def cw12 : W := 0xffc003f00000003f5145145145145145
def cw13 : W := 0xf000fc0000fc0fff0410410410410410
def cw14 : W := 0xf00000003f03f03f8a28a28a28a28a28
def cw15 : W := 0xf03f000fc003ffff30c30c30c30c30c3
def cw16 : W := 0xf00000003fffffff71c71c71c71c71c7
def cw17 : W := 0xffc003f00003ffff5145145145145145
def cw18 : W := 0xf03f000ffffc003f6186186186186186
def cw19 : W := 0xffff03ffc000003f71c71c71c71c71c7
def cw20 : W := 0x4104104104104104
def cw21 : W := 0xffc003f03fffffff71c71c71c71c71c7
def cw22 : W := 0x3f0000000000000000000000000
def cw23 : W := 0xffc0ffffc003ffffd34d34d34d34d34d
def cw24 : W := 0xfc00000000000000000000000000000
def cw25 : W := 0xffff03f00003ffff5d75d75d75d75d75
def cw26 : W := 0xffff03ffc003ffff71c71c71c71c71c7
def cw27 : W := 0xfc00000000000000000
def cw28 : W := 0xffc0fff000ffffff5555555555555555
def cw29 : W := 0x3f0000000000000000000
def cw30 : W := 0xffc003f03f03ffffdb6db6db6db6db6d
def cw31 : W := 0xffff000fc000003f2cb2cb2cb2cb2cb2
def cw32 : W := 0x3ffc0fc06186186186186186
def cw33 : W := 0xffffc0000fc08208208208208208
def cw34 : W := 0xfff000000000fc00c30c30c30c30c30
def cw35 : W := 0xf03f000fc0000fff2082082082082082
def cw36 : W := 0xfc003f000000fc05145145145145145
def cw37 : W := 0x3f03ffc08a28a28a28a28a28
def cw38 : W := 0xf000fc0000ffffff1451451451451451
def cw39 : W := 0xffffc0000fc0fc00c30c30c30c30c30
def cw40 : W := 0xfc003fffffc08e38e38e38e38e38
def cw41 : W := 0xfc003f03ffc000071c71c71c71c71c7
def cw42 : W := 0xfffffffc00000008e38e38e38e38e38
def cw43 : W := 0xffffff03f0008a28a28a28a28a28
def cw44 : W := 0xfff00003f03f0008e38e38e38e38e38
def cw45 : W := 0x3ffff0006186186186186186
def cw46 : W := 0xffffc003f0008208208208208208
def cw47 : W := 0xfff00000003f0000c30c30c30c30c30
def cw48 : W := 0xf03f000fc003f03f2082082082082082
def cw49 : W := 0xfc003f00003f0005145145145145145
def cw50 : W := 0xfc0000ffffc00410410410410410
def cw51 : W := 0xf00000003f03ffff9a69a69a69a69a69
def cw52 : W := 0xf000ffffc003ffff9249249249249249
def cw53 : W := 0x3f0000000000000000000000
def cw54 : W := 0xf03f000fffffffff71c71c71c71c71c7
def cw55 : W := 0xfc00000000000000000000000
def cw56 : W := 0xf03ffffffffc003fe38e38e38e38e38e
def cw57 : W := 0x3f0000000000000000000000000000
def cw58 : W := 0xffff000ffffc003f6db6db6db6db6db6
def cw59 : W := 0xffff03fffffc003f71c71c71c71c71c7
def cw60 : W := 0xfc00000000000000000000
def cw61 : W := 0xf03ffc0ffffc0fff6596596596596596
def cw62 : W := 0xf03f000ffffff03febaebaebaebaebae
def cw63 : W := 0xffff00000003ffff1c71c71c71c71c71
def cw64 : W := 0xf03fffffc000003fa28a28a28a28a28a
def cw65 : W := 0xf03ffc0fc0fc0fff2492492492492492
def cw66 : W := 0x1041041041041041
def cw67 : W := 0xfc0fffffffc0000f3cf3cf3cf3cf3cf
def cw68 : W := 0xfff03f03ffc00007df7df7df7df7df7
def cw69 : W := 0x2082082082082082
def cw70 : W := 0xfc0fff03ffc0fc075d75d75d75d75d7
def cw71 : W := 0xfc003f03ffff000fbefbefbefbefbef
def cw72 : W := 0xfc0000000fc00000000000000000000
def cw73 : W := 0xffffff03ffc0fc07df7df7df7df7df7
def cw74 : W := 0xfffffc0000ffffff1c71c71c71c71c71
def cw75 : W := 0xfc00000000000000000000000000
def cw76 : W := 0xfffffffc0fc0fc08e38e38e38e38e38
def cw77 : W := 0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2
def cw78 : W := 0x820820820820820
def cw79 : W := 0xffffc003fffffc08e38e38e38e38e38
def cw80 : W := 0xf03f000fff03f03faaaaaaaaaaaaaaaa
def cw81 : W := 0xfc000003f0000000000000000000000
def cw82 : W := 0xfff03f03ffff000ffffffffffffffff
def cw83 : W := 0xffff00003f03ffff9e79e79e79e79e79
def cw84 : W := 0x8208208208208208
def cw85 : W := 0xfffffffff03f0008e38e38e38e38e38
def cw86 : W := 0xffff000fff03f03faebaebaebaebaeba
def cw87 : W := 0x410410410410410
def cw88 : W := 0xfff00003ffc00006db6db6db6db6db6
def cw89 : W := 0xfc0ffffc0000000d34d34d34d34d34d
def cw90 : W := 0xfff03f0000000005d75d75d75d75d75
def cw91 : W := 0xfc0fff000fc0fc05555555555555555
def cw92 : W := 0xf000000000ffffff1041041041041041
def cw93 : W := 0xffffc0fc00008208208208208208
def cw94 : W := 0xfff000000fc00000c30c30c30c30c30
def cw95 : W := 0xf03f000fc0fc003f2082082082082082
def cw96 : W := 0xfc003f000fc00005145145145145145
def cw97 : W := 0x3ffff0008a28a28a28a28a28
def cw98 : W := 0xfc003ffc0fc06596596596596596
def cw99 : W := 0xf00000003f03ffff1041041041041041
def cw100 : W := 0xffffff0000008208208208208208
def cw101 : W := 0xfff00003f0000000c30c30c30c30c30
def cw102 : W := 0xf03f000fff00003f2082082082082082
def cw103 : W := 0xfc003f03f0000005145145145145145
def cw104 : W := 0xfc003ffc0fc00410410410410410
def cw105 : W := 0x3ffff000ebaebaebaebaebae
def cw106 : W := 0xfffffffc0000e38e38e38e38e38e
def cw107 : W := 0xffffffffc003ffff9e79e79e79e79e79
def cw108 : W := 0xffffffffffc0000efbefbefbefbefbe
def cw109 : W := 0x3f000fc00000000000000000000000
def cw110 : W := 0xffffffffc000003faebaebaebaebaeba
def cw111 : W := 0xfc003f0000000000000000000000000
def cw112 : W := 0xfffffffc0000000df7df7df7df7df7d
def cw113 : W := 0xfc00000000000410410410410410
def cw114 : W := 0x8a28a28a28a28a28
def cw115 : W := 0xf000000fc003ffff1041041041041041
def cw116 : W := 0xffffc00006186186186186186
def cw117 : W := 0xfff000fc00000000c30c30c30c30c30
def cw118 : W := 0xfc003ffc00000005145145145145145
def cw119 : W := 0xfc0fc0fc0fc00410410410410410
def cw120 : W := 0xfff03f0008a28a28a28a28a28
def cw121 : W := 0xf00003f00003ffff1041041041041041
def cw122 : W := 0x3f03ffc00006186186186186186
def cw123 : W := 0xfff03f0000000000c30c30c30c30c30
def cw124 : W := 0xf03f03ffc000003f2082082082082082
def cw125 : W := 0xfff000fc0fc00410410410410410
def cw126 : W := 0x3f03f03f0008a28a28a28a28a28
def cw127 : W := 0xf000fc000003ffff1041041041041041
def cw128 : W := 0xfc003ffc00006186186186186186
def cw129 : W := 0xf000fc003fffffff71c71c71c71c71c7
def cw130 : W := 0xf03ffc0ffffc003f6186186186186186
def cw131 : W := 0xfc0fff03ffc000071c71c71c71c71c7
def cw132 : W := 0xffffc0fc0fc08618618618618618
def cw133 : W := 0xffffc00000000000c30c30c30c30c30
def cw134 : W := 0xf03ffc0fc000003f2082082082082082
def cw135 : W := 0xfc0fff0000000005145145145145145
def cw136 : W := 0xfc003f03f0008a28a28a28a28a28
def cw137 : W := 0xffffffffffc08e38e38e38e38e38
def cw138 : W := 0x3ffc00000000000000000000
def cw139 : W := 0xf000ffffff03ffff9a69a69a69a69a69
def cw140 : W := 0xfffffffff000ebaebaebaebaebae
def cw141 : W := 0xffffffffff03ffff9e79e79e79e79e79
def cw142 : W := 0xffffffffffff000efbefbefbefbefbe
def cw143 : W := 0xffffffffff03f03faebaebaebaebaeba
def cw144 : W := 0xfffffffff03f000df7df7df7df7df7d
def cw145 : W := 0xfffffffffffffc08e38e38e38e38e38
def cw146 : W := 0xf03fffffff03f03faaaaaaaaaaaaaaaa
def cw147 : W := 0xfc0ffffff03f000db6db6db6db6db6d
def cw148 : W := 0xf000ffffff03f03f8a28a28a28a28a28
def cw149 : W := 0x3f03f0000000000000000000000
def cw150 : W := 0xfc0fffffffff000fbefbefbefbefbef
def cw151 : W := 0xfc00000000000820820820820820
def cw152 : W := 0xffffc003ffc0fc06db6db6db6db6db6
def cw153 : W := 0xffffff000fc0fc05d75d75d75d75d75
def cw154 : W := 0xfc003f03f03f000db6db6db6db6db6d
def cw155 : W := 0xf03f00000003ffff1041041041041041
def cw156 : W := 0x3f00003ffc00006186186186186186
def cw157 : W := 0x3fffffc00000008208208208208208
def cw158 : W := 0xfff03f0000000005145145145145145
def cw159 : W := 0x3ffc0000fc0fc00410410410410410
def cw160 : W := 0x3f00003f03f0008a28a28a28a28a28
def cw161 : W := 0xffc000000003ffff1041041041041041
def cw162 : W := 0xfc000003ffc00006186186186186186
def cw163 : W := 0xfc0ffffc00000008208208208208208
def cw164 : W := 0xffff000fc000003f2082082082082082
def cw165 : W := 0xfc0fc0000fc0fc00410410410410410
def cw166 : W := 0xfc000003f03f0008a28a28a28a28a28
def cw167 : W := 0x3ffc00000000000000000
def cw168 : W := 0xfffffc003fffffff9e79e79e79e79e79
def cw169 : W := 0xffffc003fffffc0efbefbefbefbefbe
def cw170 : W := 0xfc00000000008208208208208208
def cw171 : W := 0xfffffc0fffffffffaebaebaebaebaeba
def cw172 : W := 0xffffff03fffffc0df7df7df7df7df7d
def cw173 : W := 0xfffffc0000fc0fff0c30c30c30c30c30
def cw174 : W := 0xfff00003ffff000efbefbefbefbefbe
def cw175 : W := 0xfff03f03f03f000df7df7df7df7df7d
def cw176 : W := 0xffff00003f03f03f8e38e38e38e38e38
def cw177 : W := 0x3f00003f0000000000000000000000
def cw178 : W := 0xffff000ffffff03fefbefbefbefbefbe
def cw179 : W := 0xf000fc003fffffff9e79e79e79e79e79
def cw180 : W := 0xfc003fffffc0efbefbefbefbefbe
def cw181 : W := 0xc30c30c30c30c30
def cw182 : W := 0xf03ffc0fffffffffaebaebaebaebaeba
def cw183 : W := 0xfc0fff03fffffc0df7df7df7df7df7d
def ust0 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw3,cw4,cw5,cw6,cw7,cw8])
def ust1 : SearchState := (1,0xf00000003ffc003f6186186186186186,[cw9,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def ust2 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw0,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def ust3 : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw3,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def ust4 : SearchState := (1,0xf000ffffc000003f8208208208208208,[cw10,cw1,cw2,cw3,cw5,cw6,cw7,cw8])
def ust5 : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw0,cw1,cw2,cw3,cw5,cw6,cw7,cw8])
def ust6 : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw4,cw1,cw2,cw3,cw5,cw6,cw7,cw8])
def ust7 : SearchState := (1,0xffff00000000003f0c30c30c30c30c30,[cw11,cw1,cw2,cw3,cw4,cw6,cw7,cw8])
def ust8 : SearchState := (0,0xffff00000000003f0c30c30c30c30c30,[cw11,cw0,cw1,cw2,cw3,cw4,cw6,cw7,cw8])
def ust9 : SearchState := (0,0xffff00000000003f0c30c30c30c30c30,[cw11,cw5,cw1,cw2,cw3,cw4,cw6,cw7,cw8])
def usta : SearchState := (1,0xffc003f00000003f5145145145145145,[cw12,cw1,cw2,cw3,cw4,cw5,cw7,cw8])
def ustb : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw0,cw1,cw2,cw3,cw4,cw5,cw7,cw8])
def ustc : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw6,cw1,cw2,cw3,cw4,cw5,cw7,cw8])
def ustd : SearchState := (1,0xf000fc0000fc0fff0410410410410410,[cw13,cw1,cw2,cw3,cw4,cw5,cw6,cw8])
def uste : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw0,cw1,cw2,cw3,cw4,cw5,cw6,cw8])
def ustf : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw7,cw1,cw2,cw3,cw4,cw5,cw6,cw8])
def ustg : SearchState := (1,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw1,cw2,cw3,cw4,cw5,cw6,cw7])
def usth : SearchState := (0,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw0,cw1,cw2,cw3,cw4,cw5,cw6,cw7])
def usti : SearchState := (0,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw8,cw1,cw2,cw3,cw4,cw5,cw6,cw7])
def ustj : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw0,cw3,cw4,cw5,cw6,cw7,cw8])
def ustk : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw0,cw3,cw4,cw5,cw6,cw7,cw8])
def ustl : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw2,cw0,cw3,cw4,cw5,cw6,cw7,cw8])
def ustm : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw0,cw2,cw4,cw5,cw6,cw7,cw8])
def ustn : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw0,cw2,cw4,cw5,cw6,cw7,cw8])
def usto : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw0,cw2,cw4,cw5,cw6,cw7,cw8])
def ustp : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw0,cw2,cw3,cw4,cw5,cw7,cw8])
def ustq : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw0,cw2,cw3,cw4,cw5,cw7,cw8])
def ustr : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw0,cw2,cw3,cw4,cw5,cw7,cw8])
def usts : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw0,cw1,cw4,cw5,cw6,cw7,cw8])
def ustt : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw0,cw1,cw4,cw5,cw6,cw7,cw8])
def ustu : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw0,cw1,cw4,cw5,cw6,cw7,cw8])
def ustv : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw0,cw1,cw3,cw4,cw5,cw7,cw8])
def ustw : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw0,cw1,cw3,cw4,cw5,cw7,cw8])
def ustx : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw0,cw1,cw3,cw4,cw5,cw7,cw8])
def usty : SearchState := (3,0xffc003f00003ffff5145145145145145,[cw17,cw3,cw4,cw5,cw2,cw7,cw8])
def ustz : SearchState := (1,0x4104104104104104,[cw20,cw17,cw3,cw4,cw5,cw2,cw7,cw8])
def ust10 : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw17,cw4,cw5,cw2,cw7,cw8])
def ust11 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw17,cw3,cw4,cw5,cw2,cw7,cw8])
def ust12 : SearchState := (1,0x3f0000000000000000000000000,[cw22,cw17,cw4,cw3,cw5,cw2,cw7,cw8])
def ust13 : SearchState := (1,0xffc0ffffc003ffffd34d34d34d34d34d,[cw23,cw17,cw4,cw3,cw5,cw2,cw7,cw8])
def ust14 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw17,cw5,cw3,cw4,cw2,cw7,cw8])
def ust15 : SearchState := (1,0xffff03f00003ffff5d75d75d75d75d75,[cw25,cw17,cw5,cw3,cw4,cw2,cw7,cw8])
def ust16 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw17,cw2,cw3,cw4,cw5,cw7,cw8])
def ust17 : SearchState := (1,0xffff03ffc003ffff71c71c71c71c71c7,[cw26,cw17,cw2,cw3,cw4,cw5,cw7,cw8])
def ust18 : SearchState := (1,0xfc00000000000000000,[cw27,cw17,cw7,cw3,cw4,cw5,cw2,cw8])
def ust19 : SearchState := (1,0xffc0fff000ffffff5555555555555555,[cw28,cw17,cw7,cw3,cw4,cw5,cw2,cw8])
def ust1a : SearchState := (1,0x3f0000000000000000000,[cw29,cw17,cw8,cw3,cw4,cw5,cw2,cw7])
def ust1b : SearchState := (1,0xffc003f03f03ffffdb6db6db6db6db6d,[cw30,cw17,cw8,cw3,cw4,cw5,cw2,cw7])
def ust1c : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw17,cw3,cw4,cw7,cw8])
def ust1d : SearchState := (1,0xfc00000000000000000,[cw27,cw1,cw7,cw3,cw4,cw5,cw2,cw6,cw8])
def ust1e : SearchState := (1,0x3ffc0fc06186186186186186,[cw32,cw1,cw7,cw4,cw5,cw2,cw6,cw8])
def ust1f : SearchState := (0,0x3ffc0fc06186186186186186,[cw32,cw27,cw1,cw7,cw4,cw5,cw2,cw6,cw8])
def ust1g : SearchState := (0,0x3ffc0fc06186186186186186,[cw32,cw3,cw1,cw7,cw4,cw5,cw2,cw6,cw8])
def ust1h : SearchState := (1,0xffffc0000fc08208208208208208,[cw33,cw1,cw7,cw3,cw5,cw2,cw6,cw8])
def ust1i : SearchState := (0,0xffffc0000fc08208208208208208,[cw33,cw27,cw1,cw7,cw3,cw5,cw2,cw6,cw8])
def ust1j : SearchState := (0,0xffffc0000fc08208208208208208,[cw33,cw4,cw1,cw7,cw3,cw5,cw2,cw6,cw8])
def ust1k : SearchState := (1,0xfff000000000fc00c30c30c30c30c30,[cw34,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def ust1l : SearchState := (0,0xfff000000000fc00c30c30c30c30c30,[cw34,cw27,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def ust1m : SearchState := (0,0xfff000000000fc00c30c30c30c30c30,[cw34,cw5,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def ust1n : SearchState := (1,0xf03f000fc0000fff2082082082082082,[cw35,cw1,cw7,cw3,cw4,cw5,cw6,cw8])
def ust1o : SearchState := (0,0xf03f000fc0000fff2082082082082082,[cw35,cw27,cw1,cw7,cw3,cw4,cw5,cw6,cw8])
def ust1p : SearchState := (0,0xf03f000fc0000fff2082082082082082,[cw35,cw2,cw1,cw7,cw3,cw4,cw5,cw6,cw8])
def ust1q : SearchState := (1,0xfc003f000000fc05145145145145145,[cw36,cw1,cw7,cw3,cw4,cw5,cw2,cw8])
def ust1r : SearchState := (0,0xfc003f000000fc05145145145145145,[cw36,cw27,cw1,cw7,cw3,cw4,cw5,cw2,cw8])
def ust1s : SearchState := (0,0xfc003f000000fc05145145145145145,[cw36,cw6,cw1,cw7,cw3,cw4,cw5,cw2,cw8])
def ust1t : SearchState := (1,0x3f03ffc08a28a28a28a28a28,[cw37,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def ust1u : SearchState := (0,0x3f03ffc08a28a28a28a28a28,[cw37,cw27,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def ust1v : SearchState := (0,0x3f03ffc08a28a28a28a28a28,[cw37,cw8,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def ust1w : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw27,cw3,cw4,cw5,cw2,cw6,cw8])
def ust1x : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw27,cw3,cw4,cw5,cw2,cw6,cw8])
def ust1y : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw7,cw27,cw3,cw4,cw5,cw2,cw6,cw8])
def ust1z : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw27,cw7,cw4,cw5,cw2,cw6,cw8])
def ust20 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw27,cw7,cw3,cw4,cw5,cw2,cw8])
def ust21 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw27,cw7,cw3,cw4,cw5,cw2,cw8])
def ust22 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw27,cw7,cw3,cw4,cw5,cw2,cw8])
def ust23 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw27,cw1,cw3,cw4,cw2,cw6,cw8])
def ust24 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw27,cw1,cw3,cw4,cw2,cw6,cw8])
def ust25 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw27,cw1,cw3,cw4,cw2,cw6,cw8])
def ust26 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw27,cw1,cw3,cw4,cw5,cw2,cw6])
def ust27 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw27,cw1,cw7,cw4,cw5,cw6,cw8])
def ust28 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw27,cw1,cw7,cw4,cw5,cw6,cw8])
def ust29 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw27,cw1,cw7,cw4,cw5,cw6,cw8])
def ust2a : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw27,cw1,cw7,cw4,cw5,cw2,cw8])
def ust2b : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw27,cw1,cw7,cw4,cw5,cw2,cw8])
def ust2c : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw27,cw1,cw7,cw4,cw5,cw2,cw8])
def ust2d : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw27,cw1,cw7,cw3,cw2,cw6,cw8])
def ust2e : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw27,cw1,cw7,cw3,cw5,cw2,cw6])
def ust2f : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw27,cw1,cw7,cw3,cw5,cw2,cw6])
def ust2g : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw27,cw1,cw7,cw3,cw5,cw2,cw6])
def ust2h : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw27,cw1,cw7,cw3,cw4,cw2,cw6])
def ust2i : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw27,cw1,cw7,cw3,cw4,cw2,cw6])
def ust2j : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw27,cw1,cw7,cw3,cw4,cw2,cw6])
def ust2k : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw27,cw1,cw7,cw3,cw4,cw5,cw8])
def ust2l : SearchState := (1,0x3f0000000000000000000,[cw29,cw1,cw8,cw3,cw4,cw5,cw2,cw6,cw7])
def ust2m : SearchState := (1,0x3ffff0006186186186186186,[cw45,cw1,cw8,cw4,cw5,cw2,cw6,cw7])
def ust2n : SearchState := (0,0x3ffff0006186186186186186,[cw45,cw29,cw1,cw8,cw4,cw5,cw2,cw6,cw7])
def ust2o : SearchState := (0,0x3ffff0006186186186186186,[cw45,cw3,cw1,cw8,cw4,cw5,cw2,cw6,cw7])
def ust2p : SearchState := (1,0xffffc003f0008208208208208208,[cw46,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def ust2q : SearchState := (0,0xffffc003f0008208208208208208,[cw46,cw29,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def ust2r : SearchState := (0,0xffffc003f0008208208208208208,[cw46,cw4,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def ust2s : SearchState := (1,0xfff00000003f0000c30c30c30c30c30,[cw47,cw1,cw8,cw3,cw4,cw2,cw6,cw7])
def ust2t : SearchState := (0,0xfff00000003f0000c30c30c30c30c30,[cw47,cw29,cw1,cw8,cw3,cw4,cw2,cw6,cw7])
def ust2u : SearchState := (0,0xfff00000003f0000c30c30c30c30c30,[cw47,cw5,cw1,cw8,cw3,cw4,cw2,cw6,cw7])
def ust2v : SearchState := (1,0xf03f000fc003f03f2082082082082082,[cw48,cw1,cw8,cw3,cw4,cw5,cw6,cw7])
def ust2w : SearchState := (0,0xf03f000fc003f03f2082082082082082,[cw48,cw29,cw1,cw8,cw3,cw4,cw5,cw6,cw7])
def ust2x : SearchState := (0,0xf03f000fc003f03f2082082082082082,[cw48,cw2,cw1,cw8,cw3,cw4,cw5,cw6,cw7])
def ust2y : SearchState := (1,0xfc003f00003f0005145145145145145,[cw49,cw1,cw8,cw3,cw4,cw5,cw2,cw7])
def ust2z : SearchState := (0,0xfc003f00003f0005145145145145145,[cw49,cw29,cw1,cw8,cw3,cw4,cw5,cw2,cw7])
def ust30 : SearchState := (0,0xfc003f00003f0005145145145145145,[cw49,cw6,cw1,cw8,cw3,cw4,cw5,cw2,cw7])
def ust31 : SearchState := (1,0xfc0000ffffc00410410410410410,[cw50,cw1,cw8,cw3,cw4,cw5,cw2,cw6])
def ust32 : SearchState := (0,0xfc0000ffffc00410410410410410,[cw50,cw29,cw1,cw8,cw3,cw4,cw5,cw2,cw6])
def ust33 : SearchState := (0,0xfc0000ffffc00410410410410410,[cw50,cw7,cw1,cw8,cw3,cw4,cw5,cw2,cw6])
def ust34 : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw29,cw3,cw4,cw5,cw2,cw6,cw7])
def ust35 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw29,cw3,cw4,cw5,cw2,cw6,cw7])
def ust36 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw8,cw29,cw3,cw4,cw5,cw2,cw6,cw7])
def ust37 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw29,cw8,cw4,cw5,cw2,cw6,cw7])
def ust38 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw4,cw29,cw8,cw3,cw5,cw2,cw6,cw7])
def ust39 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw29,cw8,cw3,cw4,cw5,cw2,cw7])
def ust3a : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw29,cw8,cw3,cw4,cw5,cw2,cw7])
def ust3b : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw29,cw8,cw3,cw4,cw5,cw2,cw7])
def ust3c : SearchState := (0,0x3f0000000000000000000000,[cw53,cw3,cw29,cw1,cw4,cw5,cw2,cw6,cw7])
def ust3d : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw29,cw1,cw3,cw5,cw2,cw6,cw7])
def ust3e : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw29,cw1,cw3,cw5,cw2,cw6,cw7])
def ust3f : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw29,cw1,cw3,cw5,cw2,cw6,cw7])
def ust3g : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw29,cw1,cw3,cw4,cw2,cw6,cw7])
def ust3h : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw29,cw1,cw3,cw4,cw2,cw6,cw7])
def ust3i : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw29,cw1,cw3,cw4,cw2,cw6,cw7])
def ust3j : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw29,cw1,cw3,cw4,cw5,cw2,cw6])
def ust3k : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw29,cw1,cw8,cw4,cw5,cw6,cw7])
def ust3l : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw29,cw1,cw8,cw4,cw5,cw6,cw7])
def ust3m : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw29,cw1,cw8,cw4,cw5,cw6,cw7])
def ust3n : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw29,cw1,cw8,cw4,cw5,cw2,cw7])
def ust3o : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw29,cw1,cw8,cw4,cw5,cw2,cw7])
def ust3p : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw29,cw1,cw8,cw4,cw5,cw2,cw7])
def ust3q : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw29,cw1,cw8,cw3,cw2,cw6,cw7])
def ust3r : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw29,cw1,cw8,cw3,cw4,cw2,cw6])
def ust3s : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw29,cw1,cw8,cw3,cw4,cw2,cw6])
def ust3t : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw29,cw1,cw8,cw3,cw4,cw2,cw6])
def ust3u : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw29,cw1,cw8,cw3,cw4,cw5,cw7])
def ust3v : SearchState := (3,0xf03f000ffffc003f6186186186186186,[cw18,cw1,cw4,cw5,cw6,cw7,cw8])
def ust3w : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw18,cw1,cw4,cw5,cw6,cw7,cw8])
def ust3x : SearchState := (1,0xf03f000fffffffff71c71c71c71c71c7,[cw54,cw18,cw1,cw4,cw5,cw6,cw7,cw8])
def ust3y : SearchState := (1,0xfc00000000000000000000000,[cw55,cw18,cw4,cw1,cw5,cw6,cw7,cw8])
def ust3z : SearchState := (1,0xf03ffffffffc003fe38e38e38e38e38e,[cw56,cw18,cw4,cw1,cw5,cw6,cw7,cw8])
def ust40 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw18,cw5,cw1,cw4,cw6,cw7,cw8])
def ust41 : SearchState := (1,0xffff000ffffc003f6db6db6db6db6db6,[cw58,cw18,cw5,cw1,cw4,cw6,cw7,cw8])
def ust42 : SearchState := (1,0x4104104104104104,[cw20,cw18,cw6,cw1,cw4,cw5,cw7,cw8])
def ust43 : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw1,cw4,cw5,cw7,cw8])
def ust44 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw6,cw1,cw4,cw5,cw7,cw8])
def ust45 : SearchState := (1,0xfc00000000000000000000,[cw60,cw18,cw7,cw1,cw4,cw5,cw6,cw8])
def ust46 : SearchState := (1,0xf03ffc0ffffc0fff6596596596596596,[cw61,cw18,cw7,cw1,cw4,cw5,cw6,cw8])
def ust47 : SearchState := (1,0x3f0000000000000000000000,[cw53,cw18,cw8,cw1,cw4,cw5,cw6,cw7])
def ust48 : SearchState := (1,0xf03f000ffffff03febaebaebaebaebae,[cw62,cw18,cw8,cw1,cw4,cw5,cw6,cw7])
def ust49 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw18,cw4,cw6,cw7,cw8])
def ust4a : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw18,cw4,cw5,cw7,cw8])
def ust4b : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw18,cw4,cw5,cw7,cw8])
def ust4c : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw1,cw4,cw5,cw6,cw7,cw8])
def ust4d : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw18,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def ust4e : SearchState := (1,0xf03f000fffffffff71c71c71c71c71c7,[cw54,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def ust4f : SearchState := (0,0xf03f000fffffffff71c71c71c71c71c7,[cw54,cw18,cw1,cw2,cw4,cw5,cw6,cw7,cw8])
def ust4g : SearchState := (0,0xfc00000000000000000000000,[cw55,cw18,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def ust4h : SearchState := (0,0xf03ffffffffc003fe38e38e38e38e38e,[cw56,cw18,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def ust4i : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw18,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def ust4j : SearchState := (0,0xffff000ffffc003f6db6db6db6db6db6,[cw58,cw18,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def ust4k : SearchState := (0,0x4104104104104104,[cw20,cw18,cw6,cw2,cw1,cw4,cw5,cw7,cw8])
def ust4l : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw1,cw4,cw5,cw7,cw8])
def ust4m : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw2,cw1,cw4,cw5,cw7,cw8])
def ust4n : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw6,cw2,cw1,cw4,cw5,cw7,cw8])
def ust4o : SearchState := (0,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw6,cw2,cw1,cw4,cw5,cw7,cw8])
def ust4p : SearchState := (0,0xfc00000000000000000000,[cw60,cw18,cw7,cw2,cw1,cw4,cw5,cw6,cw8])
def ust4q : SearchState := (0,0xf03ffc0ffffc0fff6596596596596596,[cw61,cw18,cw7,cw2,cw1,cw4,cw5,cw6,cw8])
def ust4r : SearchState := (0,0x3f0000000000000000000000,[cw53,cw18,cw8,cw2,cw1,cw4,cw5,cw6,cw7])
def ust4s : SearchState := (0,0xf03f000ffffff03febaebaebaebaebae,[cw62,cw18,cw8,cw2,cw1,cw4,cw5,cw6,cw7])
def ust4t : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw18,cw1,cw5,cw6,cw7,cw8])
def ust4u : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw4,cw18,cw1,cw5,cw6,cw7,cw8])
def ust4v : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw18,cw1,cw4,cw6,cw7,cw8])
def ust4w : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw2,cw5,cw18,cw1,cw4,cw6,cw7,cw8])
def ust4x : SearchState := (2,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw18,cw1,cw4,cw5,cw7,cw8])
def ust4y : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw18,cw1,cw4,cw5,cw7,cw8])
def ust4z : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw18,cw1,cw4,cw5,cw7,cw8])
def ust50 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw18,cw1,cw4,cw5,cw7,cw8])
def ust51 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw18,cw1,cw4,cw5,cw6,cw8])
def ust52 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw18,cw1,cw4,cw5,cw6,cw8])
def ust53 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw18,cw2,cw4,cw6,cw7,cw8])
def ust54 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw18,cw2,cw4,cw5,cw7,cw8])
def ust55 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw18,cw2,cw4,cw5,cw7,cw8])
def ust56 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw18,cw2,cw4,cw5,cw7,cw8])
def ust57 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw18,cw2,cw4,cw5,cw7,cw8])
def ust58 : SearchState := (3,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw1,cw4,cw5,cw2,cw7,cw8])
def ust59 : SearchState := (1,0x1041041041041041,[cw66,cw41,cw1,cw4,cw5,cw2,cw7,cw8])
def ust5a : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw4,cw5,cw2,cw7,cw8])
def ust5b : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw4,cw5,cw2,cw7,cw8])
def ust5c : SearchState := (1,0x3f0000000000000000000000000,[cw22,cw41,cw4,cw1,cw5,cw2,cw7,cw8])
def ust5d : SearchState := (1,0xfc0fffffffc0000f3cf3cf3cf3cf3cf,[cw67,cw41,cw4,cw1,cw5,cw2,cw7,cw8])
def ust5e : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw41,cw5,cw1,cw4,cw2,cw7,cw8])
def ust5f : SearchState := (1,0xfff03f03ffc00007df7df7df7df7df7,[cw68,cw41,cw5,cw1,cw4,cw2,cw7,cw8])
def ust5g : SearchState := (1,0x2082082082082082,[cw69,cw41,cw2,cw1,cw4,cw5,cw7,cw8])
def ust5h : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw1,cw4,cw5,cw7,cw8])
def ust5i : SearchState := (1,0xfc00000000000000000000,[cw60,cw41,cw7,cw1,cw4,cw5,cw2,cw8])
def ust5j : SearchState := (1,0xfc0fff03ffc0fc075d75d75d75d75d7,[cw70,cw41,cw7,cw1,cw4,cw5,cw2,cw8])
def ust5k : SearchState := (1,0x3f0000000000000000000000,[cw53,cw41,cw8,cw1,cw4,cw5,cw2,cw7])
def ust5l : SearchState := (1,0xfc003f03ffff000fbefbefbefbefbef,[cw71,cw41,cw8,cw1,cw4,cw5,cw2,cw7])
def ust5m : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw41,cw5,cw2,cw7,cw8])
def ust5n : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw41,cw4,cw2,cw7,cw8])
def ust5o : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw41,cw4,cw5,cw7,cw8])
def ust5p : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw41,cw4,cw5,cw7,cw8])
def ust5q : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw41,cw4,cw5,cw2,cw8])
def ust5r : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw41,cw4,cw5,cw2,cw7])
def ust5s : SearchState := (2,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw41,cw1,cw2,cw7,cw8])
def ust5t : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw41,cw1,cw2,cw7,cw8])
def ust5u : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw41,cw1,cw5,cw7,cw8])
def ust5v : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw41,cw1,cw4,cw7,cw8])
def ust5w : SearchState := (3,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw41,cw1,cw4,cw2,cw8])
def ust5x : SearchState := (1,0xfc0000000fc00000000000000000000,[cw72,cw39,cw41,cw1,cw4,cw2,cw8])
def ust5y : SearchState := (1,0xffffff03ffc0fc07df7df7df7df7df7,[cw73,cw39,cw41,cw1,cw4,cw2,cw8])
def ust5z : SearchState := (1,0xfc00000000000000000,[cw27,cw39,cw1,cw41,cw4,cw2,cw8])
def ust60 : SearchState := (1,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw41,cw4,cw2,cw8])
def ust61 : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw41,cw1,cw2,cw8])
def ust62 : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw41,cw1,cw2,cw8])
def ust63 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw41,cw1,cw4,cw8])
def ust64 : SearchState := (1,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw41,cw1,cw4,cw8])
def ust65 : SearchState := (1,0x820820820820820,[cw78,cw39,cw8,cw41,cw1,cw4,cw2])
def ust66 : SearchState := (2,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw41,cw1,cw4,cw2])
def ust67 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw8,cw41,cw1,cw4,cw2])
def ust68 : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw39,cw4,cw2,cw8])
def ust69 : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw39,cw4,cw2,cw8])
def ust6a : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw39,cw1,cw4,cw8])
def ust6b : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw39,cw1,cw4,cw8])
def ust6c : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw39,cw41,cw2,cw8])
def ust6d : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw41,cw4,cw8])
def ust6e : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw41,cw4,cw8])
def ust6f : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw39,cw41,cw4,cw2])
def ust6g : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw41,cw1,cw8])
def ust6h : SearchState := (1,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw39,cw41,cw1,cw4])
def ust6i : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw41,cw1,cw4,cw2,cw8])
def ust6j : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw41,cw1,cw4,cw2,cw8])
def ust6k : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw41,cw1,cw4,cw2,cw8])
def ust6l : SearchState := (3,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw41,cw1,cw4,cw2,cw7])
def ust6m : SearchState := (1,0xfc000003f0000000000000000000000,[cw81,cw44,cw41,cw1,cw4,cw2,cw7])
def ust6n : SearchState := (1,0xfff03f03ffff000ffffffffffffffff,[cw82,cw44,cw41,cw1,cw4,cw2,cw7])
def ust6o : SearchState := (1,0x3f0000000000000000000,[cw29,cw44,cw1,cw41,cw4,cw2,cw7])
def ust6p : SearchState := (1,0xffff00003f03ffff9e79e79e79e79e79,[cw83,cw44,cw1,cw41,cw4,cw2,cw7])
def ust6q : SearchState := (1,0x8208208208208208,[cw84,cw44,cw4,cw41,cw1,cw2,cw7])
def ust6r : SearchState := (2,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw4,cw41,cw1,cw2,cw7])
def ust6s : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw44,cw4,cw41,cw1,cw2,cw7])
def ust6t : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw44,cw2,cw41,cw1,cw4,cw7])
def ust6u : SearchState := (1,0xffff000fff03f03faebaebaebaebaeba,[cw86,cw44,cw2,cw41,cw1,cw4,cw7])
def ust6v : SearchState := (1,0x410410410410410,[cw87,cw44,cw7,cw41,cw1,cw4,cw2])
def ust6w : SearchState := (2,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw7,cw41,cw1,cw4,cw2])
def ust6x : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw44,cw7,cw41,cw1,cw4,cw2])
def ust6y : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw44,cw4,cw2,cw7])
def ust6z : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw44,cw4,cw2,cw7])
def ust70 : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw44,cw1,cw4,cw7])
def ust71 : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw44,cw1,cw4,cw7])
def ust72 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw44,cw41,cw2,cw7])
def ust73 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw44,cw41,cw4,cw7])
def ust74 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw44,cw41,cw4,cw7])
def ust75 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw44,cw41,cw4,cw2])
def ust76 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw44,cw41,cw1,cw7])
def ust77 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw44,cw41,cw1,cw4])
def ust78 : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw41,cw1,cw4,cw2,cw7])
def ust79 : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw41,cw1,cw4,cw2,cw7])
def ust7a : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw8,cw41,cw1,cw4,cw2,cw7])
def ust7b : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw41,cw1,cw4,cw5,cw8])
def ust7c : SearchState := (1,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw41,cw1,cw4,cw5,cw7])
def ust7d : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw1,cw4,cw5,cw2,cw7,cw8])
def ust7e : SearchState := (0,0x1041041041041041,[cw66,cw41,cw1,cw3,cw4,cw5,cw2,cw7,cw8])
def ust7f : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw3,cw4,cw5,cw2,cw7,cw8])
def ust7g : SearchState := (0,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw3,cw4,cw5,cw2,cw7,cw8])
def ust7h : SearchState := (0,0x3f0000000000000000000000000,[cw22,cw41,cw4,cw3,cw1,cw5,cw2,cw7,cw8])
def ust7i : SearchState := (0,0xfc0fffffffc0000f3cf3cf3cf3cf3cf,[cw67,cw41,cw4,cw3,cw1,cw5,cw2,cw7,cw8])
def ust7j : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw41,cw5,cw3,cw1,cw4,cw2,cw7,cw8])
def ust7k : SearchState := (0,0xfff03f03ffc00007df7df7df7df7df7,[cw68,cw41,cw5,cw3,cw1,cw4,cw2,cw7,cw8])
def ust7l : SearchState := (0,0x2082082082082082,[cw69,cw41,cw2,cw3,cw1,cw4,cw5,cw7,cw8])
def ust7m : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw3,cw1,cw4,cw5,cw7,cw8])
def ust7n : SearchState := (0,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw3,cw1,cw4,cw5,cw7,cw8])
def ust7o : SearchState := (0,0xfc00000000000000000000,[cw60,cw41,cw7,cw3,cw1,cw4,cw5,cw2,cw8])
def ust7p : SearchState := (0,0xfc0fff03ffc0fc075d75d75d75d75d7,[cw70,cw41,cw7,cw3,cw1,cw4,cw5,cw2,cw8])
def ust7q : SearchState := (0,0x3f0000000000000000000000,[cw53,cw41,cw8,cw3,cw1,cw4,cw5,cw2,cw7])
def ust7r : SearchState := (0,0xfc003f03ffff000fbefbefbefbefbef,[cw71,cw41,cw8,cw3,cw1,cw4,cw5,cw2,cw7])
def ust7s : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw41,cw4,cw5,cw2,cw7,cw8])
def ust7t : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw1,cw41,cw4,cw5,cw2,cw7,cw8])
def ust7u : SearchState := (1,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw5,cw41,cw1,cw4,cw2,cw7,cw8])
def ust7v : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw41,cw1,cw4,cw2,cw7,cw8])
def ust7w : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw41,cw1,cw4,cw5,cw7,cw8])
def ust7x : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw41,cw1,cw4,cw5,cw7,cw8])
def ust7y : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw41,cw1,cw4,cw5,cw7,cw8])
def ust7z : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw41,cw1,cw4,cw5,cw7,cw8])
def ust80 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw41,cw3,cw5,cw2,cw7,cw8])
def ust81 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw41,cw3,cw4,cw2,cw7,cw8])
def ust82 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw41,cw3,cw4,cw5,cw7,cw8])
def ust83 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw41,cw3,cw4,cw5,cw7,cw8])
def ust84 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw41,cw3,cw4,cw5,cw2,cw8])
def ust85 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw41,cw3,cw4,cw5,cw2,cw7])
def ust86 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw41,cw3,cw1,cw2,cw7,cw8])
def ust87 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw41,cw3,cw1,cw2,cw7,cw8])
def ust88 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw41,cw3,cw1,cw5,cw7,cw8])
def ust89 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw41,cw3,cw1,cw4,cw7,cw8])
def ust8a : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw41,cw3,cw1,cw4,cw2,cw8])
def ust8b : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw41,cw3,cw1,cw4,cw2,cw8])
def ust8c : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw41,cw3,cw1,cw4,cw2,cw8])
def ust8d : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw41,cw3,cw1,cw4,cw2,cw8])
def ust8e : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw41,cw3,cw1,cw4,cw2,cw7])
def ust8f : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw41,cw3,cw1,cw4,cw2,cw7])
def ust8g : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw41,cw3,cw1,cw4,cw2,cw7])
def ust8h : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw8,cw41,cw3,cw1,cw4,cw2,cw7])
def ust8i : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw41,cw3,cw1,cw4,cw5,cw8])
def ust8j : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw41,cw3,cw1,cw4,cw5,cw7])
def ust8k : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw1,cw4,cw5,cw2,cw7,cw8])
def ust8l : SearchState := (0,0x1041041041041041,[cw66,cw41,cw1,cw6,cw4,cw5,cw2,cw7,cw8])
def ust8m : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw6,cw4,cw5,cw2,cw7,cw8])
def ust8n : SearchState := (0,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw6,cw4,cw5,cw2,cw7,cw8])
def ust8o : SearchState := (0,0x3f0000000000000000000000000,[cw22,cw41,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def ust8p : SearchState := (0,0xfc0fffffffc0000f3cf3cf3cf3cf3cf,[cw67,cw41,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def ust8q : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw41,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def ust8r : SearchState := (0,0xfff03f03ffc00007df7df7df7df7df7,[cw68,cw41,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def ust8s : SearchState := (0,0x2082082082082082,[cw69,cw41,cw2,cw6,cw1,cw4,cw5,cw7,cw8])
def ust8t : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw6,cw1,cw4,cw5,cw7,cw8])
def ust8u : SearchState := (0,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw6,cw1,cw4,cw5,cw7,cw8])
def ust8v : SearchState := (0,0xfc00000000000000000000,[cw60,cw41,cw7,cw6,cw1,cw4,cw5,cw2,cw8])
def ust8w : SearchState := (0,0xfc0fff03ffc0fc075d75d75d75d75d7,[cw70,cw41,cw7,cw6,cw1,cw4,cw5,cw2,cw8])
def ust8x : SearchState := (0,0x3f0000000000000000000000,[cw53,cw41,cw8,cw6,cw1,cw4,cw5,cw2,cw7])
def ust8y : SearchState := (0,0xfc003f03ffff000fbefbefbefbefbef,[cw71,cw41,cw8,cw6,cw1,cw4,cw5,cw2,cw7])
def ust8z : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw41,cw4,cw5,cw2,cw7,cw8])
def ust90 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw41,cw4,cw5,cw2,cw7,cw8])
def ust91 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw41,cw4,cw5,cw2,cw7,cw8])
def ust92 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw1,cw41,cw4,cw5,cw2,cw7,cw8])
def ust93 : SearchState := (1,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw4,cw41,cw1,cw5,cw2,cw7,cw8])
def ust94 : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw6,cw4,cw41,cw1,cw5,cw2,cw7,cw8])
def ust95 : SearchState := (1,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw41,cw1,cw4,cw2,cw7,cw8])
def ust96 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw6,cw5,cw41,cw1,cw4,cw2,cw7,cw8])
def ust97 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw41,cw1,cw4,cw5,cw7,cw8])
def ust98 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw2,cw41,cw1,cw4,cw5,cw7,cw8])
def ust99 : SearchState := (1,0xfc0fff000fc0fc05555555555555555,[cw91,cw7,cw41,cw1,cw4,cw5,cw2,cw8])
def ust9a : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw7,cw41,cw1,cw4,cw5,cw2,cw8])
def ust9b : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw41,cw6,cw5,cw2,cw7,cw8])
def ust9c : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw41,cw6,cw4,cw2,cw7,cw8])
def ust9d : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw41,cw6,cw4,cw5,cw7,cw8])
def ust9e : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw41,cw6,cw4,cw5,cw7,cw8])
def ust9f : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw41,cw6,cw4,cw5,cw2,cw8])
def ust9g : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw41,cw6,cw4,cw5,cw2,cw7])
def ust9h : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw41,cw6,cw1,cw2,cw7,cw8])
def ust9i : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw41,cw6,cw1,cw2,cw7,cw8])
def ust9j : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw41,cw6,cw1,cw5,cw7,cw8])
def ust9k : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw41,cw6,cw1,cw4,cw7,cw8])
def ust9l : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw41,cw6,cw1,cw4,cw2,cw8])
def ust9m : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw41,cw6,cw1,cw4,cw2,cw8])
def ust9n : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw41,cw6,cw1,cw4,cw2,cw8])
def ust9o : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw41,cw6,cw1,cw4,cw2,cw8])
def ust9p : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw41,cw6,cw1,cw4,cw2,cw7])
def ust9q : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw41,cw6,cw1,cw4,cw2,cw7])
def ust9r : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw41,cw6,cw1,cw4,cw2,cw7])
def ust9s : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw8,cw41,cw6,cw1,cw4,cw2,cw7])
def ust9t : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw41,cw6,cw1,cw4,cw5,cw8])
def ust9u : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw41,cw6,cw1,cw4,cw5,cw7])
def ust9v : SearchState := (1,0xfc00000000000000000000,[cw60,cw3,cw7,cw1,cw4,cw5,cw2,cw6,cw8])
def ust9w : SearchState := (1,0xf000000000ffffff1041041041041041,[cw92,cw3,cw7,cw4,cw5,cw2,cw6,cw8])
def ust9x : SearchState := (0,0xf000000000ffffff1041041041041041,[cw92,cw60,cw3,cw7,cw4,cw5,cw2,cw6,cw8])
def ust9y : SearchState := (0,0xf000000000ffffff1041041041041041,[cw92,cw1,cw3,cw7,cw4,cw5,cw2,cw6,cw8])
def ust9z : SearchState := (1,0xffffc0fc00008208208208208208,[cw93,cw3,cw7,cw1,cw5,cw2,cw6,cw8])
def usta0 : SearchState := (0,0xffffc0fc00008208208208208208,[cw93,cw60,cw3,cw7,cw1,cw5,cw2,cw6,cw8])
def usta1 : SearchState := (0,0xffffc0fc00008208208208208208,[cw93,cw4,cw3,cw7,cw1,cw5,cw2,cw6,cw8])
def usta2 : SearchState := (1,0xfff000000fc00000c30c30c30c30c30,[cw94,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def usta3 : SearchState := (0,0xfff000000fc00000c30c30c30c30c30,[cw94,cw60,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def usta4 : SearchState := (0,0xfff000000fc00000c30c30c30c30c30,[cw94,cw5,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def usta5 : SearchState := (1,0xf03f000fc0fc003f2082082082082082,[cw95,cw3,cw7,cw1,cw4,cw5,cw6,cw8])
def usta6 : SearchState := (0,0xf03f000fc0fc003f2082082082082082,[cw95,cw60,cw3,cw7,cw1,cw4,cw5,cw6,cw8])
def usta7 : SearchState := (0,0xf03f000fc0fc003f2082082082082082,[cw95,cw2,cw3,cw7,cw1,cw4,cw5,cw6,cw8])
def usta8 : SearchState := (1,0xfc003f000fc00005145145145145145,[cw96,cw3,cw7,cw1,cw4,cw5,cw2,cw8])
def usta9 : SearchState := (0,0xfc003f000fc00005145145145145145,[cw96,cw60,cw3,cw7,cw1,cw4,cw5,cw2,cw8])
def ustaa : SearchState := (0,0xfc003f000fc00005145145145145145,[cw96,cw6,cw3,cw7,cw1,cw4,cw5,cw2,cw8])
def ustab : SearchState := (1,0x3ffff0008a28a28a28a28a28,[cw97,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def ustac : SearchState := (0,0x3ffff0008a28a28a28a28a28,[cw97,cw60,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def ustad : SearchState := (0,0x3ffff0008a28a28a28a28a28,[cw97,cw8,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def ustae : SearchState := (1,0xfc003ffc0fc06596596596596596,[cw98,cw60,cw1,cw4,cw5,cw2,cw6,cw8])
def ustaf : SearchState := (0,0xfc003ffc0fc06596596596596596,[cw98,cw3,cw60,cw1,cw4,cw5,cw2,cw6,cw8])
def ustag : SearchState := (0,0xfc003ffc0fc06596596596596596,[cw98,cw7,cw60,cw1,cw4,cw5,cw2,cw6,cw8])
def ustah : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw60,cw7,cw4,cw5,cw2,cw6,cw8])
def ustai : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw60,cw7,cw1,cw4,cw5,cw6,cw8])
def ustaj : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw60,cw7,cw1,cw4,cw5,cw6,cw8])
def ustak : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw60,cw7,cw1,cw4,cw5,cw6,cw8])
def ustal : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw60,cw7,cw1,cw4,cw5,cw2,cw8])
def ustam : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw60,cw7,cw1,cw4,cw5,cw2,cw8])
def ustan : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw60,cw7,cw1,cw4,cw5,cw2,cw8])
def ustao : SearchState := (0,0x3f0000000000000000000000,[cw53,cw8,cw60,cw7,cw1,cw4,cw5,cw2,cw6])
def ustap : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw60,cw3,cw1,cw4,cw2,cw6,cw8])
def ustaq : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw60,cw3,cw1,cw4,cw2,cw6,cw8])
def ustar : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw60,cw3,cw1,cw4,cw2,cw6,cw8])
def ustas : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw60,cw3,cw1,cw4,cw5,cw6,cw8])
def ustat : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw60,cw3,cw1,cw4,cw5,cw2,cw6])
def ustau : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw60,cw3,cw7,cw4,cw5,cw2,cw8])
def ustav : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw60,cw3,cw7,cw4,cw5,cw2,cw8])
def ustaw : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw60,cw3,cw7,cw4,cw5,cw2,cw8])
def ustax : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw60,cw3,cw7,cw1,cw2,cw6,cw8])
def ustay : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw60,cw3,cw7,cw1,cw5,cw2,cw6])
def ustaz : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw60,cw3,cw7,cw1,cw5,cw2,cw6])
def ustb0 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw60,cw3,cw7,cw1,cw5,cw2,cw6])
def ustb1 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw60,cw3,cw7,cw1,cw4,cw2,cw6])
def ustb2 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw60,cw3,cw7,cw1,cw4,cw2,cw6])
def ustb3 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw60,cw3,cw7,cw1,cw4,cw2,cw6])
def ustb4 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw60,cw3,cw7,cw1,cw4,cw5,cw8])
def ustb5 : SearchState := (1,0x3f0000000000000000000000,[cw53,cw3,cw8,cw1,cw4,cw5,cw2,cw6,cw7])
def ustb6 : SearchState := (1,0xf00000003f03ffff1041041041041041,[cw99,cw3,cw8,cw4,cw5,cw2,cw6,cw7])
def ustb7 : SearchState := (0,0xf00000003f03ffff1041041041041041,[cw99,cw53,cw3,cw8,cw4,cw5,cw2,cw6,cw7])
def ustb8 : SearchState := (0,0xf00000003f03ffff1041041041041041,[cw99,cw1,cw3,cw8,cw4,cw5,cw2,cw6,cw7])
def ustb9 : SearchState := (1,0xffffff0000008208208208208208,[cw100,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def ustba : SearchState := (0,0xffffff0000008208208208208208,[cw100,cw53,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def ustbb : SearchState := (0,0xffffff0000008208208208208208,[cw100,cw4,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def ustbc : SearchState := (1,0xfff00003f0000000c30c30c30c30c30,[cw101,cw3,cw8,cw1,cw4,cw2,cw6,cw7])
def ustbd : SearchState := (0,0xfff00003f0000000c30c30c30c30c30,[cw101,cw53,cw3,cw8,cw1,cw4,cw2,cw6,cw7])
def ustbe : SearchState := (0,0xfff00003f0000000c30c30c30c30c30,[cw101,cw5,cw3,cw8,cw1,cw4,cw2,cw6,cw7])
def ustbf : SearchState := (1,0xf03f000fff00003f2082082082082082,[cw102,cw3,cw8,cw1,cw4,cw5,cw6,cw7])
def ustbg : SearchState := (0,0xf03f000fff00003f2082082082082082,[cw102,cw53,cw3,cw8,cw1,cw4,cw5,cw6,cw7])
def ustbh : SearchState := (0,0xf03f000fff00003f2082082082082082,[cw102,cw2,cw3,cw8,cw1,cw4,cw5,cw6,cw7])
def ustbi : SearchState := (1,0xfc003f03f0000005145145145145145,[cw103,cw3,cw8,cw1,cw4,cw5,cw2,cw7])
def ustbj : SearchState := (0,0xfc003f03f0000005145145145145145,[cw103,cw53,cw3,cw8,cw1,cw4,cw5,cw2,cw7])
def ustbk : SearchState := (0,0xfc003f03f0000005145145145145145,[cw103,cw6,cw3,cw8,cw1,cw4,cw5,cw2,cw7])
def ustbl : SearchState := (1,0xfc003ffc0fc00410410410410410,[cw104,cw3,cw8,cw1,cw4,cw5,cw2,cw6])
def ustbm : SearchState := (0,0xfc003ffc0fc00410410410410410,[cw104,cw53,cw3,cw8,cw1,cw4,cw5,cw2,cw6])
def ustbn : SearchState := (0,0xfc003ffc0fc00410410410410410,[cw104,cw7,cw3,cw8,cw1,cw4,cw5,cw2,cw6])
def ustbo : SearchState := (1,0x3ffff000ebaebaebaebaebae,[cw105,cw53,cw1,cw4,cw5,cw2,cw6,cw7])
def ustbp : SearchState := (0,0x3ffff000ebaebaebaebaebae,[cw105,cw3,cw53,cw1,cw4,cw5,cw2,cw6,cw7])
def ustbq : SearchState := (0,0x3ffff000ebaebaebaebaebae,[cw105,cw8,cw53,cw1,cw4,cw5,cw2,cw6,cw7])
def ustbr : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw53,cw8,cw4,cw5,cw2,cw6,cw7])
def ustbs : SearchState := (0,0xfffffffc0000e38e38e38e38e38e,[cw106,cw4,cw53,cw8,cw1,cw5,cw2,cw6,cw7])
def ustbt : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw53,cw8,cw1,cw4,cw5,cw6,cw7])
def ustbu : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw53,cw8,cw1,cw4,cw5,cw6,cw7])
def ustbv : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw53,cw8,cw1,cw4,cw5,cw6,cw7])
def ustbw : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw53,cw8,cw1,cw4,cw5,cw2,cw7])
def ustbx : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw53,cw8,cw1,cw4,cw5,cw2,cw7])
def ustby : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw53,cw8,cw1,cw4,cw5,cw2,cw7])
def ustbz : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw53,cw3,cw1,cw5,cw2,cw6,cw7])
def ustc0 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw53,cw3,cw1,cw5,cw2,cw6,cw7])
def ustc1 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw53,cw3,cw1,cw5,cw2,cw6,cw7])
def ustc2 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw53,cw3,cw1,cw4,cw2,cw6,cw7])
def ustc3 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw53,cw3,cw1,cw4,cw2,cw6,cw7])
def ustc4 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw53,cw3,cw1,cw4,cw2,cw6,cw7])
def ustc5 : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw53,cw3,cw1,cw4,cw5,cw6,cw7])
def ustc6 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw53,cw3,cw1,cw4,cw5,cw2,cw6])
def ustc7 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw53,cw3,cw8,cw4,cw5,cw2,cw7])
def ustc8 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw53,cw3,cw8,cw4,cw5,cw2,cw7])
def ustc9 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw53,cw3,cw8,cw4,cw5,cw2,cw7])
def ustca : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw53,cw3,cw8,cw1,cw2,cw6,cw7])
def ustcb : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw53,cw3,cw8,cw1,cw4,cw2,cw6])
def ustcc : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw53,cw3,cw8,cw1,cw4,cw2,cw6])
def ustcd : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw53,cw3,cw8,cw1,cw4,cw2,cw6])
def ustce : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw53,cw3,cw8,cw1,cw4,cw5,cw7])
def ustcf : SearchState := (2,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw1,cw3,cw2,cw6,cw7,cw8])
def ustcg : SearchState := (0,0xffffffffc003ffff9e79e79e79e79e79,[cw107,cw42,cw1,cw4,cw3,cw2,cw6,cw7,cw8])
def ustch : SearchState := (0,0xffffffffffc0000efbefbefbefbefbe,[cw108,cw42,cw3,cw4,cw1,cw2,cw6,cw7,cw8])
def ustci : SearchState := (0,0x3f000fc00000000000000000000000,[cw109,cw42,cw2,cw4,cw1,cw3,cw6,cw7,cw8])
def ustcj : SearchState := (0,0xffffffffc000003faebaebaebaebaeba,[cw110,cw42,cw2,cw4,cw1,cw3,cw6,cw7,cw8])
def ustck : SearchState := (1,0xfc003f0000000000000000000000000,[cw111,cw42,cw4,cw1,cw3,cw2,cw7,cw8])
def ustcl : SearchState := (0,0xfc003f0000000000000000000000000,[cw111,cw42,cw6,cw4,cw1,cw3,cw2,cw7,cw8])
def ustcm : SearchState := (0,0xfffffffc0000000df7df7df7df7df7d,[cw112,cw42,cw6,cw4,cw1,cw3,cw2,cw7,cw8])
def ustcn : SearchState := (0,0xfc00000000000410410410410410,[cw113,cw42,cw7,cw4,cw1,cw3,cw2,cw6,cw8])
def ustco : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw7,cw4,cw1,cw3,cw2,cw6,cw8])
def ustcp : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw42,cw7,cw4,cw1,cw3,cw2,cw6,cw8])
def ustcq : SearchState := (0,0x8a28a28a28a28a28,[cw114,cw42,cw8,cw4,cw1,cw3,cw2,cw6,cw7])
def ustcr : SearchState := (2,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw4,cw1,cw3,cw2,cw6,cw7])
def ustcs : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw42,cw4,cw1,cw3,cw2,cw6,cw7])
def ustct : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw8,cw4,cw1,cw3,cw2,cw6,cw7])
def ustcu : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw42,cw8,cw4,cw1,cw3,cw2,cw6,cw7])
def ustcv : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw42,cw3,cw2,cw6,cw7,cw8])
def ustcw : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw4,cw1,cw42,cw3,cw2,cw6,cw7,cw8])
def ustcx : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw42,cw1,cw3,cw6,cw7,cw8])
def ustcy : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw42,cw1,cw3,cw6,cw7,cw8])
def ustcz : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw42,cw4,cw2,cw6,cw7,cw8])
def ustd0 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw42,cw4,cw2,cw6,cw7,cw8])
def ustd1 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw42,cw4,cw3,cw6,cw7,cw8])
def ustd2 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw42,cw4,cw3,cw6,cw7,cw8])
def ustd3 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw42,cw4,cw3,cw2,cw7,cw8])
def ustd4 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw42,cw4,cw3,cw2,cw7,cw8])
def ustd5 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw42,cw4,cw3,cw2,cw7,cw8])
def ustd6 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw42,cw4,cw3,cw2,cw7,cw8])
def ustd7 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw42,cw4,cw3,cw2,cw6,cw8])
def ustd8 : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw42,cw4,cw3,cw2,cw6,cw7])
def ustd9 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw42,cw4,cw1,cw6,cw7,cw8])
def ustda : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw42,cw4,cw1,cw6,cw7,cw8])
def ustdb : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw42,cw4,cw1,cw6,cw7,cw8])
def ustdc : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw42,cw4,cw1,cw6,cw7,cw8])
def ustdd : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw42,cw4,cw1,cw3,cw7,cw8])
def ustde : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw42,cw4,cw1,cw3,cw7,cw8])
def ustdf : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw42,cw4,cw1,cw3,cw6,cw8])
def ustdg : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw42,cw4,cw1,cw3,cw6,cw7])
def ustdh : SearchState := (1,0xfc00000000000000000000000,[cw55,cw4,cw2,cw1,cw3,cw5,cw6,cw7,cw8])
def ustdi : SearchState := (1,0xf000000fc003ffff1041041041041041,[cw115,cw4,cw2,cw3,cw5,cw6,cw7,cw8])
def ustdj : SearchState := (0,0xf000000fc003ffff1041041041041041,[cw115,cw55,cw4,cw2,cw3,cw5,cw6,cw7,cw8])
def ustdk : SearchState := (0,0xf000000fc003ffff1041041041041041,[cw115,cw1,cw4,cw2,cw3,cw5,cw6,cw7,cw8])
def ustdl : SearchState := (1,0xffffc00006186186186186186,[cw116,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def ustdm : SearchState := (0,0xffffc00006186186186186186,[cw116,cw55,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def ustdn : SearchState := (0,0xffffc00006186186186186186,[cw116,cw3,cw4,cw2,cw1,cw5,cw6,cw7,cw8])
def ustdo : SearchState := (1,0xfff000fc00000000c30c30c30c30c30,[cw117,cw4,cw2,cw1,cw3,cw6,cw7,cw8])
def ustdp : SearchState := (0,0xfff000fc00000000c30c30c30c30c30,[cw117,cw55,cw4,cw2,cw1,cw3,cw6,cw7,cw8])
def ustdq : SearchState := (0,0xfff000fc00000000c30c30c30c30c30,[cw117,cw5,cw4,cw2,cw1,cw3,cw6,cw7,cw8])
def ustdr : SearchState := (1,0xfc003ffc00000005145145145145145,[cw118,cw4,cw2,cw1,cw3,cw5,cw7,cw8])
def ustds : SearchState := (0,0xfc003ffc00000005145145145145145,[cw118,cw55,cw4,cw2,cw1,cw3,cw5,cw7,cw8])
def ustdt : SearchState := (0,0xfc003ffc00000005145145145145145,[cw118,cw6,cw4,cw2,cw1,cw3,cw5,cw7,cw8])
def ustdu : SearchState := (1,0xfc0fc0fc0fc00410410410410410,[cw119,cw4,cw2,cw1,cw3,cw5,cw6,cw8])
def ustdv : SearchState := (0,0xfc0fc0fc0fc00410410410410410,[cw119,cw55,cw4,cw2,cw1,cw3,cw5,cw6,cw8])
def ustdw : SearchState := (0,0xfc0fc0fc0fc00410410410410410,[cw119,cw7,cw4,cw2,cw1,cw3,cw5,cw6,cw8])
def ustdx : SearchState := (1,0xfff03f0008a28a28a28a28a28,[cw120,cw4,cw2,cw1,cw3,cw5,cw6,cw7])
def ustdy : SearchState := (0,0xfff03f0008a28a28a28a28a28,[cw120,cw55,cw4,cw2,cw1,cw3,cw5,cw6,cw7])
def ustdz : SearchState := (0,0xfff03f0008a28a28a28a28a28,[cw120,cw8,cw4,cw2,cw1,cw3,cw5,cw6,cw7])
def uste0 : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw55,cw1,cw3,cw5,cw6,cw7,cw8])
def uste1 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw55,cw1,cw3,cw5,cw6,cw7,cw8])
def uste2 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw55,cw1,cw3,cw5,cw6,cw7,cw8])
def uste3 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw55,cw2,cw1,cw3,cw6,cw7,cw8])
def uste4 : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw55,cw2,cw1,cw3,cw5,cw6,cw7])
def uste5 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw55,cw2,cw1,cw3,cw5,cw6,cw7])
def uste6 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw55,cw2,cw1,cw3,cw5,cw6,cw7])
def uste7 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw55,cw4,cw1,cw5,cw6,cw7,cw8])
def uste8 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw55,cw4,cw1,cw5,cw6,cw7,cw8])
def uste9 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw55,cw4,cw1,cw5,cw6,cw7,cw8])
def ustea : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw55,cw4,cw1,cw3,cw5,cw7,cw8])
def usteb : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw55,cw4,cw2,cw5,cw6,cw7,cw8])
def ustec : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw55,cw4,cw2,cw3,cw5,cw7,cw8])
def usted : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw55,cw4,cw2,cw3,cw5,cw7,cw8])
def ustee : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw55,cw4,cw2,cw3,cw5,cw7,cw8])
def ustef : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw55,cw4,cw2,cw1,cw5,cw7,cw8])
def usteg : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw55,cw4,cw2,cw1,cw5,cw7,cw8])
def usteh : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw55,cw4,cw2,cw1,cw5,cw7,cw8])
def ustei : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw55,cw4,cw2,cw1,cw3,cw6,cw8])
def ustej : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw55,cw4,cw2,cw1,cw3,cw6,cw8])
def ustek : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw55,cw4,cw2,cw1,cw3,cw6,cw8])
def ustel : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw55,cw4,cw2,cw1,cw3,cw6,cw7])
def ustem : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw55,cw4,cw2,cw1,cw3,cw6,cw7])
def usten : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw55,cw4,cw2,cw1,cw3,cw6,cw7])
def usteo : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw55,cw4,cw2,cw1,cw3,cw5,cw6])
def ustep : SearchState := (1,0x3f0000000000000000000000000,[cw22,cw4,cw6,cw1,cw3,cw5,cw2,cw7,cw8])
def usteq : SearchState := (1,0xf00003f00003ffff1041041041041041,[cw121,cw4,cw6,cw3,cw5,cw2,cw7,cw8])
def uster : SearchState := (0,0xf00003f00003ffff1041041041041041,[cw121,cw22,cw4,cw6,cw3,cw5,cw2,cw7,cw8])
def ustes : SearchState := (0,0xf00003f00003ffff1041041041041041,[cw121,cw1,cw4,cw6,cw3,cw5,cw2,cw7,cw8])
def ustet : SearchState := (1,0x3f03ffc00006186186186186186,[cw122,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def usteu : SearchState := (0,0x3f03ffc00006186186186186186,[cw122,cw22,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def ustev : SearchState := (0,0x3f03ffc00006186186186186186,[cw122,cw3,cw4,cw6,cw1,cw5,cw2,cw7,cw8])
def ustew : SearchState := (1,0xfff03f0000000000c30c30c30c30c30,[cw123,cw4,cw6,cw1,cw3,cw2,cw7,cw8])
def ustex : SearchState := (0,0xfff03f0000000000c30c30c30c30c30,[cw123,cw22,cw4,cw6,cw1,cw3,cw2,cw7,cw8])
def ustey : SearchState := (0,0xfff03f0000000000c30c30c30c30c30,[cw123,cw5,cw4,cw6,cw1,cw3,cw2,cw7,cw8])
def ustez : SearchState := (1,0xf03f03ffc000003f2082082082082082,[cw124,cw4,cw6,cw1,cw3,cw5,cw7,cw8])
def ustf0 : SearchState := (0,0xf03f03ffc000003f2082082082082082,[cw124,cw22,cw4,cw6,cw1,cw3,cw5,cw7,cw8])
def ustf1 : SearchState := (0,0xf03f03ffc000003f2082082082082082,[cw124,cw2,cw4,cw6,cw1,cw3,cw5,cw7,cw8])
def ustf2 : SearchState := (1,0xfff000fc0fc00410410410410410,[cw125,cw4,cw6,cw1,cw3,cw5,cw2,cw8])
def ustf3 : SearchState := (0,0xfff000fc0fc00410410410410410,[cw125,cw22,cw4,cw6,cw1,cw3,cw5,cw2,cw8])
def ustf4 : SearchState := (0,0xfff000fc0fc00410410410410410,[cw125,cw7,cw4,cw6,cw1,cw3,cw5,cw2,cw8])
def ustf5 : SearchState := (1,0x3f03f03f0008a28a28a28a28a28,[cw126,cw4,cw6,cw1,cw3,cw5,cw2,cw7])
def ustf6 : SearchState := (0,0x3f03f03f0008a28a28a28a28a28,[cw126,cw22,cw4,cw6,cw1,cw3,cw5,cw2,cw7])
def ustf7 : SearchState := (0,0x3f03f03f0008a28a28a28a28a28,[cw126,cw8,cw4,cw6,cw1,cw3,cw5,cw2,cw7])
def ustf8 : SearchState := (1,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw22,cw1,cw3,cw5,cw2,cw7,cw8])
def ustf9 : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw4,cw22,cw1,cw3,cw5,cw2,cw7,cw8])
def ustfa : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw6,cw22,cw1,cw3,cw5,cw2,cw7,cw8])
def ustfb : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw22,cw6,cw3,cw5,cw2,cw7,cw8])
def ustfc : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw22,cw6,cw1,cw3,cw2,cw7,cw8])
def ustfd : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw22,cw6,cw1,cw3,cw5,cw2,cw7])
def ustfe : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw22,cw6,cw1,cw3,cw5,cw2,cw7])
def ustff : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw22,cw6,cw1,cw3,cw5,cw2,cw7])
def ustfg : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw22,cw4,cw3,cw5,cw2,cw7,cw8])
def ustfh : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw22,cw4,cw3,cw5,cw2,cw7,cw8])
def ustfi : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw22,cw4,cw3,cw5,cw2,cw7,cw8])
def ustfj : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw22,cw4,cw1,cw5,cw2,cw7,cw8])
def ustfk : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw22,cw4,cw1,cw5,cw2,cw7,cw8])
def ustfl : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw22,cw4,cw1,cw5,cw2,cw7,cw8])
def ustfm : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw5,cw22,cw4,cw1,cw3,cw2,cw7,cw8])
def ustfn : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw22,cw4,cw1,cw3,cw5,cw7,cw8])
def ustfo : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw22,cw4,cw6,cw5,cw2,cw7,cw8])
def ustfp : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw22,cw4,cw6,cw1,cw5,cw7,cw8])
def ustfq : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw22,cw4,cw6,cw1,cw5,cw7,cw8])
def ustfr : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw22,cw4,cw6,cw1,cw5,cw7,cw8])
def ustfs : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw22,cw4,cw6,cw1,cw3,cw2,cw8])
def ustft : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw22,cw4,cw6,cw1,cw3,cw2,cw8])
def ustfu : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw22,cw4,cw6,cw1,cw3,cw2,cw8])
def ustfv : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw22,cw4,cw6,cw1,cw3,cw2,cw7])
def ustfw : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw22,cw4,cw6,cw1,cw3,cw2,cw7])
def ustfx : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw22,cw4,cw6,cw1,cw3,cw2,cw7])
def ustfy : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw22,cw4,cw6,cw1,cw3,cw5,cw2])
def ustfz : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw4,cw7,cw1,cw3,cw5,cw2,cw6,cw8])
def ustg0 : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw4,cw7,cw3,cw5,cw2,cw6,cw8])
def ustg1 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw4,cw7,cw3,cw5,cw2,cw6,cw8])
def ustg2 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw4,cw7,cw3,cw5,cw2,cw6,cw8])
def ustg3 : SearchState := (1,0xfc003ffc00006186186186186186,[cw128,cw4,cw7,cw1,cw5,cw2,cw6,cw8])
def ustg4 : SearchState := (0,0xf000fc003fffffff71c71c71c71c71c7,[cw129,cw1,cw4,cw7,cw5,cw2,cw6,cw8])
def ustg5 : SearchState := (1,0xf03ffc0ffffc003f6186186186186186,[cw130,cw4,cw7,cw1,cw5,cw6,cw8])
def ustg6 : SearchState := (0,0xf03ffc0ffffc003f6186186186186186,[cw130,cw128,cw4,cw7,cw1,cw5,cw6,cw8])
def ustg7 : SearchState := (0,0xf03ffc0ffffc003f6186186186186186,[cw130,cw2,cw4,cw7,cw1,cw5,cw6,cw8])
def ustg8 : SearchState := (1,0xfc0fff03ffc000071c71c71c71c71c7,[cw131,cw4,cw7,cw1,cw5,cw2,cw8])
def ustg9 : SearchState := (0,0xfc0fff03ffc000071c71c71c71c71c7,[cw131,cw128,cw4,cw7,cw1,cw5,cw2,cw8])
def ustga : SearchState := (0,0xfc0fff03ffc000071c71c71c71c71c7,[cw131,cw6,cw4,cw7,cw1,cw5,cw2,cw8])
def ustgb : SearchState := (1,0xffffc0fc0fc08618618618618618,[cw132,cw128,cw1,cw5,cw2,cw6,cw8])
def ustgc : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw4,cw128,cw1,cw5,cw2,cw6,cw8])
def ustgd : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw7,cw128,cw1,cw5,cw2,cw6,cw8])
def ustge : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw128,cw7,cw1,cw2,cw6,cw8])
def ustgf : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw128,cw7,cw1,cw2,cw6,cw8])
def ustgg : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw128,cw7,cw1,cw2,cw6,cw8])
def ustgh : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw128,cw7,cw1,cw5,cw2,cw6])
def ustgi : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw128,cw7,cw1,cw5,cw2,cw6])
def ustgj : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw128,cw7,cw1,cw5,cw2,cw6])
def ustgk : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw128,cw4,cw1,cw2,cw6,cw8])
def ustgl : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw128,cw4,cw1,cw2,cw6,cw8])
def ustgm : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw128,cw4,cw1,cw2,cw6,cw8])
def ustgn : SearchState := (1,0xfc003fffffc08e38e38e38e38e38,[cw40,cw128,cw4,cw1,cw5,cw2,cw6])
def ustgo : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw128,cw4,cw1,cw5,cw2,cw6])
def ustgp : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw8,cw128,cw4,cw1,cw5,cw2,cw6])
def ustgq : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw128,cw4,cw7,cw5,cw2,cw8])
def ustgr : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw128,cw4,cw7,cw5,cw2,cw8])
def ustgs : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw128,cw4,cw7,cw5,cw2,cw8])
def ustgt : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw128,cw4,cw7,cw1,cw2,cw6])
def ustgu : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw128,cw4,cw7,cw1,cw2,cw6])
def ustgv : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw128,cw4,cw7,cw1,cw2,cw6])
def ustgw : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw128,cw4,cw7,cw1,cw5,cw8])
def ustgx : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw75,cw4,cw7,cw1,cw5,cw2,cw6,cw8])
def ustgy : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw3,cw4,cw7,cw1,cw5,cw2,cw6,cw8])
def ustgz : SearchState := (1,0xffffc00000000000c30c30c30c30c30,[cw133,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def usth0 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw75,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def usth1 : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw5,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def usth2 : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw4,cw7,cw1,cw3,cw5,cw6,cw8])
def usth3 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw4,cw7,cw1,cw3,cw5,cw6,cw8])
def usth4 : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw4,cw7,cw1,cw3,cw5,cw6,cw8])
def usth5 : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw4,cw7,cw1,cw3,cw5,cw2,cw8])
def usth6 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw4,cw7,cw1,cw3,cw5,cw2,cw8])
def usth7 : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw4,cw7,cw1,cw3,cw5,cw2,cw8])
def usth8 : SearchState := (1,0xfc003f03f0008a28a28a28a28a28,[cw136,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def usth9 : SearchState := (0,0xfc003f03f0008a28a28a28a28a28,[cw136,cw75,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def ustha : SearchState := (0,0xfc003f03f0008a28a28a28a28a28,[cw136,cw8,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def usthb : SearchState := (1,0xffffc0fc0fc08618618618618618,[cw132,cw75,cw1,cw3,cw5,cw2,cw6,cw8])
def usthc : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw75,cw1,cw3,cw2,cw6,cw8])
def usthd : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw132,cw75,cw1,cw3,cw2,cw6,cw8])
def usthe : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw5,cw75,cw1,cw3,cw2,cw6,cw8])
def usthf : SearchState := (1,0xffffffffffc08e38e38e38e38e38,[cw137,cw75,cw1,cw3,cw5,cw2,cw6])
def usthg : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw132,cw75,cw1,cw3,cw5,cw2,cw6])
def usthh : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw8,cw75,cw1,cw3,cw5,cw2,cw6])
def usthi : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw132,cw3,cw5,cw2,cw6,cw8])
def usthj : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw132,cw3,cw5,cw2,cw6,cw8])
def usthk : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw132,cw3,cw5,cw2,cw6,cw8])
def usthl : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw75,cw132,cw1,cw3,cw2,cw6,cw8])
def usthm : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw132,cw1,cw3,cw5,cw6,cw8])
def usthn : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw132,cw1,cw3,cw5,cw6,cw8])
def ustho : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw132,cw1,cw3,cw5,cw6,cw8])
def usthp : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw132,cw1,cw3,cw5,cw2,cw8])
def usthq : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw132,cw1,cw3,cw5,cw2,cw8])
def usthr : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw132,cw1,cw3,cw5,cw2,cw8])
def usths : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw132,cw75,cw5,cw2,cw6,cw8])
def ustht : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw132,cw75,cw3,cw5,cw2,cw8])
def usthu : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw132,cw75,cw3,cw5,cw2,cw8])
def usthv : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw132,cw75,cw3,cw5,cw2,cw8])
def usthw : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw132,cw75,cw1,cw5,cw6,cw8])
def usthx : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw132,cw75,cw1,cw5,cw6,cw8])
def usthy : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw132,cw75,cw1,cw5,cw6,cw8])
def usthz : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw132,cw75,cw1,cw5,cw2,cw8])
def usti0 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw132,cw75,cw1,cw5,cw2,cw8])
def usti1 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw132,cw75,cw1,cw5,cw2,cw8])
def usti2 : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw132,cw75,cw1,cw3,cw2,cw6])
def usti3 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw132,cw75,cw1,cw3,cw2,cw6])
def usti4 : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw132,cw75,cw1,cw3,cw2,cw6])
def usti5 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw132,cw75,cw1,cw3,cw5,cw8])
def usti6 : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw4,cw75,cw1,cw3,cw5,cw2,cw6,cw8])
def usti7 : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw7,cw75,cw1,cw3,cw5,cw2,cw6,cw8])
def usti8 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw75,cw7,cw1,cw3,cw2,cw6,cw8])
def usti9 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw75,cw7,cw1,cw3,cw2,cw6,cw8])
def ustia : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw75,cw7,cw1,cw3,cw2,cw6,cw8])
def ustib : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw75,cw7,cw1,cw3,cw5,cw2,cw6])
def ustic : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw43,cw75,cw1,cw3,cw5,cw2,cw6])
def ustid : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw7,cw75,cw1,cw3,cw5,cw2,cw6])
def ustie : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw75,cw7,cw1,cw3,cw2,cw6])
def ustif : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw75,cw7,cw1,cw3,cw2,cw6])
def ustig : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw5,cw75,cw7,cw1,cw3,cw2,cw6])
def ustih : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw43,cw7,cw3,cw5,cw2,cw6])
def ustii : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw43,cw7,cw3,cw5,cw2,cw6])
def ustij : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw43,cw7,cw3,cw5,cw2,cw6])
def ustik : SearchState := (1,0xffffc00000000000c30c30c30c30c30,[cw133,cw43,cw7,cw1,cw3,cw2,cw6])
def ustil : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw75,cw43,cw7,cw1,cw3,cw2,cw6])
def ustim : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw5,cw43,cw7,cw1,cw3,cw2,cw6])
def ustin : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw43,cw7,cw1,cw3,cw5,cw6])
def ustio : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw43,cw7,cw1,cw3,cw5,cw6])
def ustip : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw43,cw7,cw1,cw3,cw5,cw6])
def ustiq : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw43,cw7,cw1,cw3,cw5,cw2])
def ustir : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw43,cw7,cw1,cw3,cw5,cw2])
def ustis : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw43,cw7,cw1,cw3,cw5,cw2])
def ustit : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw43,cw75,cw1,cw3,cw2,cw6])
def ustiu : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw43,cw75,cw1,cw3,cw2,cw6])
def ustiv : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw43,cw75,cw1,cw3,cw2,cw6])
def ustiw : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw43,cw75,cw7,cw5,cw2,cw6])
def ustix : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw43,cw75,cw7,cw3,cw5,cw2])
def ustiy : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw43,cw75,cw7,cw3,cw5,cw2])
def ustiz : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw43,cw75,cw7,cw3,cw5,cw2])
def ustj0 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw43,cw75,cw7,cw1,cw5,cw6])
def ustj1 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw43,cw75,cw7,cw1,cw5,cw6])
def ustj2 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw43,cw75,cw7,cw1,cw5,cw6])
def ustj3 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw43,cw75,cw7,cw1,cw5,cw2])
def ustj4 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw43,cw75,cw7,cw1,cw5,cw2])
def ustj5 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw43,cw75,cw7,cw1,cw5,cw2])
def ustj6 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw43,cw75,cw7,cw1,cw3,cw5])
def ustj7 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw75,cw7,cw1,cw3,cw5,cw2,cw6])
def ustj8 : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw75,cw7,cw1,cw3,cw5,cw2,cw6])
def ustj9 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw75,cw4,cw1,cw3,cw2,cw6,cw8])
def ustja : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw75,cw4,cw1,cw3,cw2,cw6,cw8])
def ustjb : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw75,cw4,cw1,cw3,cw2,cw6,cw8])
def ustjc : SearchState := (1,0xfc003fffffc08e38e38e38e38e38,[cw40,cw75,cw4,cw1,cw3,cw5,cw2,cw6])
def ustjd : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw40,cw75,cw1,cw3,cw5,cw2,cw6])
def ustje : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw4,cw75,cw1,cw3,cw5,cw2,cw6])
def ustjf : SearchState := (0,0x3ffc00000000000000000000,[cw138,cw40,cw75,cw4,cw1,cw5,cw2,cw6])
def ustjg : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw75,cw4,cw1,cw3,cw2,cw6])
def ustjh : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw40,cw75,cw4,cw1,cw3,cw2,cw6])
def ustji : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw5,cw75,cw4,cw1,cw3,cw2,cw6])
def ustjj : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw40,cw4,cw3,cw5,cw2,cw6])
def ustjk : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw40,cw4,cw3,cw5,cw2,cw6])
def ustjl : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw40,cw4,cw3,cw5,cw2,cw6])
def ustjm : SearchState := (1,0xffffc00000000000c30c30c30c30c30,[cw133,cw40,cw4,cw1,cw3,cw2,cw6])
def ustjn : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw75,cw40,cw4,cw1,cw3,cw2,cw6])
def ustjo : SearchState := (0,0xffffc00000000000c30c30c30c30c30,[cw133,cw5,cw40,cw4,cw1,cw3,cw2,cw6])
def ustjp : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw40,cw4,cw1,cw3,cw5,cw6])
def ustjq : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw40,cw4,cw1,cw3,cw5,cw6])
def ustjr : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw40,cw4,cw1,cw3,cw5,cw6])
def ustjs : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw40,cw4,cw1,cw3,cw5,cw2])
def ustjt : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw40,cw4,cw1,cw3,cw5,cw2])
def ustju : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw40,cw4,cw1,cw3,cw5,cw2])
def ustjv : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw40,cw75,cw1,cw3,cw2,cw6])
def ustjw : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw40,cw75,cw1,cw3,cw2,cw6])
def ustjx : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw40,cw75,cw1,cw3,cw2,cw6])
def ustjy : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw40,cw75,cw4,cw5,cw2,cw6])
def ustjz : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw40,cw75,cw4,cw3,cw5,cw2])
def ustk0 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw40,cw75,cw4,cw3,cw5,cw2])
def ustk1 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw40,cw75,cw4,cw3,cw5,cw2])
def ustk2 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw40,cw75,cw4,cw1,cw5,cw6])
def ustk3 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw40,cw75,cw4,cw1,cw5,cw6])
def ustk4 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw40,cw75,cw4,cw1,cw5,cw6])
def ustk5 : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw40,cw75,cw4,cw1,cw5,cw2])
def ustk6 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw40,cw75,cw4,cw1,cw5,cw2])
def ustk7 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw40,cw75,cw4,cw1,cw5,cw2])
def ustk8 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw40,cw75,cw4,cw1,cw3,cw5])
def ustk9 : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw75,cw4,cw1,cw3,cw5,cw2,cw6])
def ustka : SearchState := (0,0xfc003fffffc08e38e38e38e38e38,[cw40,cw8,cw75,cw4,cw1,cw3,cw5,cw2,cw6])
def ustkb : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw75,cw4,cw7,cw5,cw2,cw6,cw8])
def ustkc : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw75,cw4,cw7,cw3,cw5,cw2,cw8])
def ustkd : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw75,cw4,cw7,cw3,cw5,cw2,cw8])
def ustke : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw75,cw4,cw7,cw3,cw5,cw2,cw8])
def ustkf : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw75,cw4,cw7,cw1,cw5,cw6,cw8])
def ustkg : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw75,cw4,cw7,cw1,cw5,cw6,cw8])
def ustkh : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw75,cw4,cw7,cw1,cw5,cw6,cw8])
def ustki : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw75,cw4,cw7,cw1,cw5,cw2,cw8])
def ustkj : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw75,cw4,cw7,cw1,cw5,cw2,cw8])
def ustkk : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw75,cw4,cw7,cw1,cw5,cw2,cw8])
def ustkl : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw75,cw4,cw7,cw1,cw3,cw2,cw6])
def ustkm : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw75,cw4,cw7,cw1,cw3,cw2,cw6])
def ustkn : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw75,cw4,cw7,cw1,cw3,cw2,cw6])
def ustko : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw75,cw4,cw7,cw1,cw3,cw5,cw8])
def ustkp : SearchState := (3,0xffffff03f0008a28a28a28a28a28,[cw43,cw1,cw3,cw5,cw2,cw6,cw7])
def ustkq : SearchState := (1,0x3f0000000000000000000,[cw29,cw43,cw1,cw3,cw5,cw2,cw6,cw7])
def ustkr : SearchState := (1,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw3,cw5,cw2,cw6,cw7])
def ustks : SearchState := (1,0x3f0000000000000000000000,[cw53,cw43,cw3,cw1,cw5,cw2,cw6,cw7])
def ustkt : SearchState := (1,0xfffffffff000ebaebaebaebaebae,[cw140,cw43,cw3,cw1,cw5,cw2,cw6,cw7])
def ustku : SearchState := (1,0x820820820820820,[cw78,cw43,cw5,cw1,cw3,cw2,cw6,cw7])
def ustkv : SearchState := (2,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw1,cw3,cw2,cw6,cw7])
def ustkw : SearchState := (0,0x3f0000000000000000000,[cw29,cw85,cw1,cw43,cw3,cw2,cw6,cw7])
def ustkx : SearchState := (0,0xffffffffff03ffff9e79e79e79e79e79,[cw141,cw85,cw1,cw43,cw3,cw2,cw6,cw7])
def ustky : SearchState := (0,0x3f0000000000000000000000,[cw53,cw85,cw3,cw43,cw1,cw2,cw6,cw7])
def ustkz : SearchState := (0,0xffffffffffff000efbefbefbefbefbe,[cw142,cw85,cw3,cw43,cw1,cw2,cw6,cw7])
def ustl0 : SearchState := (0,0x3f000fc00000000000000000000000,[cw109,cw85,cw2,cw43,cw1,cw3,cw6,cw7])
def ustl1 : SearchState := (0,0xffffffffff03f03faebaebaebaebaeba,[cw143,cw85,cw2,cw43,cw1,cw3,cw6,cw7])
def ustl2 : SearchState := (1,0xfc003f0000000000000000000000000,[cw111,cw85,cw43,cw1,cw3,cw2,cw7])
def ustl3 : SearchState := (0,0xfc003f0000000000000000000000000,[cw111,cw85,cw6,cw43,cw1,cw3,cw2,cw7])
def ustl4 : SearchState := (0,0xfffffffff03f000df7df7df7df7df7d,[cw144,cw85,cw6,cw43,cw1,cw3,cw2,cw7])
def ustl5 : SearchState := (0,0xfc00000000000410410410410410,[cw113,cw85,cw7,cw43,cw1,cw3,cw2,cw6])
def ustl6 : SearchState := (1,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw7,cw43,cw1,cw3,cw2,cw6])
def ustl7 : SearchState := (0,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw85,cw7,cw43,cw1,cw3,cw2,cw6])
def ustl8 : SearchState := (1,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw1,cw85,cw3,cw2,cw6,cw7])
def ustl9 : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw85,cw3,cw2,cw6,cw7])
def ustla : SearchState := (1,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw2,cw85,cw1,cw3,cw6,cw7])
def ustlb : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw85,cw1,cw3,cw6,cw7])
def ustlc : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw85,cw43,cw2,cw6,cw7])
def ustld : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw85,cw43,cw2,cw6,cw7])
def ustle : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw85,cw43,cw3,cw6,cw7])
def ustlf : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw85,cw43,cw3,cw6,cw7])
def ustlg : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw85,cw43,cw3,cw2,cw7])
def ustlh : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw85,cw43,cw3,cw2,cw7])
def ustli : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw85,cw43,cw3,cw2,cw7])
def ustlj : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw85,cw43,cw3,cw2,cw7])
def ustlk : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw85,cw43,cw3,cw2,cw6])
def ustll : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw85,cw43,cw1,cw6,cw7])
def ustlm : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw85,cw43,cw1,cw6,cw7])
def ustln : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw85,cw43,cw1,cw6,cw7])
def ustlo : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw85,cw43,cw1,cw6,cw7])
def ustlp : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw85,cw43,cw1,cw3,cw7])
def ustlq : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw85,cw43,cw1,cw3,cw7])
def ustlr : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw85,cw43,cw1,cw3,cw6])
def ustls : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw5,cw1,cw3,cw2,cw6,cw7])
def ustlt : SearchState := (1,0xfc00000000000000000000000,[cw55,cw43,cw2,cw1,cw3,cw5,cw6,cw7])
def ustlu : SearchState := (1,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw1,cw3,cw5,cw6,cw7])
def ustlv : SearchState := (1,0x3f0000000000000000000000000,[cw22,cw43,cw6,cw1,cw3,cw5,cw2,cw7])
def ustlw : SearchState := (1,0xfc0ffffff03f000db6db6db6db6db6d,[cw147,cw43,cw6,cw1,cw3,cw5,cw2,cw7])
def ustlx : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw43,cw7,cw1,cw3,cw5,cw2,cw6])
def ustly : SearchState := (1,0xfc003ffc00006186186186186186,[cw128,cw43,cw7,cw1,cw5,cw2,cw6])
def ustlz : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw75,cw43,cw7,cw1,cw5,cw2,cw6])
def ustm0 : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw3,cw43,cw7,cw1,cw5,cw2,cw6])
def ustm1 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw75,cw43,cw1,cw3,cw2,cw6])
def ustm2 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw75,cw43,cw1,cw3,cw2,cw6])
def ustm3 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw75,cw43,cw1,cw3,cw2,cw6])
def ustm4 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw75,cw43,cw7,cw5,cw2,cw6])
def ustm5 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw75,cw43,cw7,cw3,cw5,cw2])
def ustm6 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw75,cw43,cw7,cw3,cw5,cw2])
def ustm7 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw75,cw43,cw7,cw3,cw5,cw2])
def ustm8 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw75,cw43,cw7,cw1,cw5,cw6])
def ustm9 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw75,cw43,cw7,cw1,cw5,cw6])
def ustma : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw75,cw43,cw7,cw1,cw5,cw6])
def ustmb : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw75,cw43,cw7,cw1,cw5,cw2])
def ustmc : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw75,cw43,cw7,cw1,cw5,cw2])
def ustmd : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw75,cw43,cw7,cw1,cw5,cw2])
def ustme : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw75,cw43,cw7,cw1,cw3,cw5])
def ustmf : SearchState := (1,0xffffffffffc08e38e38e38e38e38,[cw137,cw43,cw7,cw1,cw3,cw5,cw2,cw6])
def ustmg : SearchState := (2,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw43,cw5,cw2,cw6,cw7])
def ustmh : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw43,cw5,cw2,cw6,cw7])
def ustmi : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw43,cw3,cw2,cw6,cw7])
def ustmj : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw43,cw3,cw5,cw6,cw7])
def ustmk : SearchState := (1,0xf000ffffff03f03f8a28a28a28a28a28,[cw148,cw1,cw2,cw3,cw5,cw6,cw7])
def ustml : SearchState := (0,0xf000ffffff03f03f8a28a28a28a28a28,[cw148,cw0,cw1,cw2,cw3,cw5,cw6,cw7])
def ustmm : SearchState := (0,0xf000ffffff03f03f8a28a28a28a28a28,[cw148,cw43,cw1,cw2,cw3,cw5,cw6,cw7])
def ustmn : SearchState := (1,0xf00000003ffc003f6186186186186186,[cw9,cw1,cw2,cw43,cw5,cw6,cw7])
def ustmo : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw0,cw1,cw2,cw43,cw5,cw6,cw7])
def ustmp : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw3,cw1,cw2,cw43,cw5,cw6,cw7])
def ustmq : SearchState := (1,0xffff00000000003f0c30c30c30c30c30,[cw11,cw1,cw2,cw43,cw3,cw6,cw7])
def ustmr : SearchState := (0,0xffff00000000003f0c30c30c30c30c30,[cw11,cw0,cw1,cw2,cw43,cw3,cw6,cw7])
def ustms : SearchState := (0,0xffff00000000003f0c30c30c30c30c30,[cw11,cw5,cw1,cw2,cw43,cw3,cw6,cw7])
def ustmt : SearchState := (1,0xffc003f00000003f5145145145145145,[cw12,cw1,cw2,cw43,cw3,cw5,cw7])
def ustmu : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw0,cw1,cw2,cw43,cw3,cw5,cw7])
def ustmv : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw6,cw1,cw2,cw43,cw3,cw5,cw7])
def ustmw : SearchState := (1,0xf000fc0000fc0fff0410410410410410,[cw13,cw1,cw2,cw43,cw3,cw5,cw6])
def ustmx : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw0,cw1,cw2,cw43,cw3,cw5,cw6])
def ustmy : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw7,cw1,cw2,cw43,cw3,cw5,cw6])
def ustmz : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw0,cw43,cw3,cw5,cw6,cw7])
def ustn0 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw0,cw43,cw3,cw5,cw6,cw7])
def ustn1 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw2,cw0,cw43,cw3,cw5,cw6,cw7])
def ustn2 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw0,cw2,cw43,cw5,cw6,cw7])
def ustn3 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw0,cw2,cw43,cw5,cw6,cw7])
def ustn4 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw0,cw2,cw43,cw5,cw6,cw7])
def ustn5 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw0,cw2,cw43,cw3,cw5,cw7])
def ustn6 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw0,cw2,cw43,cw3,cw5,cw7])
def ustn7 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw0,cw2,cw43,cw3,cw5,cw7])
def ustn8 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw0,cw1,cw43,cw5,cw6,cw7])
def ustn9 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw0,cw1,cw43,cw5,cw6,cw7])
def ustna : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw0,cw1,cw43,cw5,cw6,cw7])
def ustnb : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw0,cw1,cw43,cw3,cw5,cw7])
def ustnc : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw0,cw1,cw43,cw3,cw5,cw7])
def ustnd : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw0,cw1,cw43,cw3,cw5,cw7])
def ustne : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw43,cw3,cw5,cw6,cw7])
def ustnf : SearchState := (3,0xffc003f00003ffff5145145145145145,[cw17,cw43,cw3,cw5,cw2,cw7])
def ustng : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw43,cw3,cw5,cw2,cw7])
def ustnh : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw43,cw3,cw5,cw2,cw7])
def ustni : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw43,cw3,cw5,cw2,cw7])
def ustnj : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw43,cw3,cw5,cw2,cw6])
def ustnk : SearchState := (1,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw43,cw1,cw2,cw6,cw7])
def ustnl : SearchState := (3,0xf03f000ffffc003f6186186186186186,[cw18,cw43,cw1,cw5,cw6,cw7])
def ustnm : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw43,cw1,cw5,cw6,cw7])
def ustnn : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw43,cw1,cw5,cw6,cw7])
def ustno : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw43,cw1,cw5,cw6,cw7])
def ustnp : SearchState := (3,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw43,cw1,cw5,cw2,cw7])
def ustnq : SearchState := (1,0x3f03f0000000000000000000000,[cw149,cw41,cw43,cw1,cw5,cw2,cw7])
def ustnr : SearchState := (1,0xfc0fffffffff000fbefbefbefbefbef,[cw150,cw41,cw43,cw1,cw5,cw2,cw7])
def ustns : SearchState := (1,0x1041041041041041,[cw66,cw41,cw1,cw43,cw5,cw2,cw7])
def ustnt : SearchState := (2,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw1,cw43,cw5,cw2,cw7])
def ustnu : SearchState := (1,0xffc003f03fffffff71c71c71c71c71c7,[cw21,cw41,cw1,cw43,cw5,cw2,cw7])
def ustnv : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw41,cw5,cw43,cw1,cw2,cw7])
def ustnw : SearchState := (1,0xfff03f03ffc00007df7df7df7df7df7,[cw68,cw41,cw5,cw43,cw1,cw2,cw7])
def ustnx : SearchState := (1,0x2082082082082082,[cw69,cw41,cw2,cw43,cw1,cw5,cw7])
def ustny : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw2,cw43,cw1,cw5,cw7])
def ustnz : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw41,cw2,cw43,cw1,cw5,cw7])
def usto0 : SearchState := (1,0xfc00000000000000000000,[cw60,cw41,cw7,cw43,cw1,cw5,cw2])
def usto1 : SearchState := (1,0xfc0fff03ffc0fc075d75d75d75d75d7,[cw70,cw41,cw7,cw43,cw1,cw5,cw2])
def usto2 : SearchState := (1,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw41,cw5,cw2,cw7])
def usto3 : SearchState := (2,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw41,cw1,cw2,cw7])
def usto4 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw5,cw41,cw1,cw2,cw7])
def usto5 : SearchState := (1,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw41,cw1,cw5,cw7])
def usto6 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw41,cw43,cw2,cw7])
def usto7 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw41,cw43,cw5,cw7])
def usto8 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw41,cw43,cw5,cw7])
def usto9 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw41,cw43,cw5,cw2])
def ustoa : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw41,cw43,cw1,cw7])
def ustob : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw41,cw43,cw1,cw2])
def ustoc : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw41,cw43,cw1,cw2])
def ustod : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw41,cw43,cw1,cw5])
def ustoe : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw43,cw1,cw5,cw2,cw7])
def ustof : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw43,cw1,cw5,cw2,cw7])
def ustog : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw6,cw43,cw1,cw5,cw2,cw7])
def ustoh : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw43,cw1,cw3,cw6,cw7])
def ustoi : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw43,cw1,cw3,cw6,cw7])
def ustoj : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw43,cw1,cw3,cw2,cw7])
def ustok : SearchState := (1,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw43,cw1,cw3,cw2,cw7])
def ustol : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw43,cw1,cw3,cw2,cw6])
def ustom : SearchState := (0,0xfc00000000000820820820820820,[cw151,cw39,cw43,cw7,cw1,cw3,cw2,cw6])
def uston : SearchState := (1,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw43,cw7,cw1,cw3,cw2,cw6])
def ustoo : SearchState := (0,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw39,cw43,cw7,cw1,cw3,cw2,cw6])
def ustop : SearchState := (0,0xfc00000000000000000,[cw27,cw39,cw1,cw7,cw43,cw3,cw2,cw6])
def ustoq : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw7,cw43,cw3,cw2,cw6])
def ustor : SearchState := (0,0xfc00000000000000000000,[cw60,cw39,cw3,cw7,cw43,cw1,cw2,cw6])
def ustos : SearchState := (0,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw7,cw43,cw1,cw2,cw6])
def ustot : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw7,cw43,cw1,cw3,cw6])
def ustou : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw7,cw43,cw1,cw3,cw6])
def ustov : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw7,cw43,cw1,cw3,cw2])
def ustow : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw7,cw43,cw1,cw3,cw2])
def ustox : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw39,cw43,cw3,cw2,cw6])
def ustoy : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw7,cw1,cw39,cw43,cw3,cw2,cw6])
def ustoz : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw39,cw43,cw1,cw3,cw6])
def ustp0 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw2,cw39,cw43,cw1,cw3,cw6])
def ustp1 : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw39,cw7,cw3,cw2,cw6])
def ustp2 : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw39,cw7,cw1,cw3,cw6])
def ustp3 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw7,cw43,cw2,cw6])
def ustp4 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw7,cw43,cw2,cw6])
def ustp5 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw7,cw43,cw3,cw6])
def ustp6 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw7,cw43,cw3,cw6])
def ustp7 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw7,cw43,cw3,cw2])
def ustp8 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw7,cw43,cw3,cw2])
def ustp9 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw7,cw43,cw3,cw2])
def ustpa : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw7,cw43,cw3,cw2])
def ustpb : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw7,cw43,cw1,cw6])
def ustpc : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw7,cw43,cw1,cw6])
def ustpd : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw7,cw43,cw1,cw6])
def ustpe : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw7,cw43,cw1,cw6])
def ustpf : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw7,cw43,cw1,cw3])
def ustpg : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw7,cw43,cw1,cw3])
def ustph : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw43,cw1,cw3,cw2,cw6])
def ustpi : SearchState := (2,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw43,cw1,cw3,cw5,cw7])
def ustpj : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw43,cw1,cw3,cw5,cw7])
def ustpk : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw43,cw1,cw3,cw5,cw6])
def ustpl : SearchState := (1,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw7,cw43,cw1,cw3,cw5,cw2])
def ustpm : SearchState := (2,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw1,cw3,cw5,cw2,cw6,cw7])
def ustpn : SearchState := (0,0x3f0000000000000000000,[cw29,cw43,cw1,cw4,cw3,cw5,cw2,cw6,cw7])
def ustpo : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw4,cw3,cw5,cw2,cw6,cw7])
def ustpp : SearchState := (0,0x3f0000000000000000000000,[cw53,cw43,cw3,cw4,cw1,cw5,cw2,cw6,cw7])
def ustpq : SearchState := (0,0xfffffffff000ebaebaebaebaebae,[cw140,cw43,cw3,cw4,cw1,cw5,cw2,cw6,cw7])
def ustpr : SearchState := (0,0x820820820820820,[cw78,cw43,cw5,cw4,cw1,cw3,cw2,cw6,cw7])
def ustps : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw4,cw1,cw3,cw2,cw6,cw7])
def ustpt : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw5,cw4,cw1,cw3,cw2,cw6,cw7])
def ustpu : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw5,cw4,cw1,cw3,cw2,cw6,cw7])
def ustpv : SearchState := (0,0xfc00000000000000000000000,[cw55,cw43,cw2,cw4,cw1,cw3,cw5,cw6,cw7])
def ustpw : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw4,cw1,cw3,cw5,cw6,cw7])
def ustpx : SearchState := (0,0x3f0000000000000000000000000,[cw22,cw43,cw6,cw4,cw1,cw3,cw5,cw2,cw7])
def ustpy : SearchState := (0,0xfc0ffffff03f000db6db6db6db6db6d,[cw147,cw43,cw6,cw4,cw1,cw3,cw5,cw2,cw7])
def ustpz : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw43,cw7,cw4,cw1,cw3,cw5,cw2,cw6])
def ustq0 : SearchState := (1,0xffffffffffc08e38e38e38e38e38,[cw137,cw7,cw4,cw1,cw3,cw5,cw2,cw6])
def ustq1 : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw43,cw7,cw4,cw1,cw3,cw5,cw2,cw6])
def ustq2 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw43,cw3,cw5,cw2,cw6,cw7])
def ustq3 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw4,cw1,cw43,cw3,cw5,cw2,cw6,cw7])
def ustq4 : SearchState := (1,0xfffffffc0000e38e38e38e38e38e,[cw106,cw3,cw43,cw1,cw5,cw2,cw6,cw7])
def ustq5 : SearchState := (0,0xfffffffc0000e38e38e38e38e38e,[cw106,cw4,cw3,cw43,cw1,cw5,cw2,cw6,cw7])
def ustq6 : SearchState := (2,0xfffffffc00000008e38e38e38e38e38,[cw42,cw43,cw1,cw3,cw2,cw6,cw7])
def ustq7 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw43,cw1,cw3,cw2,cw6,cw7])
def ustq8 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw43,cw1,cw3,cw2,cw6,cw7])
def ustq9 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw43,cw1,cw3,cw2,cw6,cw7])
def ustqa : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw43,cw1,cw3,cw5,cw6,cw7])
def ustqb : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw43,cw1,cw3,cw5,cw6,cw7])
def ustqc : SearchState := (1,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw6,cw43,cw1,cw3,cw5,cw2,cw7])
def ustqd : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw4,cw6,cw43,cw1,cw3,cw5,cw2,cw7])
def ustqe : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw43,cw4,cw5,cw2,cw6,cw7])
def ustqf : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw43,cw4,cw5,cw2,cw6,cw7])
def ustqg : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw43,cw4,cw3,cw2,cw6,cw7])
def ustqh : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw43,cw4,cw3,cw5,cw6,cw7])
def ustqi : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw43,cw4,cw3,cw5,cw6,cw7])
def ustqj : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw43,cw4,cw3,cw5,cw2,cw7])
def ustqk : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw43,cw4,cw3,cw5,cw2,cw7])
def ustql : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw43,cw4,cw3,cw5,cw2,cw7])
def ustqm : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw43,cw4,cw3,cw5,cw2,cw7])
def ustqn : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw43,cw4,cw3,cw5,cw2,cw6])
def ustqo : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw43,cw4,cw1,cw2,cw6,cw7])
def ustqp : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw43,cw4,cw1,cw5,cw6,cw7])
def ustqq : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw43,cw4,cw1,cw5,cw6,cw7])
def ustqr : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw43,cw4,cw1,cw5,cw6,cw7])
def ustqs : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw43,cw4,cw1,cw5,cw6,cw7])
def ustqt : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw43,cw4,cw1,cw5,cw2,cw7])
def ustqu : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw43,cw4,cw1,cw5,cw2,cw7])
def ustqv : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw43,cw4,cw1,cw5,cw2,cw7])
def ustqw : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw6,cw43,cw4,cw1,cw5,cw2,cw7])
def ustqx : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw43,cw4,cw1,cw3,cw6,cw7])
def ustqy : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw43,cw4,cw1,cw3,cw6,cw7])
def ustqz : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw43,cw4,cw1,cw3,cw2,cw7])
def ustr0 : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw43,cw4,cw1,cw3,cw2,cw7])
def ustr1 : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw43,cw4,cw1,cw3,cw2,cw6])
def ustr2 : SearchState := (0,0xfc00000000000820820820820820,[cw151,cw39,cw43,cw4,cw1,cw3,cw2,cw6])
def ustr3 : SearchState := (1,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw39,cw4,cw1,cw3,cw2,cw6])
def ustr4 : SearchState := (0,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw39,cw43,cw4,cw1,cw3,cw2,cw6])
def ustr5 : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw39,cw43,cw1,cw3,cw2,cw6])
def ustr6 : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw43,cw1,cw3,cw2,cw6])
def ustr7 : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw43,cw1,cw3,cw2,cw6])
def ustr8 : SearchState := (0,0xfc00000000000000000,[cw27,cw39,cw1,cw43,cw4,cw3,cw2,cw6])
def ustr9 : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw43,cw4,cw3,cw2,cw6])
def ustra : SearchState := (0,0xfc00000000000000000000,[cw60,cw39,cw3,cw43,cw4,cw1,cw2,cw6])
def ustrb : SearchState := (0,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw43,cw4,cw1,cw2,cw6])
def ustrc : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw43,cw4,cw1,cw3,cw6])
def ustrd : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw43,cw4,cw1,cw3,cw6])
def ustre : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw43,cw4,cw1,cw3,cw2])
def ustrf : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw43,cw4,cw1,cw3,cw2])
def ustrg : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw39,cw4,cw3,cw2,cw6])
def ustrh : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw39,cw4,cw1,cw3,cw6])
def ustri : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw39,cw43,cw3,cw2,cw6])
def ustrj : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw4,cw1,cw39,cw43,cw3,cw2,cw6])
def ustrk : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw2,cw39,cw43,cw1,cw3,cw6])
def ustrl : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw43,cw1,cw3,cw6])
def ustrm : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw43,cw4,cw2,cw6])
def ustrn : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw43,cw4,cw2,cw6])
def ustro : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw43,cw4,cw3,cw6])
def ustrp : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw43,cw4,cw3,cw6])
def ustrq : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw43,cw4,cw3,cw2])
def ustrr : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw43,cw4,cw3,cw2])
def ustrs : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw43,cw4,cw3,cw2])
def ustrt : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw43,cw4,cw3,cw2])
def ustru : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw43,cw4,cw1,cw6])
def ustrv : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw43,cw4,cw1,cw6])
def ustrw : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw43,cw4,cw1,cw6])
def ustrx : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw43,cw4,cw1,cw6])
def ustry : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw43,cw4,cw1,cw3])
def ustrz : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw43,cw4,cw1,cw3])
def usts0 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw43,cw4,cw1,cw3,cw2,cw6])
def usts1 : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw43,cw4,cw1,cw3,cw2,cw6])
def usts2 : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw43,cw4,cw1,cw3,cw2,cw6])
def usts3 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw43,cw4,cw1,cw3,cw5,cw7])
def usts4 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw43,cw4,cw1,cw3,cw5,cw7])
def usts5 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw43,cw4,cw1,cw3,cw5,cw6])
def usts6 : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw7,cw43,cw4,cw1,cw3,cw5,cw2])
def usts7 : SearchState := (2,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw1,cw3,cw5,cw2,cw6,cw7])
def usts8 : SearchState := (0,0x3f0000000000000000000,[cw29,cw43,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def usts9 : SearchState := (0,0xf000ffffff03ffff9a69a69a69a69a69,[cw139,cw43,cw1,cw8,cw3,cw5,cw2,cw6,cw7])
def ustsa : SearchState := (0,0x3f0000000000000000000000,[cw53,cw43,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def ustsb : SearchState := (0,0xfffffffff000ebaebaebaebaebae,[cw140,cw43,cw3,cw8,cw1,cw5,cw2,cw6,cw7])
def ustsc : SearchState := (0,0x820820820820820,[cw78,cw43,cw5,cw8,cw1,cw3,cw2,cw6,cw7])
def ustsd : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw8,cw1,cw3,cw2,cw6,cw7])
def ustse : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw43,cw5,cw8,cw1,cw3,cw2,cw6,cw7])
def ustsf : SearchState := (0,0xfc00000000000000000000000,[cw55,cw43,cw2,cw8,cw1,cw3,cw5,cw6,cw7])
def ustsg : SearchState := (0,0xf03fffffff03f03faaaaaaaaaaaaaaaa,[cw146,cw43,cw2,cw8,cw1,cw3,cw5,cw6,cw7])
def ustsh : SearchState := (0,0x3f0000000000000000000000000,[cw22,cw43,cw6,cw8,cw1,cw3,cw5,cw2,cw7])
def ustsi : SearchState := (0,0xfc0ffffff03f000db6db6db6db6db6d,[cw147,cw43,cw6,cw8,cw1,cw3,cw5,cw2,cw7])
def ustsj : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw43,cw7,cw8,cw1,cw3,cw5,cw2,cw6])
def ustsk : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw43,cw7,cw8,cw1,cw3,cw5,cw2,cw6])
def ustsl : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw43,cw3,cw5,cw2,cw6,cw7])
def ustsm : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw8,cw1,cw43,cw3,cw5,cw2,cw6,cw7])
def ustsn : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw43,cw1,cw3,cw2,cw6,cw7])
def ustso : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw43,cw1,cw3,cw2,cw6,cw7])
def ustsp : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw43,cw1,cw3,cw2,cw6,cw7])
def ustsq : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw5,cw43,cw1,cw3,cw2,cw6,cw7])
def ustsr : SearchState := (1,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw43,cw1,cw3,cw5,cw6,cw7])
def ustss : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw8,cw2,cw43,cw1,cw3,cw5,cw6,cw7])
def ustst : SearchState := (1,0xfc003f03f03f000db6db6db6db6db6d,[cw154,cw6,cw43,cw1,cw3,cw5,cw2,cw7])
def ustsu : SearchState := (0,0xfc003f03f03f000db6db6db6db6db6d,[cw154,cw8,cw6,cw43,cw1,cw3,cw5,cw2,cw7])
def ustsv : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw43,cw8,cw5,cw2,cw6,cw7])
def ustsw : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw43,cw8,cw5,cw2,cw6,cw7])
def ustsx : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw43,cw8,cw3,cw2,cw6,cw7])
def ustsy : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw43,cw8,cw3,cw5,cw6,cw7])
def ustsz : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw43,cw8,cw3,cw5,cw6,cw7])
def ustt0 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw43,cw8,cw3,cw5,cw2,cw7])
def ustt1 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw43,cw8,cw3,cw5,cw2,cw7])
def ustt2 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw43,cw8,cw3,cw5,cw2,cw7])
def ustt3 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw43,cw8,cw3,cw5,cw2,cw7])
def ustt4 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw43,cw8,cw3,cw5,cw2,cw6])
def ustt5 : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw43,cw8,cw1,cw2,cw6,cw7])
def ustt6 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw43,cw8,cw1,cw5,cw6,cw7])
def ustt7 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw43,cw8,cw1,cw5,cw6,cw7])
def ustt8 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw43,cw8,cw1,cw5,cw6,cw7])
def ustt9 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw43,cw8,cw1,cw5,cw6,cw7])
def ustta : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw43,cw8,cw1,cw5,cw2,cw7])
def usttb : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw43,cw8,cw1,cw5,cw2,cw7])
def usttc : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw43,cw8,cw1,cw5,cw2,cw7])
def usttd : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw6,cw43,cw8,cw1,cw5,cw2,cw7])
def ustte : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw43,cw8,cw1,cw3,cw6,cw7])
def usttf : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw43,cw8,cw1,cw3,cw6,cw7])
def usttg : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw43,cw8,cw1,cw3,cw2,cw7])
def ustth : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw43,cw8,cw1,cw3,cw2,cw7])
def ustti : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw43,cw8,cw1,cw3,cw2,cw6])
def usttj : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw43,cw8,cw1,cw3,cw2,cw6])
def usttk : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw43,cw8,cw1,cw3,cw5,cw7])
def usttl : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw43,cw8,cw1,cw3,cw5,cw7])
def usttm : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw43,cw8,cw1,cw3,cw5,cw6])
def usttn : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw7,cw43,cw8,cw1,cw3,cw5,cw2])
def ustto : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw1,cw3,cw4,cw6,cw7,cw8])
def usttp : SearchState := (1,0xf03f00000003ffff1041041041041041,[cw155,cw5,cw2,cw3,cw4,cw6,cw7,cw8])
def usttq : SearchState := (0,0xf03f00000003ffff1041041041041041,[cw155,cw57,cw5,cw2,cw3,cw4,cw6,cw7,cw8])
def usttr : SearchState := (0,0xf03f00000003ffff1041041041041041,[cw155,cw1,cw5,cw2,cw3,cw4,cw6,cw7,cw8])
def ustts : SearchState := (1,0x3f00003ffc00006186186186186186,[cw156,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def usttt : SearchState := (0,0x3f00003ffc00006186186186186186,[cw156,cw57,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def usttu : SearchState := (0,0x3f00003ffc00006186186186186186,[cw156,cw3,cw5,cw2,cw1,cw4,cw6,cw7,cw8])
def usttv : SearchState := (1,0x3fffffc00000008208208208208208,[cw157,cw5,cw2,cw1,cw3,cw6,cw7,cw8])
def usttw : SearchState := (0,0x3fffffc00000008208208208208208,[cw157,cw57,cw5,cw2,cw1,cw3,cw6,cw7,cw8])
def usttx : SearchState := (0,0x3fffffc00000008208208208208208,[cw157,cw4,cw5,cw2,cw1,cw3,cw6,cw7,cw8])
def ustty : SearchState := (1,0xfff03f0000000005145145145145145,[cw158,cw5,cw2,cw1,cw3,cw4,cw7,cw8])
def usttz : SearchState := (0,0xfff03f0000000005145145145145145,[cw158,cw57,cw5,cw2,cw1,cw3,cw4,cw7,cw8])
def ustu0 : SearchState := (0,0xfff03f0000000005145145145145145,[cw158,cw6,cw5,cw2,cw1,cw3,cw4,cw7,cw8])
def ustu1 : SearchState := (1,0x3ffc0000fc0fc00410410410410410,[cw159,cw5,cw2,cw1,cw3,cw4,cw6,cw8])
def ustu2 : SearchState := (0,0x3ffc0000fc0fc00410410410410410,[cw159,cw57,cw5,cw2,cw1,cw3,cw4,cw6,cw8])
def ustu3 : SearchState := (0,0x3ffc0000fc0fc00410410410410410,[cw159,cw7,cw5,cw2,cw1,cw3,cw4,cw6,cw8])
def ustu4 : SearchState := (1,0x3f00003f03f0008a28a28a28a28a28,[cw160,cw5,cw2,cw1,cw3,cw4,cw6,cw7])
def ustu5 : SearchState := (0,0x3f00003f03f0008a28a28a28a28a28,[cw160,cw57,cw5,cw2,cw1,cw3,cw4,cw6,cw7])
def ustu6 : SearchState := (0,0x3f00003f03f0008a28a28a28a28a28,[cw160,cw8,cw5,cw2,cw1,cw3,cw4,cw6,cw7])
def ustu7 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw57,cw1,cw3,cw4,cw6,cw7,cw8])
def ustu8 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw57,cw1,cw3,cw4,cw6,cw7,cw8])
def ustu9 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw2,cw57,cw1,cw3,cw4,cw6,cw7,cw8])
def ustua : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw57,cw2,cw1,cw3,cw6,cw7,cw8])
def ustub : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw6,cw57,cw2,cw1,cw3,cw4,cw7,cw8])
def ustuc : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw57,cw2,cw1,cw3,cw4,cw6,cw8])
def ustud : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw57,cw2,cw1,cw3,cw4,cw6,cw8])
def ustue : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw57,cw2,cw1,cw3,cw4,cw6,cw8])
def ustuf : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw57,cw2,cw1,cw3,cw4,cw6,cw7])
def ustug : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw57,cw2,cw1,cw3,cw4,cw6,cw7])
def ustuh : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw57,cw2,cw1,cw3,cw4,cw6,cw7])
def ustui : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw57,cw5,cw1,cw4,cw6,cw7,cw8])
def ustuj : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw57,cw5,cw1,cw4,cw6,cw7,cw8])
def ustuk : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw57,cw5,cw1,cw4,cw6,cw7,cw8])
def ustul : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw57,cw5,cw1,cw3,cw4,cw7,cw8])
def ustum : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw57,cw5,cw1,cw3,cw4,cw6,cw8])
def ustun : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw57,cw5,cw2,cw4,cw6,cw7,cw8])
def ustuo : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw57,cw5,cw2,cw3,cw4,cw7,cw8])
def ustup : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw57,cw5,cw2,cw3,cw4,cw7,cw8])
def ustuq : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw57,cw5,cw2,cw3,cw4,cw7,cw8])
def ustur : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw57,cw5,cw2,cw1,cw4,cw7,cw8])
def ustus : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw57,cw5,cw2,cw1,cw4,cw7,cw8])
def ustut : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw57,cw5,cw2,cw1,cw4,cw7,cw8])
def ustuu : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw1,cw3,cw4,cw2,cw7,cw8])
def ustuv : SearchState := (1,0xffc000000003ffff1041041041041041,[cw161,cw5,cw6,cw3,cw4,cw2,cw7,cw8])
def ustuw : SearchState := (0,0xffc000000003ffff1041041041041041,[cw161,cw24,cw5,cw6,cw3,cw4,cw2,cw7,cw8])
def ustux : SearchState := (0,0xffc000000003ffff1041041041041041,[cw161,cw1,cw5,cw6,cw3,cw4,cw2,cw7,cw8])
def ustuy : SearchState := (1,0xfc000003ffc00006186186186186186,[cw162,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def ustuz : SearchState := (0,0xfc000003ffc00006186186186186186,[cw162,cw24,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def ustv0 : SearchState := (0,0xfc000003ffc00006186186186186186,[cw162,cw3,cw5,cw6,cw1,cw4,cw2,cw7,cw8])
def ustv1 : SearchState := (1,0xfc0ffffc00000008208208208208208,[cw163,cw5,cw6,cw1,cw3,cw2,cw7,cw8])
def ustv2 : SearchState := (0,0xfc0ffffc00000008208208208208208,[cw163,cw24,cw5,cw6,cw1,cw3,cw2,cw7,cw8])
def ustv3 : SearchState := (0,0xfc0ffffc00000008208208208208208,[cw163,cw4,cw5,cw6,cw1,cw3,cw2,cw7,cw8])
def ustv4 : SearchState := (1,0xffff000fc000003f2082082082082082,[cw164,cw5,cw6,cw1,cw3,cw4,cw7,cw8])
def ustv5 : SearchState := (0,0xffff000fc000003f2082082082082082,[cw164,cw24,cw5,cw6,cw1,cw3,cw4,cw7,cw8])
def ustv6 : SearchState := (0,0xffff000fc000003f2082082082082082,[cw164,cw2,cw5,cw6,cw1,cw3,cw4,cw7,cw8])
def ustv7 : SearchState := (1,0xfc0fc0000fc0fc00410410410410410,[cw165,cw5,cw6,cw1,cw3,cw4,cw2,cw8])
def ustv8 : SearchState := (0,0xfc0fc0000fc0fc00410410410410410,[cw165,cw24,cw5,cw6,cw1,cw3,cw4,cw2,cw8])
def ustv9 : SearchState := (0,0xfc0fc0000fc0fc00410410410410410,[cw165,cw7,cw5,cw6,cw1,cw3,cw4,cw2,cw8])
def ustva : SearchState := (1,0xfc000003f03f0008a28a28a28a28a28,[cw166,cw5,cw6,cw1,cw3,cw4,cw2,cw7])
def ustvb : SearchState := (0,0xfc000003f03f0008a28a28a28a28a28,[cw166,cw24,cw5,cw6,cw1,cw3,cw4,cw2,cw7])
def ustvc : SearchState := (0,0xfc000003f03f0008a28a28a28a28a28,[cw166,cw8,cw5,cw6,cw1,cw3,cw4,cw2,cw7])
def ustvd : SearchState := (1,0xfff03f0000000005d75d75d75d75d75,[cw90,cw24,cw1,cw3,cw4,cw2,cw7,cw8])
def ustve : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw24,cw1,cw3,cw4,cw2,cw7,cw8])
def ustvf : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw6,cw24,cw1,cw3,cw4,cw2,cw7,cw8])
def ustvg : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw24,cw6,cw3,cw4,cw2,cw7,cw8])
def ustvh : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw24,cw6,cw1,cw3,cw2,cw7,cw8])
def ustvi : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw24,cw6,cw1,cw3,cw4,cw2,cw8])
def ustvj : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw24,cw6,cw1,cw3,cw4,cw2,cw8])
def ustvk : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw24,cw6,cw1,cw3,cw4,cw2,cw8])
def ustvl : SearchState := (1,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw24,cw6,cw1,cw3,cw4,cw2,cw7])
def ustvm : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw24,cw6,cw1,cw3,cw4,cw2,cw7])
def ustvn : SearchState := (0,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw8,cw24,cw6,cw1,cw3,cw4,cw2,cw7])
def ustvo : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw24,cw5,cw3,cw4,cw2,cw7,cw8])
def ustvp : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw24,cw5,cw3,cw4,cw2,cw7,cw8])
def ustvq : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw24,cw5,cw3,cw4,cw2,cw7,cw8])
def ustvr : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw24,cw5,cw1,cw4,cw2,cw7,cw8])
def ustvs : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw24,cw5,cw1,cw4,cw2,cw7,cw8])
def ustvt : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw24,cw5,cw1,cw4,cw2,cw7,cw8])
def ustvu : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw24,cw5,cw1,cw3,cw4,cw7,cw8])
def ustvv : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw7,cw24,cw5,cw1,cw3,cw4,cw2,cw8])
def ustvw : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw24,cw5,cw6,cw4,cw2,cw7,cw8])
def ustvx : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw24,cw5,cw6,cw1,cw4,cw7,cw8])
def ustvy : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw24,cw5,cw6,cw1,cw4,cw7,cw8])
def ustvz : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw24,cw5,cw6,cw1,cw4,cw7,cw8])
def ustw0 : SearchState := (3,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw1,cw3,cw4,cw2,cw6,cw8])
def ustw1 : SearchState := (1,0xfc00000000000000000,[cw27,cw39,cw1,cw3,cw4,cw2,cw6,cw8])
def ustw2 : SearchState := (1,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw3,cw4,cw2,cw6,cw8])
def ustw3 : SearchState := (1,0xfc00000000000000000000,[cw60,cw39,cw3,cw1,cw4,cw2,cw6,cw8])
def ustw4 : SearchState := (1,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw1,cw4,cw2,cw6,cw8])
def ustw5 : SearchState := (1,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw1,cw3,cw2,cw6,cw8])
def ustw6 : SearchState := (1,0xf000fc000003ffff1041041041041041,[cw127,cw39,cw4,cw3,cw2,cw6,cw8])
def ustw7 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw75,cw39,cw4,cw3,cw2,cw6,cw8])
def ustw8 : SearchState := (0,0xf000fc000003ffff1041041041041041,[cw127,cw1,cw39,cw4,cw3,cw2,cw6,cw8])
def ustw9 : SearchState := (1,0xfc003ffc00006186186186186186,[cw128,cw39,cw4,cw1,cw2,cw6,cw8])
def ustwa : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw75,cw39,cw4,cw1,cw2,cw6,cw8])
def ustwb : SearchState := (0,0xfc003ffc00006186186186186186,[cw128,cw3,cw39,cw4,cw1,cw2,cw6,cw8])
def ustwc : SearchState := (1,0xf03ffc0fc000003f2082082082082082,[cw134,cw39,cw4,cw1,cw3,cw6,cw8])
def ustwd : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw75,cw39,cw4,cw1,cw3,cw6,cw8])
def ustwe : SearchState := (0,0xf03ffc0fc000003f2082082082082082,[cw134,cw2,cw39,cw4,cw1,cw3,cw6,cw8])
def ustwf : SearchState := (1,0xfc0fff0000000005145145145145145,[cw135,cw39,cw4,cw1,cw3,cw2,cw8])
def ustwg : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw75,cw39,cw4,cw1,cw3,cw2,cw8])
def ustwh : SearchState := (0,0xfc0fff0000000005145145145145145,[cw135,cw6,cw39,cw4,cw1,cw3,cw2,cw8])
def ustwi : SearchState := (1,0xfc003f03f0008a28a28a28a28a28,[cw136,cw39,cw4,cw1,cw3,cw2,cw6])
def ustwj : SearchState := (0,0xfc003f03f0008a28a28a28a28a28,[cw136,cw75,cw39,cw4,cw1,cw3,cw2,cw6])
def ustwk : SearchState := (0,0xfc003f03f0008a28a28a28a28a28,[cw136,cw8,cw39,cw4,cw1,cw3,cw2,cw6])
def ustwl : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw75,cw1,cw3,cw2,cw6,cw8])
def ustwm : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw4,cw75,cw1,cw3,cw2,cw6,cw8])
def ustwn : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw75,cw4,cw1,cw3,cw2,cw6])
def ustwo : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw8,cw75,cw4,cw1,cw3,cw2,cw6])
def ustwp : SearchState := (1,0xffffff03f0008a28a28a28a28a28,[cw43,cw75,cw39,cw1,cw3,cw2,cw6])
def ustwq : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw4,cw75,cw39,cw1,cw3,cw2,cw6])
def ustwr : SearchState := (0,0xffffff03f0008a28a28a28a28a28,[cw43,cw8,cw75,cw39,cw1,cw3,cw2,cw6])
def ustws : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw75,cw39,cw4,cw2,cw6,cw8])
def ustwt : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw75,cw39,cw4,cw3,cw2,cw8])
def ustwu : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw75,cw39,cw4,cw3,cw2,cw8])
def ustwv : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw75,cw39,cw4,cw3,cw2,cw8])
def ustww : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw75,cw39,cw4,cw1,cw6,cw8])
def ustwx : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw75,cw39,cw4,cw1,cw6,cw8])
def ustwy : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw75,cw39,cw4,cw1,cw6,cw8])
def ustwz : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw75,cw39,cw4,cw1,cw2,cw8])
def ustx0 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw75,cw39,cw4,cw1,cw2,cw8])
def ustx1 : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw75,cw39,cw4,cw1,cw2,cw8])
def ustx2 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw75,cw39,cw4,cw1,cw3,cw8])
def ustx3 : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw1,cw3,cw2,cw6,cw8])
def ustx4 : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw1,cw3,cw4,cw6,cw8])
def ustx5 : SearchState := (1,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw1,cw3,cw4,cw6,cw8])
def ustx6 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw1,cw3,cw4,cw2,cw8])
def ustx7 : SearchState := (1,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw1,cw3,cw4,cw2,cw8])
def ustx8 : SearchState := (1,0x820820820820820,[cw78,cw39,cw8,cw1,cw3,cw4,cw2,cw6])
def ustx9 : SearchState := (2,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw1,cw3,cw4,cw2,cw6])
def ustxa : SearchState := (0,0x3ffc00000000000000000,[cw167,cw79,cw1,cw39,cw3,cw4,cw2,cw6])
def ustxb : SearchState := (0,0xfffffc003fffffff9e79e79e79e79e79,[cw168,cw79,cw1,cw39,cw3,cw4,cw2,cw6])
def ustxc : SearchState := (1,0x3ffc00000000000000000000,[cw138,cw79,cw39,cw1,cw4,cw2,cw6])
def ustxd : SearchState := (0,0x3ffc00000000000000000000,[cw138,cw79,cw3,cw39,cw1,cw4,cw2,cw6])
def ustxe : SearchState := (0,0xffffc003fffffc0efbefbefbefbefbe,[cw169,cw79,cw3,cw39,cw1,cw4,cw2,cw6])
def ustxf : SearchState := (0,0xfc00000000008208208208208208,[cw170,cw79,cw4,cw39,cw1,cw3,cw2,cw6])
def ustxg : SearchState := (1,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw4,cw39,cw1,cw3,cw2,cw6])
def ustxh : SearchState := (0,0xfffffffffffffc08e38e38e38e38e38,[cw145,cw79,cw4,cw39,cw1,cw3,cw2,cw6])
def ustxi : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw79,cw2,cw39,cw1,cw3,cw4,cw6])
def ustxj : SearchState := (0,0xfffffc0fffffffffaebaebaebaebaeba,[cw171,cw79,cw2,cw39,cw1,cw3,cw4,cw6])
def ustxk : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw79,cw6,cw39,cw1,cw3,cw4,cw2])
def ustxl : SearchState := (0,0xffffff03fffffc0df7df7df7df7df7d,[cw172,cw79,cw6,cw39,cw1,cw3,cw4,cw2])
def ustxm : SearchState := (1,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw1,cw79,cw3,cw4,cw2,cw6])
def ustxn : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw79,cw3,cw4,cw2,cw6])
def ustxo : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw79,cw1,cw3,cw2,cw6])
def ustxp : SearchState := (1,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw2,cw79,cw1,cw3,cw4,cw6])
def ustxq : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw79,cw1,cw3,cw4,cw6])
def ustxr : SearchState := (1,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw6,cw79,cw1,cw3,cw4,cw2])
def ustxs : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw79,cw1,cw3,cw4,cw2])
def ustxt : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw79,cw39,cw4,cw2,cw6])
def ustxu : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw79,cw39,cw4,cw2,cw6])
def ustxv : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw79,cw39,cw3,cw2,cw6])
def ustxw : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw79,cw39,cw3,cw4,cw6])
def ustxx : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw79,cw39,cw3,cw4,cw6])
def ustxy : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw79,cw39,cw3,cw4,cw2])
def ustxz : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw79,cw39,cw3,cw4,cw2])
def usty0 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw79,cw39,cw3,cw4,cw2])
def usty1 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw79,cw39,cw3,cw4,cw2])
def usty2 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw79,cw39,cw1,cw4,cw6])
def usty3 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw79,cw39,cw1,cw4,cw6])
def usty4 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw79,cw39,cw1,cw4,cw6])
def usty5 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw79,cw39,cw1,cw4,cw6])
def usty6 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw79,cw39,cw1,cw3,cw6])
def usty7 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw79,cw39,cw1,cw3,cw4])
def usty8 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw79,cw39,cw1,cw3,cw4])
def usty9 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw8,cw1,cw3,cw4,cw2,cw6])
def ustya : SearchState := (2,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw4,cw2,cw6,cw8])
def ustyb : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw4,cw2,cw6,cw8])
def ustyc : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw39,cw3,cw2,cw6,cw8])
def ustyd : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw3,cw4,cw6,cw8])
def ustye : SearchState := (1,0xfffffc0000fc0fff0c30c30c30c30c30,[cw173,cw1,cw2,cw3,cw4,cw6,cw8])
def ustyf : SearchState := (0,0xfffffc0000fc0fff0c30c30c30c30c30,[cw173,cw0,cw1,cw2,cw3,cw4,cw6,cw8])
def ustyg : SearchState := (0,0xfffffc0000fc0fff0c30c30c30c30c30,[cw173,cw39,cw1,cw2,cw3,cw4,cw6,cw8])
def ustyh : SearchState := (1,0xf00000003ffc003f6186186186186186,[cw9,cw1,cw2,cw39,cw4,cw6,cw8])
def ustyi : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw0,cw1,cw2,cw39,cw4,cw6,cw8])
def ustyj : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw3,cw1,cw2,cw39,cw4,cw6,cw8])
def ustyk : SearchState := (1,0xf000ffffc000003f8208208208208208,[cw10,cw1,cw2,cw39,cw3,cw6,cw8])
def ustyl : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw0,cw1,cw2,cw39,cw3,cw6,cw8])
def ustym : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw4,cw1,cw2,cw39,cw3,cw6,cw8])
def ustyn : SearchState := (1,0xffc003f00000003f5145145145145145,[cw12,cw1,cw2,cw39,cw3,cw4,cw8])
def ustyo : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw0,cw1,cw2,cw39,cw3,cw4,cw8])
def ustyp : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw6,cw1,cw2,cw39,cw3,cw4,cw8])
def ustyq : SearchState := (1,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw1,cw2,cw39,cw3,cw4,cw6])
def ustyr : SearchState := (0,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw0,cw1,cw2,cw39,cw3,cw4,cw6])
def ustys : SearchState := (0,0xf00000003f03f03f8a28a28a28a28a28,[cw14,cw8,cw1,cw2,cw39,cw3,cw4,cw6])
def ustyt : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw0,cw39,cw3,cw4,cw6,cw8])
def ustyu : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw0,cw39,cw3,cw4,cw6,cw8])
def ustyv : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw2,cw0,cw39,cw3,cw4,cw6,cw8])
def ustyw : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw0,cw2,cw39,cw4,cw6,cw8])
def ustyx : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw0,cw2,cw39,cw4,cw6,cw8])
def ustyy : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw0,cw2,cw39,cw4,cw6,cw8])
def ustyz : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw0,cw2,cw39,cw3,cw4,cw8])
def ustz0 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw0,cw2,cw39,cw3,cw4,cw8])
def ustz1 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw0,cw2,cw39,cw3,cw4,cw8])
def ustz2 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw0,cw1,cw39,cw4,cw6,cw8])
def ustz3 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw0,cw1,cw39,cw4,cw6,cw8])
def ustz4 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw0,cw1,cw39,cw4,cw6,cw8])
def ustz5 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw0,cw1,cw39,cw3,cw4,cw8])
def ustz6 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw0,cw1,cw39,cw3,cw4,cw8])
def ustz7 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw0,cw1,cw39,cw3,cw4,cw8])
def ustz8 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw3,cw4,cw6,cw8])
def ustz9 : SearchState := (3,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw3,cw4,cw2,cw8])
def ustza : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw3,cw4,cw2,cw8])
def ustzb : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw3,cw4,cw2,cw8])
def ustzc : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw3,cw4,cw2,cw8])
def ustzd : SearchState := (1,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw39,cw3,cw4,cw2,cw6])
def ustze : SearchState := (3,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw1,cw4,cw6,cw8])
def ustzf : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw1,cw4,cw6,cw8])
def ustzg : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw1,cw4,cw6,cw8])
def ustzh : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw1,cw4,cw6,cw8])
def ustzi : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw1,cw3,cw6,cw8])
def ustzj : SearchState := (2,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw1,cw3,cw4,cw8])
def ustzk : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw1,cw3,cw4,cw8])
def ustzl : SearchState := (1,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw39,cw1,cw3,cw4,cw6])
def ustzm : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw1,cw3,cw4,cw2,cw6,cw8])
def ustzn : SearchState := (0,0xfc00000000000000000,[cw27,cw39,cw1,cw5,cw3,cw4,cw2,cw6,cw8])
def ustzo : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw5,cw3,cw4,cw2,cw6,cw8])
def ustzp : SearchState := (0,0xfc00000000000000000000,[cw60,cw39,cw3,cw5,cw1,cw4,cw2,cw6,cw8])
def ustzq : SearchState := (0,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw5,cw1,cw4,cw2,cw6,cw8])
def ustzr : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw5,cw1,cw3,cw2,cw6,cw8])
def ustzs : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw5,cw1,cw3,cw2,cw6,cw8])
def ustzt : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw5,cw1,cw3,cw4,cw6,cw8])
def ustzu : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw5,cw1,cw3,cw4,cw6,cw8])
def ustzv : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw5,cw1,cw3,cw4,cw2,cw8])
def ustzw : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw5,cw1,cw3,cw4,cw2,cw8])
def ustzx : SearchState := (0,0x820820820820820,[cw78,cw39,cw8,cw5,cw1,cw3,cw4,cw2,cw6])
def ustzy : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw5,cw1,cw3,cw4,cw2,cw6])
def ustzz : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw8,cw5,cw1,cw3,cw4,cw2,cw6])
def ust100 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw39,cw3,cw4,cw2,cw6,cw8])
def ust101 : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw5,cw1,cw39,cw3,cw4,cw2,cw6,cw8])
def ust102 : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw39,cw1,cw3,cw2,cw6,cw8])
def ust103 : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw4,cw39,cw1,cw3,cw2,cw6,cw8])
def ust104 : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw2,cw39,cw1,cw3,cw4,cw6,cw8])
def ust105 : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw39,cw1,cw3,cw4,cw6,cw8])
def ust106 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw5,cw4,cw2,cw6,cw8])
def ust107 : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw5,cw4,cw2,cw6,cw8])
def ust108 : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw39,cw5,cw3,cw2,cw6,cw8])
def ust109 : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw5,cw3,cw4,cw6,cw8])
def ust10a : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw5,cw3,cw4,cw6,cw8])
def ust10b : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw5,cw3,cw4,cw2,cw8])
def ust10c : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw5,cw3,cw4,cw2,cw8])
def ust10d : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw5,cw3,cw4,cw2,cw8])
def ust10e : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw5,cw3,cw4,cw2,cw8])
def ust10f : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw39,cw5,cw3,cw4,cw2,cw6])
def ust10g : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw5,cw1,cw4,cw6,cw8])
def ust10h : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw5,cw1,cw4,cw6,cw8])
def ust10i : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw5,cw1,cw4,cw6,cw8])
def ust10j : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw5,cw1,cw4,cw6,cw8])
def ust10k : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw5,cw1,cw3,cw6,cw8])
def ust10l : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw5,cw1,cw3,cw4,cw8])
def ust10m : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw5,cw1,cw3,cw4,cw8])
def ust10n : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw39,cw5,cw1,cw3,cw4,cw6])
def ust10o : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw1,cw3,cw4,cw2,cw6,cw8])
def ust10p : SearchState := (0,0xfc00000000000000000,[cw27,cw39,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def ust10q : SearchState := (0,0xfffffc0000ffffff1c71c71c71c71c71,[cw74,cw39,cw1,cw7,cw3,cw4,cw2,cw6,cw8])
def ust10r : SearchState := (0,0xfc00000000000000000000,[cw60,cw39,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def ust10s : SearchState := (0,0xffffc003ffc0fc06db6db6db6db6db6,[cw152,cw39,cw3,cw7,cw1,cw4,cw2,cw6,cw8])
def ust10t : SearchState := (0,0xfc00000000000000000000000000,[cw75,cw39,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def ust10u : SearchState := (1,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def ust10v : SearchState := (0,0xfffffffc0fc0fc08e38e38e38e38e38,[cw76,cw39,cw4,cw7,cw1,cw3,cw2,cw6,cw8])
def ust10w : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw39,cw2,cw7,cw1,cw3,cw4,cw6,cw8])
def ust10x : SearchState := (0,0xfffffc0fc0fc0fff2cb2cb2cb2cb2cb2,[cw77,cw39,cw2,cw7,cw1,cw3,cw4,cw6,cw8])
def ust10y : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw39,cw6,cw7,cw1,cw3,cw4,cw2,cw8])
def ust10z : SearchState := (0,0xffffff000fc0fc05d75d75d75d75d75,[cw153,cw39,cw6,cw7,cw1,cw3,cw4,cw2,cw8])
def ust110 : SearchState := (0,0x820820820820820,[cw78,cw39,cw8,cw7,cw1,cw3,cw4,cw2,cw6])
def ust111 : SearchState := (2,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw7,cw1,cw3,cw4,cw2,cw6])
def ust112 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw7,cw1,cw3,cw4,cw2,cw6])
def ust113 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw8,cw7,cw1,cw3,cw4,cw2,cw6])
def ust114 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw39,cw8,cw7,cw1,cw3,cw4,cw2,cw6])
def ust115 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw39,cw3,cw4,cw2,cw6,cw8])
def ust116 : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw7,cw1,cw39,cw3,cw4,cw2,cw6,cw8])
def ust117 : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw39,cw1,cw3,cw4,cw6,cw8])
def ust118 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw2,cw39,cw1,cw3,cw4,cw6,cw8])
def ust119 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw39,cw7,cw4,cw2,cw6,cw8])
def ust11a : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw39,cw7,cw4,cw2,cw6,cw8])
def ust11b : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw39,cw7,cw3,cw2,cw6,cw8])
def ust11c : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw39,cw7,cw3,cw4,cw6,cw8])
def ust11d : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw39,cw7,cw3,cw4,cw6,cw8])
def ust11e : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw39,cw7,cw3,cw4,cw2,cw8])
def ust11f : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw39,cw7,cw3,cw4,cw2,cw8])
def ust11g : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw39,cw7,cw3,cw4,cw2,cw8])
def ust11h : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw39,cw7,cw3,cw4,cw2,cw8])
def ust11i : SearchState := (0,0xf00000003f03ffff9a69a69a69a69a69,[cw51,cw1,cw8,cw39,cw7,cw3,cw4,cw2,cw6])
def ust11j : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw39,cw7,cw1,cw4,cw6,cw8])
def ust11k : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw39,cw7,cw1,cw4,cw6,cw8])
def ust11l : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw39,cw7,cw1,cw4,cw6,cw8])
def ust11m : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw39,cw7,cw1,cw4,cw6,cw8])
def ust11n : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw39,cw7,cw1,cw3,cw6,cw8])
def ust11o : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw39,cw7,cw1,cw3,cw4,cw8])
def ust11p : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw39,cw7,cw1,cw3,cw4,cw8])
def ust11q : SearchState := (0,0xf03f000fff03f03faaaaaaaaaaaaaaaa,[cw80,cw2,cw8,cw39,cw7,cw1,cw3,cw4,cw6])
def ust11r : SearchState := (3,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw1,cw3,cw4,cw2,cw6,cw7])
def ust11s : SearchState := (1,0x3f0000000000000000000,[cw29,cw44,cw1,cw3,cw4,cw2,cw6,cw7])
def ust11t : SearchState := (1,0xffff00003f03ffff9e79e79e79e79e79,[cw83,cw44,cw1,cw3,cw4,cw2,cw6,cw7])
def ust11u : SearchState := (1,0x3f0000000000000000000000,[cw53,cw44,cw3,cw1,cw4,cw2,cw6,cw7])
def ust11v : SearchState := (1,0xfff00003ffff000efbefbefbefbefbe,[cw174,cw44,cw3,cw1,cw4,cw2,cw6,cw7])
def ust11w : SearchState := (1,0x8208208208208208,[cw84,cw44,cw4,cw1,cw3,cw2,cw6,cw7])
def ust11x : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw44,cw4,cw1,cw3,cw2,cw6,cw7])
def ust11y : SearchState := (1,0x3f0000000000000000000000000000,[cw57,cw44,cw2,cw1,cw3,cw4,cw6,cw7])
def ust11z : SearchState := (1,0xffff000fff03f03faebaebaebaebaeba,[cw86,cw44,cw2,cw1,cw3,cw4,cw6,cw7])
def ust120 : SearchState := (1,0xfc00000000000000000000000000000,[cw24,cw44,cw6,cw1,cw3,cw4,cw2,cw7])
def ust121 : SearchState := (1,0xfff03f03f03f000df7df7df7df7df7d,[cw175,cw44,cw6,cw1,cw3,cw4,cw2,cw7])
def ust122 : SearchState := (1,0x410410410410410,[cw87,cw44,cw7,cw1,cw3,cw4,cw2,cw6])
def ust123 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw44,cw7,cw1,cw3,cw4,cw2,cw6])
def ust124 : SearchState := (2,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw44,cw4,cw2,cw6,cw7])
def ust125 : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw44,cw4,cw2,cw6,cw7])
def ust126 : SearchState := (1,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw44,cw3,cw2,cw6,cw7])
def ust127 : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw44,cw3,cw4,cw6,cw7])
def ust128 : SearchState := (1,0xffff00003f03f03f8e38e38e38e38e38,[cw176,cw1,cw2,cw3,cw4,cw6,cw7])
def ust129 : SearchState := (0,0xffff00003f03f03f8e38e38e38e38e38,[cw176,cw0,cw1,cw2,cw3,cw4,cw6,cw7])
def ust12a : SearchState := (0,0xffff00003f03f03f8e38e38e38e38e38,[cw176,cw44,cw1,cw2,cw3,cw4,cw6,cw7])
def ust12b : SearchState := (1,0xf00000003ffc003f6186186186186186,[cw9,cw1,cw2,cw44,cw4,cw6,cw7])
def ust12c : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw0,cw1,cw2,cw44,cw4,cw6,cw7])
def ust12d : SearchState := (0,0xf00000003ffc003f6186186186186186,[cw9,cw3,cw1,cw2,cw44,cw4,cw6,cw7])
def ust12e : SearchState := (1,0xf000ffffc000003f8208208208208208,[cw10,cw1,cw2,cw44,cw3,cw6,cw7])
def ust12f : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw0,cw1,cw2,cw44,cw3,cw6,cw7])
def ust12g : SearchState := (0,0xf000ffffc000003f8208208208208208,[cw10,cw4,cw1,cw2,cw44,cw3,cw6,cw7])
def ust12h : SearchState := (1,0xffc003f00000003f5145145145145145,[cw12,cw1,cw2,cw44,cw3,cw4,cw7])
def ust12i : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw0,cw1,cw2,cw44,cw3,cw4,cw7])
def ust12j : SearchState := (0,0xffc003f00000003f5145145145145145,[cw12,cw6,cw1,cw2,cw44,cw3,cw4,cw7])
def ust12k : SearchState := (1,0xf000fc0000fc0fff0410410410410410,[cw13,cw1,cw2,cw44,cw3,cw4,cw6])
def ust12l : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw0,cw1,cw2,cw44,cw3,cw4,cw6])
def ust12m : SearchState := (0,0xf000fc0000fc0fff0410410410410410,[cw13,cw7,cw1,cw2,cw44,cw3,cw4,cw6])
def ust12n : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw0,cw44,cw3,cw4,cw6,cw7])
def ust12o : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw0,cw44,cw3,cw4,cw6,cw7])
def ust12p : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw2,cw0,cw44,cw3,cw4,cw6,cw7])
def ust12q : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw0,cw2,cw44,cw4,cw6,cw7])
def ust12r : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw0,cw2,cw44,cw4,cw6,cw7])
def ust12s : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw3,cw0,cw2,cw44,cw4,cw6,cw7])
def ust12t : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw0,cw2,cw44,cw3,cw4,cw7])
def ust12u : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw0,cw2,cw44,cw3,cw4,cw7])
def ust12v : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw0,cw2,cw44,cw3,cw4,cw7])
def ust12w : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw0,cw1,cw44,cw4,cw6,cw7])
def ust12x : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw0,cw1,cw44,cw4,cw6,cw7])
def ust12y : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw0,cw1,cw44,cw4,cw6,cw7])
def ust12z : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw0,cw1,cw44,cw3,cw4,cw7])
def ust130 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw0,cw1,cw44,cw3,cw4,cw7])
def ust131 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw6,cw0,cw1,cw44,cw3,cw4,cw7])
def ust132 : SearchState := (1,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw44,cw3,cw4,cw6,cw7])
def ust133 : SearchState := (3,0xffc003f00003ffff5145145145145145,[cw17,cw44,cw3,cw4,cw2,cw7])
def ust134 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw44,cw3,cw4,cw2,cw7])
def ust135 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw44,cw3,cw4,cw2,cw7])
def ust136 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw44,cw3,cw4,cw2,cw7])
def ust137 : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw44,cw3,cw4,cw2,cw6])
def ust138 : SearchState := (3,0xf03f000ffffc003f6186186186186186,[cw18,cw44,cw1,cw4,cw6,cw7])
def ust139 : SearchState := (1,0x3f00003f0000000000000000000000,[cw177,cw18,cw44,cw1,cw4,cw6,cw7])
def ust13a : SearchState := (1,0xffff000ffffff03fefbefbefbefbefbe,[cw178,cw18,cw44,cw1,cw4,cw6,cw7])
def ust13b : SearchState := (1,0xf00000000000003f0000000000000000,[cw0,cw18,cw1,cw44,cw4,cw6,cw7])
def ust13c : SearchState := (1,0xf03f000fffffffff71c71c71c71c71c7,[cw54,cw18,cw1,cw44,cw4,cw6,cw7])
def ust13d : SearchState := (1,0xfc00000000000000000000000,[cw55,cw18,cw4,cw44,cw1,cw6,cw7])
def ust13e : SearchState := (1,0xf03ffffffffc003fe38e38e38e38e38e,[cw56,cw18,cw4,cw44,cw1,cw6,cw7])
def ust13f : SearchState := (1,0x4104104104104104,[cw20,cw18,cw6,cw44,cw1,cw4,cw7])
def ust13g : SearchState := (2,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw44,cw1,cw4,cw7])
def ust13h : SearchState := (1,0xffff03fffffc003f71c71c71c71c71c7,[cw59,cw18,cw6,cw44,cw1,cw4,cw7])
def ust13i : SearchState := (1,0xfc00000000000000000000,[cw60,cw18,cw7,cw44,cw1,cw4,cw6])
def ust13j : SearchState := (1,0xf03ffc0ffffc0fff6596596596596596,[cw61,cw18,cw7,cw44,cw1,cw4,cw6])
def ust13k : SearchState := (1,0xffff00003f03ffff9e79e79e79e79e79,[cw83,cw44,cw1,cw18,cw4,cw6,cw7])
def ust13l : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw18,cw44,cw4,cw7])
def ust13m : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw18,cw44,cw4,cw7])
def ust13n : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw44,cw1,cw4,cw6,cw7])
def ust13o : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw44,cw1,cw4,cw6,cw7])
def ust13p : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw44,cw1,cw4,cw6,cw7])
def ust13q : SearchState := (1,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw44,cw1,cw3,cw6,cw7])
def ust13r : SearchState := (2,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw44,cw1,cw3,cw4,cw7])
def ust13s : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw44,cw1,cw3,cw4,cw7])
def ust13t : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw44,cw1,cw3,cw4,cw6])
def ust13u : SearchState := (2,0xfff00003f03f0008e38e38e38e38e38,[cw44,cw5,cw1,cw3,cw4,cw2,cw6,cw7])
def ust13v : SearchState := (0,0x3f0000000000000000000,[cw29,cw44,cw1,cw5,cw3,cw4,cw2,cw6,cw7])
def ust13w : SearchState := (0,0xffff00003f03ffff9e79e79e79e79e79,[cw83,cw44,cw1,cw5,cw3,cw4,cw2,cw6,cw7])
def ust13x : SearchState := (0,0x3f0000000000000000000000,[cw53,cw44,cw3,cw5,cw1,cw4,cw2,cw6,cw7])
def ust13y : SearchState := (0,0xfff00003ffff000efbefbefbefbefbe,[cw174,cw44,cw3,cw5,cw1,cw4,cw2,cw6,cw7])
def ust13z : SearchState := (0,0x8208208208208208,[cw84,cw44,cw4,cw5,cw1,cw3,cw2,cw6,cw7])
def ust140 : SearchState := (1,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw4,cw5,cw1,cw3,cw2,cw6,cw7])
def ust141 : SearchState := (0,0xfffffffff03f0008e38e38e38e38e38,[cw85,cw44,cw4,cw5,cw1,cw3,cw2,cw6,cw7])
def ust142 : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw44,cw2,cw5,cw1,cw3,cw4,cw6,cw7])
def ust143 : SearchState := (0,0xffff000fff03f03faebaebaebaebaeba,[cw86,cw44,cw2,cw5,cw1,cw3,cw4,cw6,cw7])
def ust144 : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw44,cw6,cw5,cw1,cw3,cw4,cw2,cw7])
def ust145 : SearchState := (0,0xfff03f03f03f000df7df7df7df7df7d,[cw175,cw44,cw6,cw5,cw1,cw3,cw4,cw2,cw7])
def ust146 : SearchState := (0,0x410410410410410,[cw87,cw44,cw7,cw5,cw1,cw3,cw4,cw2,cw6])
def ust147 : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw7,cw5,cw1,cw3,cw4,cw2,cw6])
def ust148 : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw44,cw7,cw5,cw1,cw3,cw4,cw2,cw6])
def ust149 : SearchState := (1,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw44,cw3,cw4,cw2,cw6,cw7])
def ust14a : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw5,cw1,cw44,cw3,cw4,cw2,cw6,cw7])
def ust14b : SearchState := (1,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw44,cw1,cw4,cw2,cw6,cw7])
def ust14c : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw5,cw3,cw44,cw1,cw4,cw2,cw6,cw7])
def ust14d : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw44,cw1,cw3,cw2,cw6,cw7])
def ust14e : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw5,cw4,cw44,cw1,cw3,cw2,cw6,cw7])
def ust14f : SearchState := (1,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw2,cw44,cw1,cw3,cw4,cw6,cw7])
def ust14g : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw44,cw1,cw3,cw4,cw6,cw7])
def ust14h : SearchState := (1,0xfff03f0000000005d75d75d75d75d75,[cw90,cw6,cw44,cw1,cw3,cw4,cw2,cw7])
def ust14i : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw44,cw1,cw3,cw4,cw2,cw7])
def ust14j : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw44,cw1,cw3,cw4,cw2,cw6])
def ust14k : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw44,cw1,cw3,cw4,cw2,cw6])
def ust14l : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw44,cw1,cw3,cw4,cw2,cw6])
def ust14m : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw7,cw44,cw1,cw3,cw4,cw2,cw6])
def ust14n : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw44,cw5,cw4,cw2,cw6,cw7])
def ust14o : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw44,cw5,cw4,cw2,cw6,cw7])
def ust14p : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw44,cw5,cw3,cw2,cw6,cw7])
def ust14q : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw44,cw5,cw3,cw4,cw6,cw7])
def ust14r : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw44,cw5,cw3,cw4,cw6,cw7])
def ust14s : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw44,cw5,cw3,cw4,cw2,cw7])
def ust14t : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw44,cw5,cw3,cw4,cw2,cw7])
def ust14u : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw44,cw5,cw3,cw4,cw2,cw7])
def ust14v : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw44,cw5,cw3,cw4,cw2,cw7])
def ust14w : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw7,cw44,cw5,cw3,cw4,cw2,cw6])
def ust14x : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw44,cw5,cw1,cw4,cw6,cw7])
def ust14y : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw44,cw5,cw1,cw4,cw6,cw7])
def ust14z : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw44,cw5,cw1,cw4,cw6,cw7])
def ust150 : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw44,cw5,cw1,cw4,cw6,cw7])
def ust151 : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw44,cw5,cw1,cw3,cw6,cw7])
def ust152 : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw44,cw5,cw1,cw3,cw4,cw7])
def ust153 : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw44,cw5,cw1,cw3,cw4,cw7])
def ust154 : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw7,cw44,cw5,cw1,cw3,cw4,cw6])
def ust155 : SearchState := (2,0xfc003fffffc08e38e38e38e38e38,[cw40,cw7,cw1,cw3,cw4,cw5,cw2,cw6])
def ust156 : SearchState := (0,0x3ffc00000000000000000,[cw167,cw40,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def ust157 : SearchState := (0,0xf000fc003fffffff9e79e79e79e79e79,[cw179,cw40,cw1,cw7,cw3,cw4,cw5,cw2,cw6])
def ust158 : SearchState := (1,0x3ffc00000000000000000000,[cw138,cw40,cw7,cw1,cw4,cw5,cw2,cw6])
def ust159 : SearchState := (0,0x3ffc00000000000000000000,[cw138,cw40,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def ust15a : SearchState := (0,0xfc003fffffc0efbefbefbefbefbe,[cw180,cw40,cw3,cw7,cw1,cw4,cw5,cw2,cw6])
def ust15b : SearchState := (0,0xfc00000000008208208208208208,[cw170,cw40,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def ust15c : SearchState := (1,0xffffffffffc08e38e38e38e38e38,[cw137,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def ust15d : SearchState := (0,0xffffffffffc08e38e38e38e38e38,[cw137,cw40,cw4,cw7,cw1,cw3,cw5,cw2,cw6])
def ust15e : SearchState := (0,0xc30c30c30c30c30,[cw181,cw40,cw5,cw7,cw1,cw3,cw4,cw2,cw6])
def ust15f : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw40,cw7,cw1,cw3,cw4,cw2,cw6])
def ust15g : SearchState := (1,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw5,cw7,cw1,cw3,cw4,cw2,cw6])
def ust15h : SearchState := (0,0xffffc003fffffc08e38e38e38e38e38,[cw79,cw40,cw5,cw7,cw1,cw3,cw4,cw2,cw6])
def ust15i : SearchState := (0,0xf03ffc0fffffffffaebaebaebaebaeba,[cw182,cw40,cw2,cw7,cw1,cw3,cw4,cw5,cw6])
def ust15j : SearchState := (0,0xfc0fff03fffffc0df7df7df7df7df7d,[cw183,cw40,cw6,cw7,cw1,cw3,cw4,cw5,cw2])
def ust15k : SearchState := (1,0xf000fc0000ffffff1451451451451451,[cw38,cw1,cw40,cw3,cw4,cw5,cw2,cw6])
def ust15l : SearchState := (0,0xf000fc0000ffffff1451451451451451,[cw38,cw7,cw1,cw40,cw3,cw4,cw5,cw2,cw6])
def ust15m : SearchState := (0,0xffffc0fc0fc08618618618618618,[cw132,cw7,cw4,cw40,cw1,cw3,cw5,cw2,cw6])
def ust15n : SearchState := (2,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw40,cw1,cw3,cw4,cw2,cw6])
def ust15o : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw40,cw1,cw3,cw4,cw2,cw6])
def ust15p : SearchState := (1,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw5,cw40,cw1,cw3,cw4,cw2,cw6])
def ust15q : SearchState := (0,0xffffc0000fc0fc00c30c30c30c30c30,[cw39,cw7,cw5,cw40,cw1,cw3,cw4,cw2,cw6])
def ust15r : SearchState := (1,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw2,cw40,cw1,cw3,cw4,cw5,cw6])
def ust15s : SearchState := (0,0xf03ffc0fc0fc0fff2492492492492492,[cw65,cw7,cw2,cw40,cw1,cw3,cw4,cw5,cw6])
def ust15t : SearchState := (1,0xfc0fff000fc0fc05555555555555555,[cw91,cw6,cw40,cw1,cw3,cw4,cw5,cw2])
def ust15u : SearchState := (0,0xfc0fff000fc0fc05555555555555555,[cw91,cw7,cw6,cw40,cw1,cw3,cw4,cw5,cw2])
def ust15v : SearchState := (1,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw40,cw7,cw4,cw5,cw2,cw6])
def ust15w : SearchState := (0,0xf00000003fffffff71c71c71c71c71c7,[cw16,cw1,cw3,cw40,cw7,cw4,cw5,cw2,cw6])
def ust15x : SearchState := (0,0xf000ffffc003ffff9249249249249249,[cw52,cw1,cw4,cw40,cw7,cw3,cw5,cw2,cw6])
def ust15y : SearchState := (0,0xffff00000003ffff1c71c71c71c71c71,[cw63,cw1,cw5,cw40,cw7,cw3,cw4,cw2,cw6])
def ust15z : SearchState := (0,0xf00000000000003f0000000000000000,[cw0,cw1,cw2,cw40,cw7,cw3,cw4,cw5,cw6])
def ust160 : SearchState := (0,0xf03f000fc003ffff30c30c30c30c30c3,[cw15,cw1,cw2,cw40,cw7,cw3,cw4,cw5,cw6])
def ust161 : SearchState := (2,0xffc003f00003ffff5145145145145145,[cw17,cw40,cw7,cw3,cw4,cw5,cw2])
def ust162 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw40,cw7,cw3,cw4,cw5,cw2])
def ust163 : SearchState := (1,0xffc003f00003ffff5145145145145145,[cw17,cw6,cw40,cw7,cw3,cw4,cw5,cw2])
def ust164 : SearchState := (0,0xffc003f00003ffff5145145145145145,[cw17,cw1,cw6,cw40,cw7,cw3,cw4,cw5,cw2])
def ust165 : SearchState := (0,0xfffffffc0000e38e38e38e38e38e,[cw106,cw3,cw4,cw40,cw7,cw1,cw5,cw2,cw6])
def ust166 : SearchState := (0,0xfff00003ffc00006db6db6db6db6db6,[cw88,cw3,cw5,cw40,cw7,cw1,cw4,cw2,cw6])
def ust167 : SearchState := (2,0xf03f000ffffc003f6186186186186186,[cw18,cw40,cw7,cw1,cw4,cw5,cw6])
def ust168 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw40,cw7,cw1,cw4,cw5,cw6])
def ust169 : SearchState := (1,0xf03f000ffffc003f6186186186186186,[cw18,cw2,cw40,cw7,cw1,cw4,cw5,cw6])
def ust16a : SearchState := (0,0xf03f000ffffc003f6186186186186186,[cw18,cw3,cw2,cw40,cw7,cw1,cw4,cw5,cw6])
def ust16b : SearchState := (2,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw40,cw7,cw1,cw4,cw5,cw2])
def ust16c : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw40,cw7,cw1,cw4,cw5,cw2])
def ust16d : SearchState := (1,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw6,cw40,cw7,cw1,cw4,cw5,cw2])
def ust16e : SearchState := (0,0xfc003f03ffc000071c71c71c71c71c7,[cw41,cw3,cw6,cw40,cw7,cw1,cw4,cw5,cw2])
def ust16f : SearchState := (1,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw40,cw7,cw1,cw3,cw2,cw6])
def ust16g : SearchState := (0,0xfffffffc00000008e38e38e38e38e38,[cw42,cw4,cw5,cw40,cw7,cw1,cw3,cw2,cw6])
def ust16h : SearchState := (0,0xf03fffffc000003fa28a28a28a28a28a,[cw64,cw4,cw2,cw40,cw7,cw1,cw3,cw5,cw6])
def ust16i : SearchState := (0,0xfc0ffffc0000000d34d34d34d34d34d,[cw89,cw4,cw6,cw40,cw7,cw1,cw3,cw5,cw2])
def ust16j : SearchState := (0,0x3f0000000000000000000000000000,[cw57,cw5,cw2,cw40,cw7,cw1,cw3,cw4,cw6])
def ust16k : SearchState := (0,0xffff000fc000003f2cb2cb2cb2cb2cb2,[cw31,cw5,cw2,cw40,cw7,cw1,cw3,cw4,cw6])
def ust16l : SearchState := (0,0xfc00000000000000000000000000000,[cw24,cw5,cw6,cw40,cw7,cw1,cw3,cw4,cw2])
def ust16m : SearchState := (0,0xfff03f0000000005d75d75d75d75d75,[cw90,cw5,cw6,cw40,cw7,cw1,cw3,cw4,cw2])
def ust16n : SearchState := (1,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw40,cw7,cw1,cw3,cw4,cw5])
def ust16o : SearchState := (0,0xffff03ffc000003f71c71c71c71c71c7,[cw19,cw2,cw6,cw40,cw7,cw1,cw3,cw4,cw5])

def tab0 : List (ℕ × ℕ × List W) :=
  [(2, 0xf00000003fffffff71c71c71c71c71c7, [0xf00000003fffffff71c71c71c71c71c7, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab1 : List (ℕ × ℕ × List W) :=
  [(1, 0xf00000003fffffff71c71c71c71c71c7, [0xf00000003fffffff71c71c71c71c71c7, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab2 : List (ℕ × ℕ × List W) :=
  [(1, 0xf000ffffc003ffff9249249249249249, [0xf000ffffc003ffff9249249249249249, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab3 : List (ℕ × ℕ × List W) :=
  [(1, 0xffff00000003ffff1c71c71c71c71c71, [0xffff00000003ffff1c71c71c71c71c71, 0xf00000000003ffff1041041041041041, 0xfff0000000000000c30c30c30c30c30, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab4 : List (ℕ × ℕ × List W) :=
  [(1, 0xf00000000000003f0000000000000000, [0xf00000000000003f0000000000000000, 0xf00000000003ffff1041041041041041, 0xf03f000fc000003f2082082082082082, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab5 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03f000fc003ffff30c30c30c30c30c3, [0xf03f000fc003ffff30c30c30c30c30c3, 0xf00000000003ffff1041041041041041, 0xf03f000fc000003f2082082082082082, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab6 : List (ℕ × ℕ × List W) :=
  [(1, 0x1041041041041041, [0x1041041041041041, 0xf00000000003ffff1041041041041041, 0xfc003f0000000005145145145145145, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab7 : List (ℕ × ℕ × List W) :=
  [(3, 0xffc003f00003ffff5145145145145145, [0xffc003f00003ffff5145145145145145, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab8 : List (ℕ × ℕ × List W) :=
  [(2, 0xffc003f00003ffff5145145145145145, [0xffc003f00003ffff5145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab9 : List (ℕ × ℕ × List W) :=
  [(2, 0xffc003f00003ffff5145145145145145, [0xffc003f00003ffff5145145145145145, 0xfc003f0000000005145145145145145, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab10 : List (ℕ × ℕ × List W) :=
  [(1, 0xffc003f00003ffff5145145145145145, [0xffc003f00003ffff5145145145145145, 0xf00000000003ffff1041041041041041, 0xfc003f0000000005145145145145145, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab11 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000, [0xfc00000000000000000, 0xf00000000003ffff1041041041041041, 0xfc0000fc0fc00410410410410410, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab12 : List (ℕ × ℕ × List W) :=
  [(1, 0xf000fc0000ffffff1451451451451451, [0xf000fc0000ffffff1451451451451451, 0xf00000000003ffff1041041041041041, 0xfc0000fc0fc00410410410410410, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab13 : List (ℕ × ℕ × List W) :=
  [(1, 0x3f0000000000000000000, [0x3f0000000000000000000, 0xf00000000003ffff1041041041041041, 0x3f03f0008a28a28a28a28a28, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab14 : List (ℕ × ℕ × List W) :=
  [(1, 0xf00000003f03ffff9a69a69a69a69a69, [0xf00000003f03ffff9a69a69a69a69a69, 0xf00000000003ffff1041041041041041, 0x3f03f0008a28a28a28a28a28, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab15 : List (ℕ × ℕ × List W) :=
  [(1, 0xfffffffc0000e38e38e38e38e38e, [0xfffffffc0000e38e38e38e38e38e, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf00000000003ffff1041041041041041, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab16 : List (ℕ × ℕ × List W) :=
  [(1, 0xfff00003ffc00006db6db6db6db6db6, [0xfff00003ffc00006db6db6db6db6db6, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab17 : List (ℕ × ℕ × List W) :=
  [(1, 0x2082082082082082, [0x2082082082082082, 0x3ffc00006186186186186186, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab18 : List (ℕ × ℕ × List W) :=
  [(3, 0xf03f000ffffc003f6186186186186186, [0xf03f000ffffc003f6186186186186186, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab19 : List (ℕ × ℕ × List W) :=
  [(2, 0xf03f000ffffc003f6186186186186186, [0xf03f000ffffc003f6186186186186186, 0x3ffc00006186186186186186, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab20 : List (ℕ × ℕ × List W) :=
  [(2, 0xf03f000ffffc003f6186186186186186, [0xf03f000ffffc003f6186186186186186, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab21 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03f000ffffc003f6186186186186186, [0xf03f000ffffc003f6186186186186186, 0x3ffc00006186186186186186, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab22 : List (ℕ × ℕ × List W) :=
  [(1, 0x4104104104104104, [0x4104104104104104, 0x3ffc00006186186186186186, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab23 : List (ℕ × ℕ × List W) :=
  [(3, 0xfc003f03ffc000071c71c71c71c71c7, [0xfc003f03ffc000071c71c71c71c71c7, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab24 : List (ℕ × ℕ × List W) :=
  [(2, 0xfc003f03ffc000071c71c71c71c71c7, [0xfc003f03ffc000071c71c71c71c71c7, 0x3ffc00006186186186186186, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab25 : List (ℕ × ℕ × List W) :=
  [(2, 0xfc003f03ffc000071c71c71c71c71c7, [0xfc003f03ffc000071c71c71c71c71c7, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab26 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc003f03ffc000071c71c71c71c71c7, [0xfc003f03ffc000071c71c71c71c71c7, 0x3ffc00006186186186186186, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab27 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000000, [0xfc00000000000000000000, 0x3ffc00006186186186186186, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab28 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc003ffc0fc06596596596596596, [0xfc003ffc0fc06596596596596596, 0x3ffc00006186186186186186, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab29 : List (ℕ × ℕ × List W) :=
  [(1, 0x3f0000000000000000000000, [0x3f0000000000000000000000, 0x3ffc00006186186186186186, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab30 : List (ℕ × ℕ × List W) :=
  [(1, 0x3ffff000ebaebaebaebaebae, [0x3ffff000ebaebaebaebaebae, 0x3ffc00006186186186186186, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab31 : List (ℕ × ℕ × List W) :=
  [(2, 0xfffffffc00000008e38e38e38e38e38, [0xfffffffc00000008e38e38e38e38e38, 0xffffc00000008208208208208208, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab32 : List (ℕ × ℕ × List W) :=
  [(1, 0xfffffffc00000008e38e38e38e38e38, [0xfffffffc00000008e38e38e38e38e38, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab33 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000000000, [0xfc00000000000000000000000, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab34 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03fffffc000003fa28a28a28a28a28a, [0xf03fffffc000003fa28a28a28a28a28a, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab35 : List (ℕ × ℕ × List W) :=
  [(1, 0x3f0000000000000000000000000, [0x3f0000000000000000000000000, 0xffffc00000008208208208208208, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab36 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc0ffffc0000000d34d34d34d34d34d, [0xfc0ffffc0000000d34d34d34d34d34d, 0xffffc00000008208208208208208, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab37 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000000000000, [0xfc00000000000000000000000000, 0xffffc00000008208208208208208, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab38 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffc0fc0fc08618618618618618, [0xffffc0fc0fc08618618618618618, 0xffffc00000008208208208208208, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab39 : List (ℕ × ℕ × List W) :=
  [(1, 0x8208208208208208, [0x8208208208208208, 0xffffc00000008208208208208208, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab40 : List (ℕ × ℕ × List W) :=
  [(3, 0xffffff03f0008a28a28a28a28a28, [0xffffff03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab41 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffff03f0008a28a28a28a28a28, [0xffffff03f0008a28a28a28a28a28, 0xffffc00000008208208208208208, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab42 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffff03f0008a28a28a28a28a28, [0xffffff03f0008a28a28a28a28a28, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab43 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffff03f0008a28a28a28a28a28, [0xffffff03f0008a28a28a28a28a28, 0xffffc00000008208208208208208, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab44 : List (ℕ × ℕ × List W) :=
  [(1, 0x3f0000000000000000000000000000, [0x3f0000000000000000000000000000, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab45 : List (ℕ × ℕ × List W) :=
  [(1, 0xffff000fc000003f2cb2cb2cb2cb2cb2, [0xffff000fc000003f2cb2cb2cb2cb2cb2, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab46 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc00000000000000000000000000000, [0xfc00000000000000000000000000000, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab47 : List (ℕ × ℕ × List W) :=
  [(1, 0xfff03f0000000005d75d75d75d75d75, [0xfff03f0000000005d75d75d75d75d75, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab48 : List (ℕ × ℕ × List W) :=
  [(1, 0x410410410410410, [0x410410410410410, 0xfff0000000000000c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab49 : List (ℕ × ℕ × List W) :=
  [(3, 0xffffc0000fc0fc00c30c30c30c30c30, [0xffffc0000fc0fc00c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab50 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffc0000fc0fc00c30c30c30c30c30, [0xffffc0000fc0fc00c30c30c30c30c30, 0xfff0000000000000c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab51 : List (ℕ × ℕ × List W) :=
  [(2, 0xffffc0000fc0fc00c30c30c30c30c30, [0xffffc0000fc0fc00c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab52 : List (ℕ × ℕ × List W) :=
  [(1, 0xffffc0000fc0fc00c30c30c30c30c30, [0xffffc0000fc0fc00c30c30c30c30c30, 0xfff0000000000000c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab53 : List (ℕ × ℕ × List W) :=
  [(1, 0x820820820820820, [0x820820820820820, 0xfff0000000000000c30c30c30c30c30, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab54 : List (ℕ × ℕ × List W) :=
  [(3, 0xfff00003f03f0008e38e38e38e38e38, [0xfff00003f03f0008e38e38e38e38e38, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab55 : List (ℕ × ℕ × List W) :=
  [(2, 0xfff00003f03f0008e38e38e38e38e38, [0xfff00003f03f0008e38e38e38e38e38, 0xfff0000000000000c30c30c30c30c30, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab56 : List (ℕ × ℕ × List W) :=
  [(2, 0xfff00003f03f0008e38e38e38e38e38, [0xfff00003f03f0008e38e38e38e38e38, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab57 : List (ℕ × ℕ × List W) :=
  [(1, 0xfff00003f03f0008e38e38e38e38e38, [0xfff00003f03f0008e38e38e38e38e38, 0xfff0000000000000c30c30c30c30c30, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab58 : List (ℕ × ℕ × List W) :=
  [(2, 0xffff03ffc000003f71c71c71c71c71c7, [0xffff03ffc000003f71c71c71c71c71c7, 0xf03f000fc000003f2082082082082082, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab59 : List (ℕ × ℕ × List W) :=
  [(1, 0xffff03ffc000003f71c71c71c71c71c7, [0xffff03ffc000003f71c71c71c71c71c7, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28])]

def tab60 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03ffc0fc0fc0fff2492492492492492, [0xf03ffc0fc0fc0fff2492492492492492, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28])]

def tab61 : List (ℕ × ℕ × List W) :=
  [(1, 0xf03f000fff03f03faaaaaaaaaaaaaaaa, [0xf03f000fff03f03faaaaaaaaaaaaaaaa, 0xf03f000fc000003f2082082082082082, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410])]

def tab62 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc0fff000fc0fc05555555555555555, [0xfc0fff000fc0fc05555555555555555, 0xfc003f0000000005145145145145145, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0x3f03f0008a28a28a28a28a28])]

def tab63 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc003f03f03f000db6db6db6db6db6d, [0xfc003f03f03f000db6db6db6db6db6d, 0xfc003f0000000005145145145145145, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc0000fc0fc00410410410410410])]

def tab64 : List (ℕ × ℕ × List W) :=
  [(2, 0xfc003fffffc08e38e38e38e38e38, [0xfc003fffffc08e38e38e38e38e38, 0xfc0000fc0fc00410410410410410, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145])]

def tab65 : List (ℕ × ℕ × List W) :=
  [(1, 0xfc003fffffc08e38e38e38e38e38, [0xfc003fffffc08e38e38e38e38e38, 0xfc0000fc0fc00410410410410410, 0x3f03f0008a28a28a28a28a28, 0xf00000000003ffff1041041041041041, 0x3ffc00006186186186186186, 0xffffc00000008208208208208208, 0xfff0000000000000c30c30c30c30c30, 0xf03f000fc000003f2082082082082082, 0xfc003f0000000005145145145145145])]

def table : List (ℕ × ℕ × List W) := tab0 ++ tab1 ++ tab2 ++ tab3 ++ tab4 ++ tab5 ++ tab6 ++ tab7 ++ tab8 ++ tab9 ++ tab10 ++ tab11 ++ tab12 ++ tab13 ++ tab14 ++ tab15 ++ tab16 ++ tab17 ++ tab18 ++ tab19 ++ tab20 ++ tab21 ++ tab22 ++ tab23 ++ tab24 ++ tab25 ++ tab26 ++ tab27 ++ tab28 ++ tab29 ++ tab30 ++ tab31 ++ tab32 ++ tab33 ++ tab34 ++ tab35 ++ tab36 ++ tab37 ++ tab38 ++ tab39 ++ tab40 ++ tab41 ++ tab42 ++ tab43 ++ tab44 ++ tab45 ++ tab46 ++ tab47 ++ tab48 ++ tab49 ++ tab50 ++ tab51 ++ tab52 ++ tab53 ++ tab54 ++ tab55 ++ tab56 ++ tab57 ++ tab58 ++ tab59 ++ tab60 ++ tab61 ++ tab62 ++ tab63 ++ tab64 ++ tab65

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1 : stateResult 8 ust1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2 : stateResult 8 ust2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3 : stateResult 8 ust3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4 : stateResult 8 ust4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5 : stateResult 8 ust5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6 : stateResult 8 ust6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7 : stateResult 8 ust7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8 : stateResult 8 ust8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9 : stateResult 8 ust9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa : stateResult 8 usta = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb : stateResult 8 ustb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc : stateResult 8 ustc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd : stateResult 8 ustd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe : stateResult 8 uste = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff : stateResult 8 ustf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg : stateResult 8 ustg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh : stateResult 8 usth = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi : stateResult 8 usti = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj : stateResult 8 ustj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk : stateResult 8 ustk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl : stateResult 8 ustl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm : stateResult 8 ustm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn : stateResult 8 ustn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo : stateResult 8 usto = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp : stateResult 8 ustp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq : stateResult 8 ustq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr : stateResult 8 ustr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs : stateResult 8 usts = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft : stateResult 8 ustt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu : stateResult 8 ustu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv : stateResult 8 ustv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw : stateResult 8 ustw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx : stateResult 8 ustx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc0 : List SearchState := [ust1,ust2,ust3,ust4,ust5,ust6,ust7,ust8,ust9,usta,ustb,ustc,ustd,uste,ustf,ustg,usth,usti,ustj,ustk,ustl,ustm,ustn,usto,ustp,ustq,ustr,usts,ustt,ustu,ustv,ustw,ustx]
theorem uhf0 : stateResult 9 ust0 = false := by
  apply coverResult (k := 6) (states := uhc0)
  · change uhc0.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc0, List.all_cons, List.all_nil, uhf1, uhf2, uhf3, uhf4, uhf5, uhf6, uhf7, uhf8, uhf9, uhfa, uhfb, uhfc, uhfd, uhfe, uhff, uhfg, uhfh, uhfi, uhfj, uhfk, uhfl, uhfm, uhfn, uhfo, uhfp, uhfq, uhfr, uhfs, uhft, uhfu, uhfv, uhfw, uhfx, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz : stateResult 8 ustz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10 : stateResult 8 ust10 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11 : stateResult 8 ust11 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12 : stateResult 8 ust12 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13 : stateResult 8 ust13 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14 : stateResult 8 ust14 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15 : stateResult 8 ust15 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16 : stateResult 8 ust16 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf17 : stateResult 8 ust17 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf18 : stateResult 8 ust18 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf19 : stateResult 8 ust19 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1a : stateResult 8 ust1a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1b : stateResult 8 ust1b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1c : stateResult 8 ust1c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcy : List SearchState := [ustz,ust10,ust11,ust12,ust13,ust14,ust15,ust16,ust17,ust18,ust19,ust1a,ust1b,ust1c]
theorem uhfy : stateResult 9 usty = false := by
  apply coverResult (k := 6) (states := uhcy)
  · change uhcy.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcy, List.all_cons, List.all_nil, uhfz, uhf10, uhf11, uhf12, uhf13, uhf14, uhf15, uhf16, uhf17, uhf18, uhf19, uhf1a, uhf1b, uhf1c, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1e : stateResult 8 ust1e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1f : stateResult 8 ust1f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1g : stateResult 8 ust1g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1h : stateResult 8 ust1h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1i : stateResult 8 ust1i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1j : stateResult 8 ust1j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1k : stateResult 8 ust1k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1l : stateResult 8 ust1l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1m : stateResult 8 ust1m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1n : stateResult 8 ust1n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1o : stateResult 8 ust1o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1p : stateResult 8 ust1p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1q : stateResult 8 ust1q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1r : stateResult 8 ust1r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1s : stateResult 8 ust1s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1t : stateResult 8 ust1t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1u : stateResult 8 ust1u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1v : stateResult 8 ust1v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1w : stateResult 8 ust1w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1x : stateResult 8 ust1x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1y : stateResult 8 ust1y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf1z : stateResult 8 ust1z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf20 : stateResult 8 ust20 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf21 : stateResult 8 ust21 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf22 : stateResult 8 ust22 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf23 : stateResult 8 ust23 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf24 : stateResult 8 ust24 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf25 : stateResult 8 ust25 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf26 : stateResult 8 ust26 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf27 : stateResult 8 ust27 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf28 : stateResult 8 ust28 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf29 : stateResult 8 ust29 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2a : stateResult 8 ust2a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2b : stateResult 8 ust2b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2c : stateResult 8 ust2c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2d : stateResult 8 ust2d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2e : stateResult 8 ust2e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2f : stateResult 8 ust2f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2g : stateResult 8 ust2g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2h : stateResult 8 ust2h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2i : stateResult 8 ust2i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2j : stateResult 8 ust2j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2k : stateResult 8 ust2k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc1d : List SearchState := [ust1e,ust1f,ust1g,ust1h,ust1i,ust1j,ust1k,ust1l,ust1m,ust1n,ust1o,ust1p,ust1q,ust1r,ust1s,ust1t,ust1u,ust1v,ust1w,ust1x,ust1y,ust1z,ust20,ust21,ust22,ust23,ust24,ust25,ust26,ust27,ust28,ust29,ust2a,ust2b,ust2c,ust2d,ust2e,ust2f,ust2g,ust2h,ust2i,ust2j,ust2k]
theorem uhf1d : stateResult 9 ust1d = false := by
  apply coverResult (k := 6) (states := uhc1d)
  · change uhc1d.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc1d, List.all_cons, List.all_nil, uhf1e, uhf1f, uhf1g, uhf1h, uhf1i, uhf1j, uhf1k, uhf1l, uhf1m, uhf1n, uhf1o, uhf1p, uhf1q, uhf1r, uhf1s, uhf1t, uhf1u, uhf1v, uhf1w, uhf1x, uhf1y, uhf1z, uhf20, uhf21, uhf22, uhf23, uhf24, uhf25, uhf26, uhf27, uhf28, uhf29, uhf2a, uhf2b, uhf2c, uhf2d, uhf2e, uhf2f, uhf2g, uhf2h, uhf2i, uhf2j, uhf2k, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2m : stateResult 8 ust2m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2n : stateResult 8 ust2n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2o : stateResult 8 ust2o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2p : stateResult 8 ust2p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2q : stateResult 8 ust2q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2r : stateResult 8 ust2r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2s : stateResult 8 ust2s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2t : stateResult 8 ust2t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2u : stateResult 8 ust2u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2v : stateResult 8 ust2v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2w : stateResult 8 ust2w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2x : stateResult 8 ust2x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2y : stateResult 8 ust2y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf2z : stateResult 8 ust2z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf30 : stateResult 8 ust30 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf31 : stateResult 8 ust31 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf32 : stateResult 8 ust32 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf33 : stateResult 8 ust33 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf34 : stateResult 8 ust34 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf35 : stateResult 8 ust35 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf36 : stateResult 8 ust36 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf37 : stateResult 8 ust37 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf38 : stateResult 8 ust38 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf39 : stateResult 8 ust39 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3a : stateResult 8 ust3a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3b : stateResult 8 ust3b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3c : stateResult 8 ust3c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3d : stateResult 8 ust3d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3e : stateResult 8 ust3e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3f : stateResult 8 ust3f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3g : stateResult 8 ust3g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3h : stateResult 8 ust3h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3i : stateResult 8 ust3i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3j : stateResult 8 ust3j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3k : stateResult 8 ust3k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3l : stateResult 8 ust3l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3m : stateResult 8 ust3m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3n : stateResult 8 ust3n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3o : stateResult 8 ust3o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3p : stateResult 8 ust3p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3q : stateResult 8 ust3q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3r : stateResult 8 ust3r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3s : stateResult 8 ust3s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3t : stateResult 8 ust3t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3u : stateResult 8 ust3u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc2l : List SearchState := [ust2m,ust2n,ust2o,ust2p,ust2q,ust2r,ust2s,ust2t,ust2u,ust2v,ust2w,ust2x,ust2y,ust2z,ust30,ust31,ust32,ust33,ust34,ust35,ust36,ust37,ust38,ust39,ust3a,ust3b,ust3c,ust3d,ust3e,ust3f,ust3g,ust3h,ust3i,ust3j,ust3k,ust3l,ust3m,ust3n,ust3o,ust3p,ust3q,ust3r,ust3s,ust3t,ust3u]
theorem uhf2l : stateResult 9 ust2l = false := by
  apply coverResult (k := 6) (states := uhc2l)
  · change uhc2l.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc2l, List.all_cons, List.all_nil, uhf2m, uhf2n, uhf2o, uhf2p, uhf2q, uhf2r, uhf2s, uhf2t, uhf2u, uhf2v, uhf2w, uhf2x, uhf2y, uhf2z, uhf30, uhf31, uhf32, uhf33, uhf34, uhf35, uhf36, uhf37, uhf38, uhf39, uhf3a, uhf3b, uhf3c, uhf3d, uhf3e, uhf3f, uhf3g, uhf3h, uhf3i, uhf3j, uhf3k, uhf3l, uhf3m, uhf3n, uhf3o, uhf3p, uhf3q, uhf3r, uhf3s, uhf3t, uhf3u, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3w : stateResult 8 ust3w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3x : stateResult 8 ust3x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3y : stateResult 8 ust3y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf3z : stateResult 8 ust3z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf40 : stateResult 8 ust40 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf41 : stateResult 8 ust41 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf42 : stateResult 8 ust42 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf43 : stateResult 8 ust43 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf44 : stateResult 8 ust44 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf45 : stateResult 8 ust45 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf46 : stateResult 8 ust46 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf47 : stateResult 8 ust47 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf48 : stateResult 8 ust48 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf49 : stateResult 8 ust49 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4a : stateResult 8 ust4a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4b : stateResult 8 ust4b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc3v : List SearchState := [ust3w,ust3x,ust3y,ust3z,ust40,ust41,ust42,ust43,ust44,ust45,ust46,ust47,ust48,ust49,ust4a,ust4b]
theorem uhf3v : stateResult 9 ust3v = false := by
  apply coverResult (k := 6) (states := uhc3v)
  · change uhc3v.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc3v, List.all_cons, List.all_nil, uhf3w, uhf3x, uhf3y, uhf3z, uhf40, uhf41, uhf42, uhf43, uhf44, uhf45, uhf46, uhf47, uhf48, uhf49, uhf4a, uhf4b, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4d : stateResult 8 ust4d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4e : stateResult 8 ust4e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4f : stateResult 8 ust4f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4g : stateResult 8 ust4g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4h : stateResult 8 ust4h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4i : stateResult 8 ust4i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4j : stateResult 8 ust4j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4k : stateResult 8 ust4k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4l : stateResult 8 ust4l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4m : stateResult 8 ust4m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4n : stateResult 8 ust4n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4o : stateResult 8 ust4o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4p : stateResult 8 ust4p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4q : stateResult 8 ust4q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4r : stateResult 8 ust4r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4s : stateResult 8 ust4s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4t : stateResult 8 ust4t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4u : stateResult 8 ust4u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4v : stateResult 8 ust4v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4w : stateResult 8 ust4w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4x : stateResult 8 ust4x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4y : stateResult 8 ust4y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf4z : stateResult 8 ust4z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf50 : stateResult 8 ust50 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf51 : stateResult 8 ust51 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf52 : stateResult 8 ust52 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf53 : stateResult 8 ust53 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf54 : stateResult 8 ust54 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf55 : stateResult 8 ust55 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf56 : stateResult 8 ust56 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf57 : stateResult 8 ust57 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc4c : List SearchState := [ust4d,ust4e,ust4f,ust4g,ust4h,ust4i,ust4j,ust4k,ust4l,ust4m,ust4n,ust4o,ust4p,ust4q,ust4r,ust4s,ust4t,ust4u,ust4v,ust4w,ust4x,ust4y,ust4z,ust50,ust51,ust52,ust53,ust54,ust55,ust56,ust57]
theorem uhf4c : stateResult 9 ust4c = false := by
  apply coverResult (k := 6) (states := uhc4c)
  · change uhc4c.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc4c, List.all_cons, List.all_nil, uhf4d, uhf4e, uhf4f, uhf4g, uhf4h, uhf4i, uhf4j, uhf4k, uhf4l, uhf4m, uhf4n, uhf4o, uhf4p, uhf4q, uhf4r, uhf4s, uhf4t, uhf4u, uhf4v, uhf4w, uhf4x, uhf4y, uhf4z, uhf50, uhf51, uhf52, uhf53, uhf54, uhf55, uhf56, uhf57, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf59 : stateResult 8 ust59 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5a : stateResult 8 ust5a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5b : stateResult 8 ust5b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5c : stateResult 8 ust5c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5d : stateResult 8 ust5d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5e : stateResult 8 ust5e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5f : stateResult 8 ust5f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5g : stateResult 8 ust5g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5h : stateResult 8 ust5h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5i : stateResult 8 ust5i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5j : stateResult 8 ust5j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5k : stateResult 8 ust5k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5l : stateResult 8 ust5l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5m : stateResult 8 ust5m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5n : stateResult 8 ust5n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5o : stateResult 8 ust5o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5p : stateResult 8 ust5p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5q : stateResult 8 ust5q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5r : stateResult 8 ust5r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5s : stateResult 8 ust5s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5t : stateResult 8 ust5t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5u : stateResult 8 ust5u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5v : stateResult 8 ust5v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5x : stateResult 7 ust5x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5y : stateResult 7 ust5y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf5z : stateResult 7 ust5z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf60 : stateResult 7 ust60 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf61 : stateResult 7 ust61 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf62 : stateResult 7 ust62 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf63 : stateResult 7 ust63 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf64 : stateResult 7 ust64 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf65 : stateResult 7 ust65 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf66 : stateResult 7 ust66 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf67 : stateResult 7 ust67 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf68 : stateResult 7 ust68 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf69 : stateResult 7 ust69 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6a : stateResult 7 ust6a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6b : stateResult 7 ust6b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6c : stateResult 7 ust6c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6d : stateResult 7 ust6d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6e : stateResult 7 ust6e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6f : stateResult 7 ust6f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6g : stateResult 7 ust6g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6h : stateResult 7 ust6h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc5w : List SearchState := [ust5x,ust5y,ust5z,ust60,ust61,ust62,ust63,ust64,ust65,ust66,ust67,ust68,ust69,ust6a,ust6b,ust6c,ust6d,ust6e,ust6f,ust6g,ust6h]
theorem uhf5w : stateResult 8 ust5w = false := by
  apply coverResult (k := 5) (states := uhc5w)
  · change uhc5w.all (fun c => !(stateResult 7 c)) = true
    simp only [uhc5w, List.all_cons, List.all_nil, uhf5x, uhf5y, uhf5z, uhf60, uhf61, uhf62, uhf63, uhf64, uhf65, uhf66, uhf67, uhf68, uhf69, uhf6a, uhf6b, uhf6c, uhf6d, uhf6e, uhf6f, uhf6g, uhf6h, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6i : stateResult 8 ust6i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6j : stateResult 8 ust6j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6k : stateResult 8 ust6k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6m : stateResult 7 ust6m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6n : stateResult 7 ust6n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6o : stateResult 7 ust6o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6p : stateResult 7 ust6p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6q : stateResult 7 ust6q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6r : stateResult 7 ust6r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6s : stateResult 7 ust6s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6t : stateResult 7 ust6t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6u : stateResult 7 ust6u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6v : stateResult 7 ust6v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6w : stateResult 7 ust6w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6x : stateResult 7 ust6x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6y : stateResult 7 ust6y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf6z : stateResult 7 ust6z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf70 : stateResult 7 ust70 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf71 : stateResult 7 ust71 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf72 : stateResult 7 ust72 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf73 : stateResult 7 ust73 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf74 : stateResult 7 ust74 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf75 : stateResult 7 ust75 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf76 : stateResult 7 ust76 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf77 : stateResult 7 ust77 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc6l : List SearchState := [ust6m,ust6n,ust6o,ust6p,ust6q,ust6r,ust6s,ust6t,ust6u,ust6v,ust6w,ust6x,ust6y,ust6z,ust70,ust71,ust72,ust73,ust74,ust75,ust76,ust77]
theorem uhf6l : stateResult 8 ust6l = false := by
  apply coverResult (k := 5) (states := uhc6l)
  · change uhc6l.all (fun c => !(stateResult 7 c)) = true
    simp only [uhc6l, List.all_cons, List.all_nil, uhf6m, uhf6n, uhf6o, uhf6p, uhf6q, uhf6r, uhf6s, uhf6t, uhf6u, uhf6v, uhf6w, uhf6x, uhf6y, uhf6z, uhf70, uhf71, uhf72, uhf73, uhf74, uhf75, uhf76, uhf77, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf78 : stateResult 8 ust78 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf79 : stateResult 8 ust79 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7a : stateResult 8 ust7a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7b : stateResult 8 ust7b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7c : stateResult 8 ust7c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc58 : List SearchState := [ust59,ust5a,ust5b,ust5c,ust5d,ust5e,ust5f,ust5g,ust4l,ust5h,ust5i,ust5j,ust5k,ust5l,ust5m,ust5n,ust5o,ust5p,ust5q,ust5r,ust5s,ust5t,ust5u,ust5v,ust5w,ust6i,ust6j,ust6k,ust6l,ust78,ust79,ust7a,ust7b,ust7c]
theorem uhf58 : stateResult 9 ust58 = false := by
  apply coverResult (k := 6) (states := uhc58)
  · change uhc58.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc58, List.all_cons, List.all_nil, uhf59, uhf5a, uhf5b, uhf5c, uhf5d, uhf5e, uhf5f, uhf5g, uhf4l, uhf5h, uhf5i, uhf5j, uhf5k, uhf5l, uhf5m, uhf5n, uhf5o, uhf5p, uhf5q, uhf5r, uhf5s, uhf5t, uhf5u, uhf5v, uhf5w, uhf6i, uhf6j, uhf6k, uhf6l, uhf78, uhf79, uhf7a, uhf7b, uhf7c, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7e : stateResult 8 ust7e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7f : stateResult 8 ust7f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7g : stateResult 8 ust7g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7h : stateResult 8 ust7h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7i : stateResult 8 ust7i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7j : stateResult 8 ust7j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7k : stateResult 8 ust7k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7l : stateResult 8 ust7l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7m : stateResult 8 ust7m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7n : stateResult 8 ust7n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7o : stateResult 8 ust7o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7p : stateResult 8 ust7p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7q : stateResult 8 ust7q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7r : stateResult 8 ust7r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7s : stateResult 8 ust7s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7t : stateResult 8 ust7t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7u : stateResult 8 ust7u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7v : stateResult 8 ust7v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7w : stateResult 8 ust7w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7x : stateResult 8 ust7x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7y : stateResult 8 ust7y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf7z : stateResult 8 ust7z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf80 : stateResult 8 ust80 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf81 : stateResult 8 ust81 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf82 : stateResult 8 ust82 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf83 : stateResult 8 ust83 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf84 : stateResult 8 ust84 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf85 : stateResult 8 ust85 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf86 : stateResult 8 ust86 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf87 : stateResult 8 ust87 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf88 : stateResult 8 ust88 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf89 : stateResult 8 ust89 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8a : stateResult 8 ust8a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8b : stateResult 8 ust8b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8c : stateResult 8 ust8c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8d : stateResult 8 ust8d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8e : stateResult 8 ust8e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8f : stateResult 8 ust8f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8g : stateResult 8 ust8g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8h : stateResult 8 ust8h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8i : stateResult 8 ust8i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8j : stateResult 8 ust8j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc7d : List SearchState := [ust7e,ust7f,ust7g,ust7h,ust7i,ust7j,ust7k,ust7l,ust7m,ust7n,ust7o,ust7p,ust7q,ust7r,ust7s,ust7t,ust7u,ust7v,ust7w,ust7x,ust7y,ust7z,ust80,ust81,ust82,ust83,ust84,ust85,ust86,ust87,ust88,ust89,ust8a,ust8b,ust8c,ust8d,ust8e,ust8f,ust8g,ust8h,ust8i,ust8j]
theorem uhf7d : stateResult 9 ust7d = false := by
  apply coverResult (k := 6) (states := uhc7d)
  · change uhc7d.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc7d, List.all_cons, List.all_nil, uhf7e, uhf7f, uhf7g, uhf7h, uhf7i, uhf7j, uhf7k, uhf7l, uhf7m, uhf7n, uhf7o, uhf7p, uhf7q, uhf7r, uhf7s, uhf7t, uhf7u, uhf7v, uhf7w, uhf7x, uhf7y, uhf7z, uhf80, uhf81, uhf82, uhf83, uhf84, uhf85, uhf86, uhf87, uhf88, uhf89, uhf8a, uhf8b, uhf8c, uhf8d, uhf8e, uhf8f, uhf8g, uhf8h, uhf8i, uhf8j, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8l : stateResult 8 ust8l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8m : stateResult 8 ust8m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8n : stateResult 8 ust8n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8o : stateResult 8 ust8o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8p : stateResult 8 ust8p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8q : stateResult 8 ust8q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8r : stateResult 8 ust8r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8s : stateResult 8 ust8s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8t : stateResult 8 ust8t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8u : stateResult 8 ust8u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8v : stateResult 8 ust8v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8w : stateResult 8 ust8w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8x : stateResult 8 ust8x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8y : stateResult 8 ust8y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf8z : stateResult 8 ust8z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf90 : stateResult 8 ust90 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf91 : stateResult 8 ust91 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf92 : stateResult 8 ust92 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf93 : stateResult 8 ust93 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf94 : stateResult 8 ust94 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf95 : stateResult 8 ust95 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf96 : stateResult 8 ust96 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf97 : stateResult 8 ust97 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf98 : stateResult 8 ust98 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf99 : stateResult 8 ust99 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9a : stateResult 8 ust9a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9b : stateResult 8 ust9b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9c : stateResult 8 ust9c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9d : stateResult 8 ust9d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9e : stateResult 8 ust9e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9f : stateResult 8 ust9f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9g : stateResult 8 ust9g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9h : stateResult 8 ust9h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9i : stateResult 8 ust9i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9j : stateResult 8 ust9j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9k : stateResult 8 ust9k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9l : stateResult 8 ust9l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9m : stateResult 8 ust9m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9n : stateResult 8 ust9n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9o : stateResult 8 ust9o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9p : stateResult 8 ust9p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9q : stateResult 8 ust9q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9r : stateResult 8 ust9r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9s : stateResult 8 ust9s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9t : stateResult 8 ust9t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9u : stateResult 8 ust9u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc8k : List SearchState := [ust8l,ust8m,ust8n,ust8o,ust8p,ust8q,ust8r,ust8s,ust8t,ust8u,ust8v,ust8w,ust8x,ust8y,ust8z,ust90,ust91,ust92,ust93,ust94,ust95,ust96,ust97,ust98,ust99,ust9a,ust9b,ust9c,ust9d,ust9e,ust9f,ust9g,ust9h,ust9i,ust9j,ust9k,ust9l,ust9m,ust9n,ust9o,ust9p,ust9q,ust9r,ust9s,ust9t,ust9u]
theorem uhf8k : stateResult 9 ust8k = false := by
  apply coverResult (k := 6) (states := uhc8k)
  · change uhc8k.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc8k, List.all_cons, List.all_nil, uhf8l, uhf8m, uhf8n, uhf8o, uhf8p, uhf8q, uhf8r, uhf8s, uhf8t, uhf8u, uhf8v, uhf8w, uhf8x, uhf8y, uhf8z, uhf90, uhf91, uhf92, uhf93, uhf94, uhf95, uhf96, uhf97, uhf98, uhf99, uhf9a, uhf9b, uhf9c, uhf9d, uhf9e, uhf9f, uhf9g, uhf9h, uhf9i, uhf9j, uhf9k, uhf9l, uhf9m, uhf9n, uhf9o, uhf9p, uhf9q, uhf9r, uhf9s, uhf9t, uhf9u, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9w : stateResult 8 ust9w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9x : stateResult 8 ust9x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9y : stateResult 8 ust9y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf9z : stateResult 8 ust9z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa0 : stateResult 8 usta0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa1 : stateResult 8 usta1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa2 : stateResult 8 usta2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa3 : stateResult 8 usta3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa4 : stateResult 8 usta4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa5 : stateResult 8 usta5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa6 : stateResult 8 usta6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa7 : stateResult 8 usta7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa8 : stateResult 8 usta8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfa9 : stateResult 8 usta9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfaa : stateResult 8 ustaa = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfab : stateResult 8 ustab = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfac : stateResult 8 ustac = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfad : stateResult 8 ustad = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfae : stateResult 8 ustae = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfaf : stateResult 8 ustaf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfag : stateResult 8 ustag = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfah : stateResult 8 ustah = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfai : stateResult 8 ustai = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfaj : stateResult 8 ustaj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfak : stateResult 8 ustak = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfal : stateResult 8 ustal = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfam : stateResult 8 ustam = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfan : stateResult 8 ustan = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfao : stateResult 8 ustao = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfap : stateResult 8 ustap = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfaq : stateResult 8 ustaq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfar : stateResult 8 ustar = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfas : stateResult 8 ustas = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfat : stateResult 8 ustat = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfau : stateResult 8 ustau = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfav : stateResult 8 ustav = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfaw : stateResult 8 ustaw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfax : stateResult 8 ustax = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfay : stateResult 8 ustay = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfaz : stateResult 8 ustaz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb0 : stateResult 8 ustb0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb1 : stateResult 8 ustb1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb2 : stateResult 8 ustb2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb3 : stateResult 8 ustb3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb4 : stateResult 8 ustb4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc9v : List SearchState := [ust9w,ust9x,ust9y,ust9z,usta0,usta1,usta2,usta3,usta4,usta5,usta6,usta7,usta8,usta9,ustaa,ustab,ustac,ustad,ustae,ustaf,ustag,ustah,ustai,ustaj,ustak,ustal,ustam,ustan,ustao,ustap,ustaq,ustar,ustas,ustat,ustau,ustav,ustaw,ustax,ustay,ustaz,ustb0,ustb1,ustb2,ustb3,ustb4]
theorem uhf9v : stateResult 9 ust9v = false := by
  apply coverResult (k := 6) (states := uhc9v)
  · change uhc9v.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc9v, List.all_cons, List.all_nil, uhf9w, uhf9x, uhf9y, uhf9z, uhfa0, uhfa1, uhfa2, uhfa3, uhfa4, uhfa5, uhfa6, uhfa7, uhfa8, uhfa9, uhfaa, uhfab, uhfac, uhfad, uhfae, uhfaf, uhfag, uhfah, uhfai, uhfaj, uhfak, uhfal, uhfam, uhfan, uhfao, uhfap, uhfaq, uhfar, uhfas, uhfat, uhfau, uhfav, uhfaw, uhfax, uhfay, uhfaz, uhfb0, uhfb1, uhfb2, uhfb3, uhfb4, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb6 : stateResult 8 ustb6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb7 : stateResult 8 ustb7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb8 : stateResult 8 ustb8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfb9 : stateResult 8 ustb9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfba : stateResult 8 ustba = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbb : stateResult 8 ustbb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbc : stateResult 8 ustbc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbd : stateResult 8 ustbd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbe : stateResult 8 ustbe = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbf : stateResult 8 ustbf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbg : stateResult 8 ustbg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbh : stateResult 8 ustbh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbi : stateResult 8 ustbi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbj : stateResult 8 ustbj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbk : stateResult 8 ustbk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbl : stateResult 8 ustbl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbm : stateResult 8 ustbm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbn : stateResult 8 ustbn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbo : stateResult 8 ustbo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbp : stateResult 8 ustbp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbq : stateResult 8 ustbq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbr : stateResult 8 ustbr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbs : stateResult 8 ustbs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbt : stateResult 8 ustbt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbu : stateResult 8 ustbu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbv : stateResult 8 ustbv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbw : stateResult 8 ustbw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbx : stateResult 8 ustbx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfby : stateResult 8 ustby = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfbz : stateResult 8 ustbz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc0 : stateResult 8 ustc0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc1 : stateResult 8 ustc1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc2 : stateResult 8 ustc2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc3 : stateResult 8 ustc3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc4 : stateResult 8 ustc4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc5 : stateResult 8 ustc5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc6 : stateResult 8 ustc6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc7 : stateResult 8 ustc7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc8 : stateResult 8 ustc8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfc9 : stateResult 8 ustc9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfca : stateResult 8 ustca = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcb : stateResult 8 ustcb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcc : stateResult 8 ustcc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcd : stateResult 8 ustcd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfce : stateResult 8 ustce = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcb5 : List SearchState := [ustb6,ustb7,ustb8,ustb9,ustba,ustbb,ustbc,ustbd,ustbe,ustbf,ustbg,ustbh,ustbi,ustbj,ustbk,ustbl,ustbm,ustbn,ustbo,ustbp,ustbq,ustbr,ustbs,ustbt,ustbu,ustbv,ustbw,ustbx,ustby,ustbz,ustc0,ustc1,ustc2,ustc3,ustc4,ustc5,ustc6,ustc7,ustc8,ustc9,ustca,ustcb,ustcc,ustcd,ustce]
theorem uhfb5 : stateResult 9 ustb5 = false := by
  apply coverResult (k := 6) (states := uhcb5)
  · change uhcb5.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcb5, List.all_cons, List.all_nil, uhfb6, uhfb7, uhfb8, uhfb9, uhfba, uhfbb, uhfbc, uhfbd, uhfbe, uhfbf, uhfbg, uhfbh, uhfbi, uhfbj, uhfbk, uhfbl, uhfbm, uhfbn, uhfbo, uhfbp, uhfbq, uhfbr, uhfbs, uhfbt, uhfbu, uhfbv, uhfbw, uhfbx, uhfby, uhfbz, uhfc0, uhfc1, uhfc2, uhfc3, uhfc4, uhfc5, uhfc6, uhfc7, uhfc8, uhfc9, uhfca, uhfcb, uhfcc, uhfcd, uhfce, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcg : stateResult 8 ustcg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfch : stateResult 8 ustch = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfci : stateResult 8 ustci = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcj : stateResult 8 ustcj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfck : stateResult 8 ustck = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcl : stateResult 8 ustcl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcm : stateResult 8 ustcm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcn : stateResult 8 ustcn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfco : stateResult 8 ustco = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcp : stateResult 8 ustcp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcq : stateResult 8 ustcq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcr : stateResult 8 ustcr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcs : stateResult 8 ustcs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfct : stateResult 8 ustct = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcu : stateResult 8 ustcu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcv : stateResult 8 ustcv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcw : stateResult 8 ustcw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcx : stateResult 8 ustcx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcy : stateResult 8 ustcy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfcz : stateResult 8 ustcz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd0 : stateResult 8 ustd0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd1 : stateResult 8 ustd1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd2 : stateResult 8 ustd2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd3 : stateResult 8 ustd3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd4 : stateResult 8 ustd4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd5 : stateResult 8 ustd5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd6 : stateResult 8 ustd6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd7 : stateResult 8 ustd7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd8 : stateResult 8 ustd8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfd9 : stateResult 8 ustd9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfda : stateResult 8 ustda = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdb : stateResult 8 ustdb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdc : stateResult 8 ustdc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdd : stateResult 8 ustdd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfde : stateResult 8 ustde = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdf : stateResult 8 ustdf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdg : stateResult 8 ustdg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhccf : List SearchState := [ustcg,ustch,ustci,ustcj,ustck,ustcl,ustcm,ustcn,ustco,ustcp,ustcq,ustcr,ustcs,ustct,ustcu,ustcv,ustcw,ustcx,ustcy,ustcz,ustd0,ustd1,ustd2,ustd3,ustd4,ustd5,ustd6,ustd7,ustd8,ustd9,ustda,ustdb,ustdc,ustdd,ustde,ustdf,ustdg]
theorem uhfcf : stateResult 9 ustcf = false := by
  apply coverResult (k := 6) (states := uhccf)
  · change uhccf.all (fun c => !(stateResult 8 c)) = true
    simp only [uhccf, List.all_cons, List.all_nil, uhfcg, uhfch, uhfci, uhfcj, uhfck, uhfcl, uhfcm, uhfcn, uhfco, uhfcp, uhfcq, uhfcr, uhfcs, uhfct, uhfcu, uhfcv, uhfcw, uhfcx, uhfcy, uhfcz, uhfd0, uhfd1, uhfd2, uhfd3, uhfd4, uhfd5, uhfd6, uhfd7, uhfd8, uhfd9, uhfda, uhfdb, uhfdc, uhfdd, uhfde, uhfdf, uhfdg, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdi : stateResult 8 ustdi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdj : stateResult 8 ustdj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdk : stateResult 8 ustdk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdl : stateResult 8 ustdl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdm : stateResult 8 ustdm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdn : stateResult 8 ustdn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdo : stateResult 8 ustdo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdp : stateResult 8 ustdp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdq : stateResult 8 ustdq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdr : stateResult 8 ustdr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfds : stateResult 8 ustds = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdt : stateResult 8 ustdt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdu : stateResult 8 ustdu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdv : stateResult 8 ustdv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdw : stateResult 8 ustdw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdx : stateResult 8 ustdx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdy : stateResult 8 ustdy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfdz : stateResult 8 ustdz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe0 : stateResult 8 uste0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe1 : stateResult 8 uste1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe2 : stateResult 8 uste2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe3 : stateResult 8 uste3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe4 : stateResult 8 uste4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe5 : stateResult 8 uste5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe6 : stateResult 8 uste6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe7 : stateResult 8 uste7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe8 : stateResult 8 uste8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfe9 : stateResult 8 uste9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfea : stateResult 8 ustea = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfeb : stateResult 8 usteb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfec : stateResult 8 ustec = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfed : stateResult 8 usted = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfee : stateResult 8 ustee = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfef : stateResult 8 ustef = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfeg : stateResult 8 usteg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfeh : stateResult 8 usteh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfei : stateResult 8 ustei = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfej : stateResult 8 ustej = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfek : stateResult 8 ustek = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfel : stateResult 8 ustel = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfem : stateResult 8 ustem = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfen : stateResult 8 usten = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfeo : stateResult 8 usteo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcdh : List SearchState := [ustdi,ustdj,ustdk,ustdl,ustdm,ustdn,ustdo,ustdp,ustdq,ustdr,ustds,ustdt,ustdu,ustdv,ustdw,ustdx,ustdy,ustdz,uste0,uste1,uste2,uste3,uste4,uste5,uste6,uste7,uste8,uste9,ustea,usteb,ustec,usted,ustee,ustef,usteg,usteh,ustei,ustej,ustek,ustel,ustem,usten,usteo]
theorem uhfdh : stateResult 9 ustdh = false := by
  apply coverResult (k := 6) (states := uhcdh)
  · change uhcdh.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcdh, List.all_cons, List.all_nil, uhfdi, uhfdj, uhfdk, uhfdl, uhfdm, uhfdn, uhfdo, uhfdp, uhfdq, uhfdr, uhfds, uhfdt, uhfdu, uhfdv, uhfdw, uhfdx, uhfdy, uhfdz, uhfe0, uhfe1, uhfe2, uhfe3, uhfe4, uhfe5, uhfe6, uhfe7, uhfe8, uhfe9, uhfea, uhfeb, uhfec, uhfed, uhfee, uhfef, uhfeg, uhfeh, uhfei, uhfej, uhfek, uhfel, uhfem, uhfen, uhfeo, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfeq : stateResult 8 usteq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfer : stateResult 8 uster = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfes : stateResult 8 ustes = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfet : stateResult 8 ustet = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfeu : stateResult 8 usteu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfev : stateResult 8 ustev = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfew : stateResult 8 ustew = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfex : stateResult 8 ustex = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfey : stateResult 8 ustey = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfez : stateResult 8 ustez = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff0 : stateResult 8 ustf0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff1 : stateResult 8 ustf1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff2 : stateResult 8 ustf2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff3 : stateResult 8 ustf3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff4 : stateResult 8 ustf4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff5 : stateResult 8 ustf5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff6 : stateResult 8 ustf6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff7 : stateResult 8 ustf7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff8 : stateResult 8 ustf8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhff9 : stateResult 8 ustf9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffa : stateResult 8 ustfa = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffb : stateResult 8 ustfb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffc : stateResult 8 ustfc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffd : stateResult 8 ustfd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffe : stateResult 8 ustfe = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfff : stateResult 8 ustff = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffg : stateResult 8 ustfg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffh : stateResult 8 ustfh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffi : stateResult 8 ustfi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffj : stateResult 8 ustfj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffk : stateResult 8 ustfk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffl : stateResult 8 ustfl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffm : stateResult 8 ustfm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffn : stateResult 8 ustfn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffo : stateResult 8 ustfo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffp : stateResult 8 ustfp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffq : stateResult 8 ustfq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffr : stateResult 8 ustfr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffs : stateResult 8 ustfs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfft : stateResult 8 ustft = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffu : stateResult 8 ustfu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffv : stateResult 8 ustfv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffw : stateResult 8 ustfw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffx : stateResult 8 ustfx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhffy : stateResult 8 ustfy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcep : List SearchState := [usteq,uster,ustes,ustet,usteu,ustev,ustew,ustex,ustey,ustez,ustf0,ustf1,ustf2,ustf3,ustf4,ustf5,ustf6,ustf7,ustf8,ustf9,ustfa,ustfb,ustfc,ustfd,ustfe,ustff,ustfg,ustfh,ustfi,ustfj,ustfk,ustfl,ustfm,ustfn,ustfo,ustfp,ustfq,ustfr,ustfs,ustft,ustfu,ustfv,ustfw,ustfx,ustfy]
theorem uhfep : stateResult 9 ustep = false := by
  apply coverResult (k := 6) (states := uhcep)
  · change uhcep.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcep, List.all_cons, List.all_nil, uhfeq, uhfer, uhfes, uhfet, uhfeu, uhfev, uhfew, uhfex, uhfey, uhfez, uhff0, uhff1, uhff2, uhff3, uhff4, uhff5, uhff6, uhff7, uhff8, uhff9, uhffa, uhffb, uhffc, uhffd, uhffe, uhfff, uhffg, uhffh, uhffi, uhffj, uhffk, uhffl, uhffm, uhffn, uhffo, uhffp, uhffq, uhffr, uhffs, uhfft, uhffu, uhffv, uhffw, uhffx, uhffy, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg0 : stateResult 8 ustg0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg1 : stateResult 8 ustg1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg2 : stateResult 8 ustg2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg4 : stateResult 7 ustg4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg5 : stateResult 7 ustg5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg6 : stateResult 7 ustg6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg7 : stateResult 7 ustg7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg8 : stateResult 7 ustg8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfg9 : stateResult 7 ustg9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfga : stateResult 7 ustga = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgb : stateResult 7 ustgb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgc : stateResult 7 ustgc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgd : stateResult 7 ustgd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfge : stateResult 7 ustge = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgf : stateResult 7 ustgf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgg : stateResult 7 ustgg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgh : stateResult 7 ustgh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgi : stateResult 7 ustgi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgj : stateResult 7 ustgj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgk : stateResult 7 ustgk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgl : stateResult 7 ustgl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgm : stateResult 7 ustgm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgn : stateResult 7 ustgn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgo : stateResult 7 ustgo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgp : stateResult 7 ustgp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgq : stateResult 7 ustgq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgr : stateResult 7 ustgr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgs : stateResult 7 ustgs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgt : stateResult 7 ustgt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgu : stateResult 7 ustgu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgv : stateResult 7 ustgv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgw : stateResult 7 ustgw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcg3 : List SearchState := [ustg4,ustg5,ustg6,ustg7,ustg8,ustg9,ustga,ustgb,ustgc,ustgd,ustge,ustgf,ustgg,ustgh,ustgi,ustgj,ustgk,ustgl,ustgm,ustgn,ustgo,ustgp,ustgq,ustgr,ustgs,ustgt,ustgu,ustgv,ustgw]
theorem uhfg3 : stateResult 8 ustg3 = false := by
  apply coverResult (k := 5) (states := uhcg3)
  · change uhcg3.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcg3, List.all_cons, List.all_nil, uhfg4, uhfg5, uhfg6, uhfg7, uhfg8, uhfg9, uhfga, uhfgb, uhfgc, uhfgd, uhfge, uhfgf, uhfgg, uhfgh, uhfgi, uhfgj, uhfgk, uhfgl, uhfgm, uhfgn, uhfgo, uhfgp, uhfgq, uhfgr, uhfgs, uhfgt, uhfgu, uhfgv, uhfgw, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgx : stateResult 8 ustgx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgy : stateResult 8 ustgy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfgz : stateResult 8 ustgz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh0 : stateResult 8 usth0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh1 : stateResult 8 usth1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh2 : stateResult 8 usth2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh3 : stateResult 8 usth3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh4 : stateResult 8 usth4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh5 : stateResult 8 usth5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh6 : stateResult 8 usth6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh7 : stateResult 8 usth7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh8 : stateResult 8 usth8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfh9 : stateResult 8 usth9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfha : stateResult 8 ustha = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhc : stateResult 7 usthc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhd : stateResult 7 usthd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhe : stateResult 7 usthe = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhf : stateResult 7 usthf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhg : stateResult 7 usthg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhh : stateResult 7 usthh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhi : stateResult 7 usthi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhj : stateResult 7 usthj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhk : stateResult 7 usthk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhl : stateResult 7 usthl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhm : stateResult 7 usthm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhn : stateResult 7 usthn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfho : stateResult 7 ustho = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhp : stateResult 7 usthp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhq : stateResult 7 usthq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhr : stateResult 7 usthr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhs : stateResult 7 usths = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfht : stateResult 7 ustht = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhu : stateResult 7 usthu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhv : stateResult 7 usthv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhw : stateResult 7 usthw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhx : stateResult 7 usthx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhy : stateResult 7 usthy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfhz : stateResult 7 usthz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi0 : stateResult 7 usti0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi1 : stateResult 7 usti1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi2 : stateResult 7 usti2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi3 : stateResult 7 usti3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi4 : stateResult 7 usti4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi5 : stateResult 7 usti5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhchb : List SearchState := [usthc,usthd,usthe,usthf,usthg,usthh,usthi,usthj,usthk,usthl,usthm,usthn,ustho,usthp,usthq,usthr,usths,ustht,usthu,usthv,usthw,usthx,usthy,usthz,usti0,usti1,usti2,usti3,usti4,usti5]
theorem uhfhb : stateResult 8 usthb = false := by
  apply coverResult (k := 5) (states := uhchb)
  · change uhchb.all (fun c => !(stateResult 7 c)) = true
    simp only [uhchb, List.all_cons, List.all_nil, uhfhc, uhfhd, uhfhe, uhfhf, uhfhg, uhfhh, uhfhi, uhfhj, uhfhk, uhfhl, uhfhm, uhfhn, uhfho, uhfhp, uhfhq, uhfhr, uhfhs, uhfht, uhfhu, uhfhv, uhfhw, uhfhx, uhfhy, uhfhz, uhfi0, uhfi1, uhfi2, uhfi3, uhfi4, uhfi5, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi6 : stateResult 8 usti6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi7 : stateResult 8 usti7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi8 : stateResult 8 usti8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfi9 : stateResult 8 usti9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfia : stateResult 8 ustia = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfic : stateResult 7 ustic = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfid : stateResult 7 ustid = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfie : stateResult 7 ustie = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfif : stateResult 7 ustif = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfig : stateResult 7 ustig = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfih : stateResult 7 ustih = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfii : stateResult 7 ustii = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfij : stateResult 7 ustij = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfik : stateResult 7 ustik = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfil : stateResult 7 ustil = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfim : stateResult 7 ustim = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfin : stateResult 7 ustin = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfio : stateResult 7 ustio = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfip : stateResult 7 ustip = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfiq : stateResult 7 ustiq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfir : stateResult 7 ustir = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfis : stateResult 7 ustis = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfit : stateResult 7 ustit = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfiu : stateResult 7 ustiu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfiv : stateResult 7 ustiv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfiw : stateResult 7 ustiw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfix : stateResult 7 ustix = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfiy : stateResult 7 ustiy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfiz : stateResult 7 ustiz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj0 : stateResult 7 ustj0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj1 : stateResult 7 ustj1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj2 : stateResult 7 ustj2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj3 : stateResult 7 ustj3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj4 : stateResult 7 ustj4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj5 : stateResult 7 ustj5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj6 : stateResult 7 ustj6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcib : List SearchState := [usthf,ustic,ustid,ustie,ustif,ustig,ustih,ustii,ustij,ustik,ustil,ustim,ustin,ustio,ustip,ustiq,ustir,ustis,ustit,ustiu,ustiv,ustiw,ustix,ustiy,ustiz,ustj0,ustj1,ustj2,ustj3,ustj4,ustj5,ustj6]
theorem uhfib : stateResult 8 ustib = false := by
  apply coverResult (k := 5) (states := uhcib)
  · change uhcib.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcib, List.all_cons, List.all_nil, uhfhf, uhfic, uhfid, uhfie, uhfif, uhfig, uhfih, uhfii, uhfij, uhfik, uhfil, uhfim, uhfin, uhfio, uhfip, uhfiq, uhfir, uhfis, uhfit, uhfiu, uhfiv, uhfiw, uhfix, uhfiy, uhfiz, uhfj0, uhfj1, uhfj2, uhfj3, uhfj4, uhfj5, uhfj6, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj7 : stateResult 8 ustj7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj8 : stateResult 8 ustj8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfj9 : stateResult 8 ustj9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfja : stateResult 8 ustja = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjb : stateResult 8 ustjb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjd : stateResult 7 ustjd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfje : stateResult 7 ustje = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjf : stateResult 7 ustjf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjg : stateResult 7 ustjg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjh : stateResult 7 ustjh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfji : stateResult 7 ustji = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjj : stateResult 7 ustjj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjk : stateResult 7 ustjk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjl : stateResult 7 ustjl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjm : stateResult 7 ustjm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjn : stateResult 7 ustjn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjo : stateResult 7 ustjo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjp : stateResult 7 ustjp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjq : stateResult 7 ustjq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjr : stateResult 7 ustjr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjs : stateResult 7 ustjs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjt : stateResult 7 ustjt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfju : stateResult 7 ustju = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjv : stateResult 7 ustjv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjw : stateResult 7 ustjw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjx : stateResult 7 ustjx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjy : stateResult 7 ustjy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfjz : stateResult 7 ustjz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk0 : stateResult 7 ustk0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk1 : stateResult 7 ustk1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk2 : stateResult 7 ustk2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk3 : stateResult 7 ustk3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk4 : stateResult 7 ustk4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk5 : stateResult 7 ustk5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk6 : stateResult 7 ustk6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk7 : stateResult 7 ustk7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk8 : stateResult 7 ustk8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcjc : List SearchState := [usthf,ustjd,ustje,ustjf,ustjg,ustjh,ustji,ustjj,ustjk,ustjl,ustjm,ustjn,ustjo,ustjp,ustjq,ustjr,ustjs,ustjt,ustju,ustjv,ustjw,ustjx,ustjy,ustjz,ustk0,ustk1,ustk2,ustk3,ustk4,ustk5,ustk6,ustk7,ustk8]
theorem uhfjc : stateResult 8 ustjc = false := by
  apply coverResult (k := 5) (states := uhcjc)
  · change uhcjc.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcjc, List.all_cons, List.all_nil, uhfhf, uhfjd, uhfje, uhfjf, uhfjg, uhfjh, uhfji, uhfjj, uhfjk, uhfjl, uhfjm, uhfjn, uhfjo, uhfjp, uhfjq, uhfjr, uhfjs, uhfjt, uhfju, uhfjv, uhfjw, uhfjx, uhfjy, uhfjz, uhfk0, uhfk1, uhfk2, uhfk3, uhfk4, uhfk5, uhfk6, uhfk7, uhfk8, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfk9 : stateResult 8 ustk9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfka : stateResult 8 ustka = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkb : stateResult 8 ustkb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkc : stateResult 8 ustkc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkd : stateResult 8 ustkd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfke : stateResult 8 ustke = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkf : stateResult 8 ustkf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkg : stateResult 8 ustkg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkh : stateResult 8 ustkh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfki : stateResult 8 ustki = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkj : stateResult 8 ustkj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkk : stateResult 8 ustkk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkl : stateResult 8 ustkl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkm : stateResult 8 ustkm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkn : stateResult 8 ustkn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfko : stateResult 8 ustko = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcfz : List SearchState := [ustg0,ustg1,ustg2,ustg3,ustgx,ustgy,ustgz,usth0,usth1,usth2,usth3,usth4,usth5,usth6,usth7,usth8,usth9,ustha,usthb,usti6,usti7,usti8,usti9,ustia,ustib,ustj7,ustj8,ustj9,ustja,ustjb,ustjc,ustk9,ustka,ustkb,ustkc,ustkd,ustke,ustkf,ustkg,ustkh,ustki,ustkj,ustkk,ustkl,ustkm,ustkn,ustko]
theorem uhffz : stateResult 9 ustfz = false := by
  apply coverResult (k := 6) (states := uhcfz)
  · change uhcfz.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcfz, List.all_cons, List.all_nil, uhfg0, uhfg1, uhfg2, uhfg3, uhfgx, uhfgy, uhfgz, uhfh0, uhfh1, uhfh2, uhfh3, uhfh4, uhfh5, uhfh6, uhfh7, uhfh8, uhfh9, uhfha, uhfhb, uhfi6, uhfi7, uhfi8, uhfi9, uhfia, uhfib, uhfj7, uhfj8, uhfj9, uhfja, uhfjb, uhfjc, uhfk9, uhfka, uhfkb, uhfkc, uhfkd, uhfke, uhfkf, uhfkg, uhfkh, uhfki, uhfkj, uhfkk, uhfkl, uhfkm, uhfkn, uhfko, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkq : stateResult 8 ustkq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkr : stateResult 8 ustkr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfks : stateResult 8 ustks = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkt : stateResult 8 ustkt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfku : stateResult 8 ustku = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkw : stateResult 7 ustkw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkx : stateResult 7 ustkx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfky : stateResult 7 ustky = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfkz : stateResult 7 ustkz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl0 : stateResult 7 ustl0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl1 : stateResult 7 ustl1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl2 : stateResult 7 ustl2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl3 : stateResult 7 ustl3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl4 : stateResult 7 ustl4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl5 : stateResult 7 ustl5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl6 : stateResult 7 ustl6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl7 : stateResult 7 ustl7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl8 : stateResult 7 ustl8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfl9 : stateResult 7 ustl9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfla : stateResult 7 ustla = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflb : stateResult 7 ustlb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflc : stateResult 7 ustlc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfld : stateResult 7 ustld = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfle : stateResult 7 ustle = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflf : stateResult 7 ustlf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflg : stateResult 7 ustlg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflh : stateResult 7 ustlh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfli : stateResult 7 ustli = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflj : stateResult 7 ustlj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflk : stateResult 7 ustlk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfll : stateResult 7 ustll = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflm : stateResult 7 ustlm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfln : stateResult 7 ustln = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflo : stateResult 7 ustlo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflp : stateResult 7 ustlp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflq : stateResult 7 ustlq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflr : stateResult 7 ustlr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhckv : List SearchState := [ustkw,ustkx,ustky,ustkz,ustl0,ustl1,ustl2,ustl3,ustl4,ustl5,ustl6,ustl7,ustl8,ustl9,ustla,ustlb,ustlc,ustld,ustle,ustlf,ustlg,ustlh,ustli,ustlj,ustlk,ustll,ustlm,ustln,ustlo,ustlp,ustlq,ustlr]
theorem uhfkv : stateResult 8 ustkv = false := by
  apply coverResult (k := 5) (states := uhckv)
  · change uhckv.all (fun c => !(stateResult 7 c)) = true
    simp only [uhckv, List.all_cons, List.all_nil, uhfkw, uhfkx, uhfky, uhfkz, uhfl0, uhfl1, uhfl2, uhfl3, uhfl4, uhfl5, uhfl6, uhfl7, uhfl8, uhfl9, uhfla, uhflb, uhflc, uhfld, uhfle, uhflf, uhflg, uhflh, uhfli, uhflj, uhflk, uhfll, uhflm, uhfln, uhflo, uhflp, uhflq, uhflr, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfls : stateResult 8 ustls = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflt : stateResult 8 ustlt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflu : stateResult 8 ustlu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflv : stateResult 8 ustlv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflw : stateResult 8 ustlw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfly : stateResult 7 ustly = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhflz : stateResult 7 ustlz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm0 : stateResult 7 ustm0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm1 : stateResult 7 ustm1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm2 : stateResult 7 ustm2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm3 : stateResult 7 ustm3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm4 : stateResult 7 ustm4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm5 : stateResult 7 ustm5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm6 : stateResult 7 ustm6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm7 : stateResult 7 ustm7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm8 : stateResult 7 ustm8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfm9 : stateResult 7 ustm9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfma : stateResult 7 ustma = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmb : stateResult 7 ustmb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmc : stateResult 7 ustmc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmd : stateResult 7 ustmd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfme : stateResult 7 ustme = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhclx : List SearchState := [ustih,ustii,ustij,ustly,ustlz,ustm0,ustik,ustil,ustim,ustin,ustio,ustip,ustiq,ustir,ustis,usthf,ustic,ustid,ustie,ustif,ustig,ustm1,ustm2,ustm3,ustm4,ustm5,ustm6,ustm7,ustm8,ustm9,ustma,ustmb,ustmc,ustmd,ustme]
theorem uhflx : stateResult 8 ustlx = false := by
  apply coverResult (k := 5) (states := uhclx)
  · change uhclx.all (fun c => !(stateResult 7 c)) = true
    simp only [uhclx, List.all_cons, List.all_nil, uhfih, uhfii, uhfij, uhfly, uhflz, uhfm0, uhfik, uhfil, uhfim, uhfin, uhfio, uhfip, uhfiq, uhfir, uhfis, uhfhf, uhfic, uhfid, uhfie, uhfif, uhfig, uhfm1, uhfm2, uhfm3, uhfm4, uhfm5, uhfm6, uhfm7, uhfm8, uhfm9, uhfma, uhfmb, uhfmc, uhfmd, uhfme, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmf : stateResult 8 ustmf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmg : stateResult 8 ustmg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmh : stateResult 8 ustmh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmi : stateResult 8 ustmi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmk : stateResult 7 ustmk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfml : stateResult 7 ustml = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmm : stateResult 7 ustmm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmn : stateResult 7 ustmn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmo : stateResult 7 ustmo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmp : stateResult 7 ustmp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmq : stateResult 7 ustmq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmr : stateResult 7 ustmr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfms : stateResult 7 ustms = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmt : stateResult 7 ustmt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmu : stateResult 7 ustmu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmv : stateResult 7 ustmv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmw : stateResult 7 ustmw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmx : stateResult 7 ustmx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmy : stateResult 7 ustmy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfmz : stateResult 7 ustmz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn0 : stateResult 7 ustn0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn1 : stateResult 7 ustn1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn2 : stateResult 7 ustn2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn3 : stateResult 7 ustn3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn4 : stateResult 7 ustn4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn5 : stateResult 7 ustn5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn6 : stateResult 7 ustn6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn7 : stateResult 7 ustn7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn8 : stateResult 7 ustn8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfn9 : stateResult 7 ustn9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfna : stateResult 7 ustna = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnb : stateResult 7 ustnb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnc : stateResult 7 ustnc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnd : stateResult 7 ustnd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcmj : List SearchState := [ustmk,ustml,ustmm,ustmn,ustmo,ustmp,ustmq,ustmr,ustms,ustmt,ustmu,ustmv,ustmw,ustmx,ustmy,ustmz,ustn0,ustn1,ustn2,ustn3,ustn4,ustn5,ustn6,ustn7,ustn8,ustn9,ustna,ustnb,ustnc,ustnd]
theorem uhfmj : stateResult 8 ustmj = false := by
  apply coverResult (k := 5) (states := uhcmj)
  · change uhcmj.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcmj, List.all_cons, List.all_nil, uhfmk, uhfml, uhfmm, uhfmn, uhfmo, uhfmp, uhfmq, uhfmr, uhfms, uhfmt, uhfmu, uhfmv, uhfmw, uhfmx, uhfmy, uhfmz, uhfn0, uhfn1, uhfn2, uhfn3, uhfn4, uhfn5, uhfn6, uhfn7, uhfn8, uhfn9, uhfna, uhfnb, uhfnc, uhfnd, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfne : stateResult 8 ustne = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnf : stateResult 8 ustnf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfng : stateResult 8 ustng = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnh : stateResult 8 ustnh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfni : stateResult 8 ustni = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnj : stateResult 8 ustnj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnk : stateResult 8 ustnk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnl : stateResult 8 ustnl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnm : stateResult 8 ustnm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnn : stateResult 8 ustnn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfno : stateResult 8 ustno = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnq : stateResult 7 ustnq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnr : stateResult 7 ustnr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfns : stateResult 7 ustns = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnt : stateResult 7 ustnt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnu : stateResult 7 ustnu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnv : stateResult 7 ustnv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnw : stateResult 7 ustnw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnx : stateResult 7 ustnx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfny : stateResult 7 ustny = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfnz : stateResult 7 ustnz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo0 : stateResult 7 usto0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo1 : stateResult 7 usto1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo2 : stateResult 7 usto2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo3 : stateResult 7 usto3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo4 : stateResult 7 usto4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo5 : stateResult 7 usto5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo6 : stateResult 7 usto6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo7 : stateResult 7 usto7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo8 : stateResult 7 usto8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfo9 : stateResult 7 usto9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoa : stateResult 7 ustoa = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfob : stateResult 7 ustob = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoc : stateResult 7 ustoc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfod : stateResult 7 ustod = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcnp : List SearchState := [ustnq,ustnr,ustns,ustnt,ustnu,ustnv,ustnw,ustnx,ustny,ustnz,usto0,usto1,usto2,usto3,usto4,usto5,usto6,usto7,usto8,usto9,ustoa,ustob,ustoc,ustod]
theorem uhfnp : stateResult 8 ustnp = false := by
  apply coverResult (k := 5) (states := uhcnp)
  · change uhcnp.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcnp, List.all_cons, List.all_nil, uhfnq, uhfnr, uhfns, uhfnt, uhfnu, uhfnv, uhfnw, uhfnx, uhfny, uhfnz, uhfo0, uhfo1, uhfo2, uhfo3, uhfo4, uhfo5, uhfo6, uhfo7, uhfo8, uhfo9, uhfoa, uhfob, uhfoc, uhfod, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoe : stateResult 8 ustoe = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfof : stateResult 8 ustof = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfog : stateResult 8 ustog = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoh : stateResult 8 ustoh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoi : stateResult 8 ustoi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoj : stateResult 8 ustoj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfok : stateResult 8 ustok = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfom : stateResult 7 ustom = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfon : stateResult 7 uston = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoo : stateResult 7 ustoo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfop : stateResult 7 ustop = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoq : stateResult 7 ustoq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfor : stateResult 7 ustor = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfos : stateResult 7 ustos = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfot : stateResult 7 ustot = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfou : stateResult 7 ustou = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfov : stateResult 7 ustov = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfow : stateResult 7 ustow = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfox : stateResult 7 ustox = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoy : stateResult 7 ustoy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfoz : stateResult 7 ustoz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp0 : stateResult 7 ustp0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp1 : stateResult 7 ustp1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp2 : stateResult 7 ustp2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp3 : stateResult 7 ustp3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp4 : stateResult 7 ustp4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp5 : stateResult 7 ustp5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp6 : stateResult 7 ustp6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp7 : stateResult 7 ustp7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp8 : stateResult 7 ustp8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfp9 : stateResult 7 ustp9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpa : stateResult 7 ustpa = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpb : stateResult 7 ustpb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpc : stateResult 7 ustpc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpd : stateResult 7 ustpd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpe : stateResult 7 ustpe = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpf : stateResult 7 ustpf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpg : stateResult 7 ustpg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcol : List SearchState := [ustom,uston,ustoo,ustop,ustoq,ustor,ustos,ustot,ustou,ustov,ustow,ustox,ustoy,ustoz,ustp0,ustp1,ustp2,ustp3,ustp4,ustp5,ustp6,ustp7,ustp8,ustp9,ustpa,ustpb,ustpc,ustpd,ustpe,ustpf,ustpg]
theorem uhfol : stateResult 8 ustol = false := by
  apply coverResult (k := 5) (states := uhcol)
  · change uhcol.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcol, List.all_cons, List.all_nil, uhfom, uhfon, uhfoo, uhfop, uhfoq, uhfor, uhfos, uhfot, uhfou, uhfov, uhfow, uhfox, uhfoy, uhfoz, uhfp0, uhfp1, uhfp2, uhfp3, uhfp4, uhfp5, uhfp6, uhfp7, uhfp8, uhfp9, uhfpa, uhfpb, uhfpc, uhfpd, uhfpe, uhfpf, uhfpg, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfph : stateResult 8 ustph = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpi : stateResult 8 ustpi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpj : stateResult 8 ustpj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpk : stateResult 8 ustpk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpl : stateResult 8 ustpl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhckp : List SearchState := [ustkq,ustkr,ustks,ustkt,ustku,ustkv,ustls,ustlt,ustlu,ustlv,ustlw,ustlx,ustmf,ustmg,ustmh,ustmi,ustmj,ustne,ustnf,ustng,ustnh,ustni,ustnj,ustnk,ustnl,ustnm,ustnn,ustno,ustnp,ustoe,ustof,ustog,ustoh,ustoi,ustoj,ustok,ustol,ustph,ustpi,ustpj,ustpk,ustpl]
theorem uhfkp : stateResult 9 ustkp = false := by
  apply coverResult (k := 6) (states := uhckp)
  · change uhckp.all (fun c => !(stateResult 8 c)) = true
    simp only [uhckp, List.all_cons, List.all_nil, uhfkq, uhfkr, uhfks, uhfkt, uhfku, uhfkv, uhfls, uhflt, uhflu, uhflv, uhflw, uhflx, uhfmf, uhfmg, uhfmh, uhfmi, uhfmj, uhfne, uhfnf, uhfng, uhfnh, uhfni, uhfnj, uhfnk, uhfnl, uhfnm, uhfnn, uhfno, uhfnp, uhfoe, uhfof, uhfog, uhfoh, uhfoi, uhfoj, uhfok, uhfol, uhfph, uhfpi, uhfpj, uhfpk, uhfpl, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpn : stateResult 8 ustpn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpo : stateResult 8 ustpo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpp : stateResult 8 ustpp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpq : stateResult 8 ustpq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpr : stateResult 8 ustpr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfps : stateResult 8 ustps = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpt : stateResult 8 ustpt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpu : stateResult 8 ustpu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpv : stateResult 8 ustpv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpw : stateResult 8 ustpw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpx : stateResult 8 ustpx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpy : stateResult 8 ustpy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfpz : stateResult 8 ustpz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq0 : stateResult 8 ustq0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq1 : stateResult 8 ustq1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq2 : stateResult 8 ustq2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq3 : stateResult 8 ustq3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq4 : stateResult 8 ustq4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq5 : stateResult 8 ustq5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq6 : stateResult 8 ustq6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq7 : stateResult 8 ustq7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq8 : stateResult 8 ustq8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfq9 : stateResult 8 ustq9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqa : stateResult 8 ustqa = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqb : stateResult 8 ustqb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqc : stateResult 8 ustqc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqd : stateResult 8 ustqd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqe : stateResult 8 ustqe = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqf : stateResult 8 ustqf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqg : stateResult 8 ustqg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqh : stateResult 8 ustqh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqi : stateResult 8 ustqi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqj : stateResult 8 ustqj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqk : stateResult 8 ustqk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfql : stateResult 8 ustql = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqm : stateResult 8 ustqm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqn : stateResult 8 ustqn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqo : stateResult 8 ustqo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqp : stateResult 8 ustqp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqq : stateResult 8 ustqq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqr : stateResult 8 ustqr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqs : stateResult 8 ustqs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqt : stateResult 8 ustqt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqu : stateResult 8 ustqu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqv : stateResult 8 ustqv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqw : stateResult 8 ustqw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqx : stateResult 8 ustqx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqy : stateResult 8 ustqy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfqz : stateResult 8 ustqz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr0 : stateResult 8 ustr0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr2 : stateResult 7 ustr2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr3 : stateResult 7 ustr3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr4 : stateResult 7 ustr4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr5 : stateResult 7 ustr5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr6 : stateResult 7 ustr6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr7 : stateResult 7 ustr7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr8 : stateResult 7 ustr8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfr9 : stateResult 7 ustr9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfra : stateResult 7 ustra = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrb : stateResult 7 ustrb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrc : stateResult 7 ustrc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrd : stateResult 7 ustrd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfre : stateResult 7 ustre = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrf : stateResult 7 ustrf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrg : stateResult 7 ustrg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrh : stateResult 7 ustrh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfri : stateResult 7 ustri = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrj : stateResult 7 ustrj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrk : stateResult 7 ustrk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrl : stateResult 7 ustrl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrm : stateResult 7 ustrm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrn : stateResult 7 ustrn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfro : stateResult 7 ustro = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrp : stateResult 7 ustrp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrq : stateResult 7 ustrq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrr : stateResult 7 ustrr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrs : stateResult 7 ustrs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrt : stateResult 7 ustrt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfru : stateResult 7 ustru = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrv : stateResult 7 ustrv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrw : stateResult 7 ustrw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrx : stateResult 7 ustrx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfry : stateResult 7 ustry = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfrz : stateResult 7 ustrz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcr1 : List SearchState := [ustr2,ustr3,ustr4,ustr5,ustr6,ustr7,ustr8,ustr9,ustra,ustrb,ustrc,ustrd,ustre,ustrf,ustrg,ustrh,ustri,ustrj,ustrk,ustrl,ustrm,ustrn,ustro,ustrp,ustrq,ustrr,ustrs,ustrt,ustru,ustrv,ustrw,ustrx,ustry,ustrz]
theorem uhfr1 : stateResult 8 ustr1 = false := by
  apply coverResult (k := 5) (states := uhcr1)
  · change uhcr1.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcr1, List.all_cons, List.all_nil, uhfr2, uhfr3, uhfr4, uhfr5, uhfr6, uhfr7, uhfr8, uhfr9, uhfra, uhfrb, uhfrc, uhfrd, uhfre, uhfrf, uhfrg, uhfrh, uhfri, uhfrj, uhfrk, uhfrl, uhfrm, uhfrn, uhfro, uhfrp, uhfrq, uhfrr, uhfrs, uhfrt, uhfru, uhfrv, uhfrw, uhfrx, uhfry, uhfrz, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs0 : stateResult 8 usts0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs1 : stateResult 8 usts1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs2 : stateResult 8 usts2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs3 : stateResult 8 usts3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs4 : stateResult 8 usts4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs5 : stateResult 8 usts5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs6 : stateResult 8 usts6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcpm : List SearchState := [ustpn,ustpo,ustpp,ustpq,ustpr,ustcr,ustps,ustpt,ustpu,ustpv,ustpw,ustpx,ustpy,ustpz,ustq0,ustq1,ustq2,ustq3,ustq4,ustq5,ustq6,ustq7,ustq8,ustq9,ustqa,ustqb,ustqc,ustqd,ustqe,ustqf,ustqg,ustqh,ustqi,ustqj,ustqk,ustql,ustqm,ustqn,ustqo,ustqp,ustqq,ustqr,ustqs,ustqt,ustqu,ustqv,ustqw,ustqx,ustqy,ustqz,ustr0,ustr1,usts0,usts1,usts2,usts3,usts4,usts5,usts6]
theorem uhfpm : stateResult 9 ustpm = false := by
  apply coverResult (k := 6) (states := uhcpm)
  · change uhcpm.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcpm, List.all_cons, List.all_nil, uhfpn, uhfpo, uhfpp, uhfpq, uhfpr, uhfcr, uhfps, uhfpt, uhfpu, uhfpv, uhfpw, uhfpx, uhfpy, uhfpz, uhfq0, uhfq1, uhfq2, uhfq3, uhfq4, uhfq5, uhfq6, uhfq7, uhfq8, uhfq9, uhfqa, uhfqb, uhfqc, uhfqd, uhfqe, uhfqf, uhfqg, uhfqh, uhfqi, uhfqj, uhfqk, uhfql, uhfqm, uhfqn, uhfqo, uhfqp, uhfqq, uhfqr, uhfqs, uhfqt, uhfqu, uhfqv, uhfqw, uhfqx, uhfqy, uhfqz, uhfr0, uhfr1, uhfs0, uhfs1, uhfs2, uhfs3, uhfs4, uhfs5, uhfs6, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs8 : stateResult 8 usts8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfs9 : stateResult 8 usts9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsa : stateResult 8 ustsa = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsb : stateResult 8 ustsb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsc : stateResult 8 ustsc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsd : stateResult 8 ustsd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfse : stateResult 8 ustse = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsf : stateResult 8 ustsf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsg : stateResult 8 ustsg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsh : stateResult 8 ustsh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsi : stateResult 8 ustsi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsj : stateResult 8 ustsj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsk : stateResult 8 ustsk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsl : stateResult 8 ustsl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsm : stateResult 8 ustsm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsn : stateResult 8 ustsn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfso : stateResult 8 ustso = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsp : stateResult 8 ustsp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsq : stateResult 8 ustsq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsr : stateResult 8 ustsr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfss : stateResult 8 ustss = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfst : stateResult 8 ustst = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsu : stateResult 8 ustsu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsv : stateResult 8 ustsv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsw : stateResult 8 ustsw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsx : stateResult 8 ustsx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsy : stateResult 8 ustsy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfsz : stateResult 8 ustsz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft0 : stateResult 8 ustt0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft1 : stateResult 8 ustt1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft2 : stateResult 8 ustt2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft3 : stateResult 8 ustt3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft4 : stateResult 8 ustt4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft5 : stateResult 8 ustt5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft6 : stateResult 8 ustt6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft7 : stateResult 8 ustt7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft8 : stateResult 8 ustt8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhft9 : stateResult 8 ustt9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfta : stateResult 8 ustta = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftb : stateResult 8 usttb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftc : stateResult 8 usttc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftd : stateResult 8 usttd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfte : stateResult 8 ustte = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftf : stateResult 8 usttf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftg : stateResult 8 usttg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfth : stateResult 8 ustth = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfti : stateResult 8 ustti = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftj : stateResult 8 usttj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftk : stateResult 8 usttk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftl : stateResult 8 usttl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftm : stateResult 8 usttm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftn : stateResult 8 usttn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcs7 : List SearchState := [usts8,usts9,ustsa,ustsb,ustsc,ustsd,ustse,ustsf,ustsg,ustsh,ustsi,ustsj,ustsk,ustsl,ustsm,ustsn,ustso,ustsp,ustsq,ustsr,ustss,ustst,ustsu,ustsv,ustsw,ustsx,ustsy,ustsz,ustt0,ustt1,ustt2,ustt3,ustt4,ustt5,ustt6,ustt7,ustt8,ustt9,ustta,usttb,usttc,usttd,ustte,usttf,usttg,ustth,ustti,usttj,usttk,usttl,usttm,usttn]
theorem uhfs7 : stateResult 9 usts7 = false := by
  apply coverResult (k := 6) (states := uhcs7)
  · change uhcs7.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcs7, List.all_cons, List.all_nil, uhfs8, uhfs9, uhfsa, uhfsb, uhfsc, uhfsd, uhfse, uhfsf, uhfsg, uhfsh, uhfsi, uhfsj, uhfsk, uhfsl, uhfsm, uhfsn, uhfso, uhfsp, uhfsq, uhfsr, uhfss, uhfst, uhfsu, uhfsv, uhfsw, uhfsx, uhfsy, uhfsz, uhft0, uhft1, uhft2, uhft3, uhft4, uhft5, uhft6, uhft7, uhft8, uhft9, uhfta, uhftb, uhftc, uhftd, uhfte, uhftf, uhftg, uhfth, uhfti, uhftj, uhftk, uhftl, uhftm, uhftn, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftp : stateResult 8 usttp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftq : stateResult 8 usttq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftr : stateResult 8 usttr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfts : stateResult 8 ustts = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftt : stateResult 8 usttt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftu : stateResult 8 usttu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftv : stateResult 8 usttv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftw : stateResult 8 usttw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftx : stateResult 8 usttx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfty : stateResult 8 ustty = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhftz : stateResult 8 usttz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu0 : stateResult 8 ustu0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu1 : stateResult 8 ustu1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu2 : stateResult 8 ustu2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu3 : stateResult 8 ustu3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu4 : stateResult 8 ustu4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu5 : stateResult 8 ustu5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu6 : stateResult 8 ustu6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu7 : stateResult 8 ustu7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu8 : stateResult 8 ustu8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfu9 : stateResult 8 ustu9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfua : stateResult 8 ustua = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfub : stateResult 8 ustub = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuc : stateResult 8 ustuc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfud : stateResult 8 ustud = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfue : stateResult 8 ustue = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuf : stateResult 8 ustuf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfug : stateResult 8 ustug = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuh : stateResult 8 ustuh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfui : stateResult 8 ustui = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuj : stateResult 8 ustuj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuk : stateResult 8 ustuk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhful : stateResult 8 ustul = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfum : stateResult 8 ustum = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfun : stateResult 8 ustun = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuo : stateResult 8 ustuo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfup : stateResult 8 ustup = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuq : stateResult 8 ustuq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfur : stateResult 8 ustur = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfus : stateResult 8 ustus = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfut : stateResult 8 ustut = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcto : List SearchState := [usttp,usttq,usttr,ustts,usttt,usttu,usttv,usttw,usttx,ustty,usttz,ustu0,ustu1,ustu2,ustu3,ustu4,ustu5,ustu6,ustu7,ustu8,ustu9,ustua,ustub,ustuc,ustud,ustue,ustuf,ustug,ustuh,ustui,ustuj,ustuk,ustul,ustum,ustun,ustuo,ustup,ustuq,ustur,ustus,ustut]
theorem uhfto : stateResult 9 ustto = false := by
  apply coverResult (k := 6) (states := uhcto)
  · change uhcto.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcto, List.all_cons, List.all_nil, uhftp, uhftq, uhftr, uhfts, uhftt, uhftu, uhftv, uhftw, uhftx, uhfty, uhftz, uhfu0, uhfu1, uhfu2, uhfu3, uhfu4, uhfu5, uhfu6, uhfu7, uhfu8, uhfu9, uhfua, uhfub, uhfuc, uhfud, uhfue, uhfuf, uhfug, uhfuh, uhfui, uhfuj, uhfuk, uhful, uhfum, uhfun, uhfuo, uhfup, uhfuq, uhfur, uhfus, uhfut, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuv : stateResult 8 ustuv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuw : stateResult 8 ustuw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfux : stateResult 8 ustux = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuy : stateResult 8 ustuy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfuz : stateResult 8 ustuz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv0 : stateResult 8 ustv0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv1 : stateResult 8 ustv1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv2 : stateResult 8 ustv2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv3 : stateResult 8 ustv3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv4 : stateResult 8 ustv4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv5 : stateResult 8 ustv5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv6 : stateResult 8 ustv6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv7 : stateResult 8 ustv7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv8 : stateResult 8 ustv8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfv9 : stateResult 8 ustv9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfva : stateResult 8 ustva = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvb : stateResult 8 ustvb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvc : stateResult 8 ustvc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvd : stateResult 8 ustvd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfve : stateResult 8 ustve = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvf : stateResult 8 ustvf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvg : stateResult 8 ustvg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvh : stateResult 8 ustvh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvi : stateResult 8 ustvi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvj : stateResult 8 ustvj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvk : stateResult 8 ustvk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvl : stateResult 8 ustvl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvm : stateResult 8 ustvm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvn : stateResult 8 ustvn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvo : stateResult 8 ustvo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvp : stateResult 8 ustvp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvq : stateResult 8 ustvq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvr : stateResult 8 ustvr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvs : stateResult 8 ustvs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvt : stateResult 8 ustvt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvu : stateResult 8 ustvu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvv : stateResult 8 ustvv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvw : stateResult 8 ustvw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvx : stateResult 8 ustvx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvy : stateResult 8 ustvy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfvz : stateResult 8 ustvz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcuu : List SearchState := [ustuv,ustuw,ustux,ustuy,ustuz,ustv0,ustv1,ustv2,ustv3,ustv4,ustv5,ustv6,ustv7,ustv8,ustv9,ustva,ustvb,ustvc,ustvd,ustve,ustvf,ustvg,ustvh,ustvi,ustvj,ustvk,ustvl,ustvm,ustvn,ustvo,ustvp,ustvq,ustvr,ustvs,ustvt,ustvu,ustvv,ustvw,ustvx,ustvy,ustvz]
theorem uhfuu : stateResult 9 ustuu = false := by
  apply coverResult (k := 6) (states := uhcuu)
  · change uhcuu.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcuu, List.all_cons, List.all_nil, uhfuv, uhfuw, uhfux, uhfuy, uhfuz, uhfv0, uhfv1, uhfv2, uhfv3, uhfv4, uhfv5, uhfv6, uhfv7, uhfv8, uhfv9, uhfva, uhfvb, uhfvc, uhfvd, uhfve, uhfvf, uhfvg, uhfvh, uhfvi, uhfvj, uhfvk, uhfvl, uhfvm, uhfvn, uhfvo, uhfvp, uhfvq, uhfvr, uhfvs, uhfvt, uhfvu, uhfvv, uhfvw, uhfvx, uhfvy, uhfvz, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw1 : stateResult 8 ustw1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw2 : stateResult 8 ustw2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw3 : stateResult 8 ustw3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw4 : stateResult 8 ustw4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw6 : stateResult 7 ustw6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw7 : stateResult 7 ustw7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw8 : stateResult 7 ustw8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfw9 : stateResult 7 ustw9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwa : stateResult 7 ustwa = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwb : stateResult 7 ustwb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwc : stateResult 7 ustwc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwd : stateResult 7 ustwd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwe : stateResult 7 ustwe = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwf : stateResult 7 ustwf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwg : stateResult 7 ustwg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwh : stateResult 7 ustwh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwi : stateResult 7 ustwi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwj : stateResult 7 ustwj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwk : stateResult 7 ustwk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwl : stateResult 7 ustwl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwm : stateResult 7 ustwm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwn : stateResult 7 ustwn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwo : stateResult 7 ustwo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwp : stateResult 7 ustwp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwq : stateResult 7 ustwq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwr : stateResult 7 ustwr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfws : stateResult 7 ustws = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwt : stateResult 7 ustwt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwu : stateResult 7 ustwu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwv : stateResult 7 ustwv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfww : stateResult 7 ustww = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwx : stateResult 7 ustwx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwy : stateResult 7 ustwy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfwz : stateResult 7 ustwz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx0 : stateResult 7 ustx0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx1 : stateResult 7 ustx1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx2 : stateResult 7 ustx2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcw5 : List SearchState := [ustw6,ustw7,ustw8,ustw9,ustwa,ustwb,ustwc,ustwd,ustwe,ustwf,ustwg,ustwh,ustwi,ustwj,ustwk,usthc,ustwl,ustwm,ustjg,ustwn,ustwo,ustwp,ustwq,ustwr,ustws,ustwt,ustwu,ustwv,ustww,ustwx,ustwy,ustwz,ustx0,ustx1,ustx2]
theorem uhfw5 : stateResult 8 ustw5 = false := by
  apply coverResult (k := 5) (states := uhcw5)
  · change uhcw5.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcw5, List.all_cons, List.all_nil, uhfw6, uhfw7, uhfw8, uhfw9, uhfwa, uhfwb, uhfwc, uhfwd, uhfwe, uhfwf, uhfwg, uhfwh, uhfwi, uhfwj, uhfwk, uhfhc, uhfwl, uhfwm, uhfjg, uhfwn, uhfwo, uhfwp, uhfwq, uhfwr, uhfws, uhfwt, uhfwu, uhfwv, uhfww, uhfwx, uhfwy, uhfwz, uhfx0, uhfx1, uhfx2, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx3 : stateResult 8 ustx3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx4 : stateResult 8 ustx4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx5 : stateResult 8 ustx5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx6 : stateResult 8 ustx6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx7 : stateResult 8 ustx7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfx8 : stateResult 8 ustx8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxa : stateResult 7 ustxa = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxb : stateResult 7 ustxb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxc : stateResult 7 ustxc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxd : stateResult 7 ustxd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxe : stateResult 7 ustxe = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxf : stateResult 7 ustxf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxg : stateResult 7 ustxg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxh : stateResult 7 ustxh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxi : stateResult 7 ustxi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxj : stateResult 7 ustxj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxk : stateResult 7 ustxk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxl : stateResult 7 ustxl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxm : stateResult 7 ustxm = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxn : stateResult 7 ustxn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxo : stateResult 7 ustxo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxp : stateResult 7 ustxp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxq : stateResult 7 ustxq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxr : stateResult 7 ustxr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxs : stateResult 7 ustxs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxt : stateResult 7 ustxt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxu : stateResult 7 ustxu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxv : stateResult 7 ustxv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxw : stateResult 7 ustxw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxx : stateResult 7 ustxx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxy : stateResult 7 ustxy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfxz : stateResult 7 ustxz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy0 : stateResult 7 usty0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy1 : stateResult 7 usty1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy2 : stateResult 7 usty2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy3 : stateResult 7 usty3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy4 : stateResult 7 usty4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy5 : stateResult 7 usty5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy6 : stateResult 7 usty6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy7 : stateResult 7 usty7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy8 : stateResult 7 usty8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcx9 : List SearchState := [ustxa,ustxb,ustxc,ustxd,ustxe,ustxf,ustxg,ustxh,ustxi,ustxj,ustxk,ustxl,ustxm,ustxn,ustxo,ustxp,ustxq,ustxr,ustxs,ustxt,ustxu,ustxv,ustxw,ustxx,ustxy,ustxz,usty0,usty1,usty2,usty3,usty4,usty5,usty6,usty7,usty8]
theorem uhfx9 : stateResult 8 ustx9 = false := by
  apply coverResult (k := 5) (states := uhcx9)
  · change uhcx9.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcx9, List.all_cons, List.all_nil, uhfxa, uhfxb, uhfxc, uhfxd, uhfxe, uhfxf, uhfxg, uhfxh, uhfxi, uhfxj, uhfxk, uhfxl, uhfxm, uhfxn, uhfxo, uhfxp, uhfxq, uhfxr, uhfxs, uhfxt, uhfxu, uhfxv, uhfxw, uhfxx, uhfxy, uhfxz, uhfy0, uhfy1, uhfy2, uhfy3, uhfy4, uhfy5, uhfy6, uhfy7, uhfy8, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfy9 : stateResult 8 usty9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfya : stateResult 8 ustya = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyb : stateResult 8 ustyb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyc : stateResult 8 ustyc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfye : stateResult 7 ustye = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyf : stateResult 7 ustyf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyg : stateResult 7 ustyg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyh : stateResult 7 ustyh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyi : stateResult 7 ustyi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyj : stateResult 7 ustyj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyk : stateResult 7 ustyk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyl : stateResult 7 ustyl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfym : stateResult 7 ustym = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyn : stateResult 7 ustyn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyo : stateResult 7 ustyo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyp : stateResult 7 ustyp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyq : stateResult 7 ustyq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyr : stateResult 7 ustyr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfys : stateResult 7 ustys = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyt : stateResult 7 ustyt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyu : stateResult 7 ustyu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyv : stateResult 7 ustyv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyw : stateResult 7 ustyw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyx : stateResult 7 ustyx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyy : stateResult 7 ustyy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfyz : stateResult 7 ustyz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz0 : stateResult 7 ustz0 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz1 : stateResult 7 ustz1 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz2 : stateResult 7 ustz2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz3 : stateResult 7 ustz3 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz4 : stateResult 7 ustz4 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz5 : stateResult 7 ustz5 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz6 : stateResult 7 ustz6 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz7 : stateResult 7 ustz7 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcyd : List SearchState := [ustye,ustyf,ustyg,ustyh,ustyi,ustyj,ustyk,ustyl,ustym,ustyn,ustyo,ustyp,ustyq,ustyr,ustys,ustyt,ustyu,ustyv,ustyw,ustyx,ustyy,ustyz,ustz0,ustz1,ustz2,ustz3,ustz4,ustz5,ustz6,ustz7]
theorem uhfyd : stateResult 8 ustyd = false := by
  apply coverResult (k := 5) (states := uhcyd)
  · change uhcyd.all (fun c => !(stateResult 7 c)) = true
    simp only [uhcyd, List.all_cons, List.all_nil, uhfye, uhfyf, uhfyg, uhfyh, uhfyi, uhfyj, uhfyk, uhfyl, uhfym, uhfyn, uhfyo, uhfyp, uhfyq, uhfyr, uhfys, uhfyt, uhfyu, uhfyv, uhfyw, uhfyx, uhfyy, uhfyz, uhfz0, uhfz1, uhfz2, uhfz3, uhfz4, uhfz5, uhfz6, uhfz7, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz8 : stateResult 8 ustz8 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfz9 : stateResult 8 ustz9 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfza : stateResult 8 ustza = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzb : stateResult 8 ustzb = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzc : stateResult 8 ustzc = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzd : stateResult 8 ustzd = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfze : stateResult 8 ustze = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzf : stateResult 8 ustzf = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzg : stateResult 8 ustzg = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzh : stateResult 8 ustzh = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzi : stateResult 8 ustzi = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzj : stateResult 8 ustzj = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzk : stateResult 8 ustzk = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzl : stateResult 8 ustzl = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhcw0 : List SearchState := [ustw1,ustw2,ustw3,ustw4,ustw5,ustx3,ustx4,ustx5,ustx6,ustx7,ustx8,ustx9,usty9,ustya,ustyb,ustyc,ustyd,ustz8,ustz9,ustza,ustzb,ustzc,ustzd,ustze,ustzf,ustzg,ustzh,ustzi,ustzj,ustzk,ustzl]
theorem uhfw0 : stateResult 9 ustw0 = false := by
  apply coverResult (k := 6) (states := uhcw0)
  · change uhcw0.all (fun c => !(stateResult 8 c)) = true
    simp only [uhcw0, List.all_cons, List.all_nil, uhfw1, uhfw2, uhfw3, uhfw4, uhfw5, uhfx3, uhfx4, uhfx5, uhfx6, uhfx7, uhfx8, uhfx9, uhfy9, uhfya, uhfyb, uhfyc, uhfyd, uhfz8, uhfz9, uhfza, uhfzb, uhfzc, uhfzd, uhfze, uhfzf, uhfzg, uhfzh, uhfzi, uhfzj, uhfzk, uhfzl, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzn : stateResult 8 ustzn = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzo : stateResult 8 ustzo = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzp : stateResult 8 ustzp = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzq : stateResult 8 ustzq = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzr : stateResult 8 ustzr = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzs : stateResult 8 ustzs = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzt : stateResult 8 ustzt = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzu : stateResult 8 ustzu = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzv : stateResult 8 ustzv = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzw : stateResult 8 ustzw = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzx : stateResult 8 ustzx = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzy : stateResult 8 ustzy = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhfzz : stateResult 8 ustzz = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf100 : stateResult 8 ust100 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf101 : stateResult 8 ust101 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf102 : stateResult 8 ust102 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf103 : stateResult 8 ust103 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf104 : stateResult 8 ust104 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf105 : stateResult 8 ust105 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf106 : stateResult 8 ust106 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf107 : stateResult 8 ust107 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf108 : stateResult 8 ust108 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf109 : stateResult 8 ust109 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10a : stateResult 8 ust10a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10b : stateResult 8 ust10b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10c : stateResult 8 ust10c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10d : stateResult 8 ust10d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10e : stateResult 8 ust10e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10f : stateResult 8 ust10f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10g : stateResult 8 ust10g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10h : stateResult 8 ust10h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10i : stateResult 8 ust10i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10j : stateResult 8 ust10j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10k : stateResult 8 ust10k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10l : stateResult 8 ust10l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10m : stateResult 8 ust10m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10n : stateResult 8 ust10n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhczm : List SearchState := [ustzn,ustzo,ustzp,ustzq,ustzr,ustzs,ustzt,ustzu,ustzv,ustzw,ustzx,ustzy,ustzz,ust100,ust101,ust102,ust103,ust104,ust105,ust106,ust107,ust108,ust109,ust10a,ust10b,ust10c,ust10d,ust10e,ust10f,ust10g,ust10h,ust10i,ust10j,ust10k,ust10l,ust10m,ust10n]
theorem uhfzm : stateResult 9 ustzm = false := by
  apply coverResult (k := 6) (states := uhczm)
  · change uhczm.all (fun c => !(stateResult 8 c)) = true
    simp only [uhczm, List.all_cons, List.all_nil, uhfzn, uhfzo, uhfzp, uhfzq, uhfzr, uhfzs, uhfzt, uhfzu, uhfzv, uhfzw, uhfzx, uhfzy, uhfzz, uhf100, uhf101, uhf102, uhf103, uhf104, uhf105, uhf106, uhf107, uhf108, uhf109, uhf10a, uhf10b, uhf10c, uhf10d, uhf10e, uhf10f, uhf10g, uhf10h, uhf10i, uhf10j, uhf10k, uhf10l, uhf10m, uhf10n, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10p : stateResult 8 ust10p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10q : stateResult 8 ust10q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10r : stateResult 8 ust10r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10s : stateResult 8 ust10s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10t : stateResult 8 ust10t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10u : stateResult 8 ust10u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10v : stateResult 8 ust10v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10w : stateResult 8 ust10w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10x : stateResult 8 ust10x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10y : stateResult 8 ust10y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf10z : stateResult 8 ust10z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf110 : stateResult 8 ust110 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf111 : stateResult 8 ust111 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf112 : stateResult 8 ust112 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf113 : stateResult 8 ust113 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf114 : stateResult 8 ust114 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf115 : stateResult 8 ust115 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf116 : stateResult 8 ust116 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf117 : stateResult 8 ust117 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf118 : stateResult 8 ust118 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf119 : stateResult 8 ust119 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11a : stateResult 8 ust11a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11b : stateResult 8 ust11b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11c : stateResult 8 ust11c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11d : stateResult 8 ust11d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11e : stateResult 8 ust11e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11f : stateResult 8 ust11f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11g : stateResult 8 ust11g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11h : stateResult 8 ust11h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11i : stateResult 8 ust11i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11j : stateResult 8 ust11j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11k : stateResult 8 ust11k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11l : stateResult 8 ust11l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11m : stateResult 8 ust11m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11n : stateResult 8 ust11n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11o : stateResult 8 ust11o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11p : stateResult 8 ust11p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11q : stateResult 8 ust11q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc10o : List SearchState := [ust10p,ust10q,ust10r,ust10s,ust10t,ust10u,ust10v,ust10w,ust10x,ust10y,ust10z,ust110,ust111,ust112,ust113,ust114,ust115,ust116,ust117,ust118,ust119,ust11a,ust11b,ust11c,ust11d,ust11e,ust11f,ust11g,ust11h,ust11i,ust11j,ust11k,ust11l,ust11m,ust11n,ust11o,ust11p,ust11q]
theorem uhf10o : stateResult 9 ust10o = false := by
  apply coverResult (k := 6) (states := uhc10o)
  · change uhc10o.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc10o, List.all_cons, List.all_nil, uhf10p, uhf10q, uhf10r, uhf10s, uhf10t, uhf10u, uhf10v, uhf10w, uhf10x, uhf10y, uhf10z, uhf110, uhf111, uhf112, uhf113, uhf114, uhf115, uhf116, uhf117, uhf118, uhf119, uhf11a, uhf11b, uhf11c, uhf11d, uhf11e, uhf11f, uhf11g, uhf11h, uhf11i, uhf11j, uhf11k, uhf11l, uhf11m, uhf11n, uhf11o, uhf11p, uhf11q, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11s : stateResult 8 ust11s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11t : stateResult 8 ust11t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11u : stateResult 8 ust11u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11v : stateResult 8 ust11v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11w : stateResult 8 ust11w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11x : stateResult 8 ust11x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11y : stateResult 8 ust11y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf11z : stateResult 8 ust11z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf120 : stateResult 8 ust120 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf121 : stateResult 8 ust121 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf122 : stateResult 8 ust122 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf123 : stateResult 8 ust123 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf124 : stateResult 8 ust124 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf125 : stateResult 8 ust125 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf126 : stateResult 8 ust126 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf128 : stateResult 7 ust128 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf129 : stateResult 7 ust129 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12a : stateResult 7 ust12a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12b : stateResult 7 ust12b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12c : stateResult 7 ust12c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12d : stateResult 7 ust12d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12e : stateResult 7 ust12e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12f : stateResult 7 ust12f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12g : stateResult 7 ust12g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12h : stateResult 7 ust12h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12i : stateResult 7 ust12i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12j : stateResult 7 ust12j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12k : stateResult 7 ust12k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12l : stateResult 7 ust12l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12m : stateResult 7 ust12m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12n : stateResult 7 ust12n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12o : stateResult 7 ust12o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12p : stateResult 7 ust12p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12q : stateResult 7 ust12q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12r : stateResult 7 ust12r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12s : stateResult 7 ust12s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12t : stateResult 7 ust12t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12u : stateResult 7 ust12u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12v : stateResult 7 ust12v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12w : stateResult 7 ust12w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12x : stateResult 7 ust12x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12y : stateResult 7 ust12y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf12z : stateResult 7 ust12z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf130 : stateResult 7 ust130 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf131 : stateResult 7 ust131 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc127 : List SearchState := [ust128,ust129,ust12a,ust12b,ust12c,ust12d,ust12e,ust12f,ust12g,ust12h,ust12i,ust12j,ust12k,ust12l,ust12m,ust12n,ust12o,ust12p,ust12q,ust12r,ust12s,ust12t,ust12u,ust12v,ust12w,ust12x,ust12y,ust12z,ust130,ust131]
theorem uhf127 : stateResult 8 ust127 = false := by
  apply coverResult (k := 5) (states := uhc127)
  · change uhc127.all (fun c => !(stateResult 7 c)) = true
    simp only [uhc127, List.all_cons, List.all_nil, uhf128, uhf129, uhf12a, uhf12b, uhf12c, uhf12d, uhf12e, uhf12f, uhf12g, uhf12h, uhf12i, uhf12j, uhf12k, uhf12l, uhf12m, uhf12n, uhf12o, uhf12p, uhf12q, uhf12r, uhf12s, uhf12t, uhf12u, uhf12v, uhf12w, uhf12x, uhf12y, uhf12z, uhf130, uhf131, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf132 : stateResult 8 ust132 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf133 : stateResult 8 ust133 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf134 : stateResult 8 ust134 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf135 : stateResult 8 ust135 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf136 : stateResult 8 ust136 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf137 : stateResult 8 ust137 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf139 : stateResult 7 ust139 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13a : stateResult 7 ust13a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13b : stateResult 7 ust13b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13c : stateResult 7 ust13c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13d : stateResult 7 ust13d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13e : stateResult 7 ust13e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13f : stateResult 7 ust13f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13g : stateResult 7 ust13g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13h : stateResult 7 ust13h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13i : stateResult 7 ust13i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13j : stateResult 7 ust13j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13k : stateResult 7 ust13k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13l : stateResult 7 ust13l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13m : stateResult 7 ust13m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc138 : List SearchState := [ust139,ust13a,ust13b,ust13c,ust13d,ust13e,ust13f,ust13g,ust13h,ust13i,ust13j,ust13k,ust13l,ust13m]
theorem uhf138 : stateResult 8 ust138 = false := by
  apply coverResult (k := 5) (states := uhc138)
  · change uhc138.all (fun c => !(stateResult 7 c)) = true
    simp only [uhc138, List.all_cons, List.all_nil, uhf139, uhf13a, uhf13b, uhf13c, uhf13d, uhf13e, uhf13f, uhf13g, uhf13h, uhf13i, uhf13j, uhf13k, uhf13l, uhf13m, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13n : stateResult 8 ust13n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13o : stateResult 8 ust13o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13p : stateResult 8 ust13p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13q : stateResult 8 ust13q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13r : stateResult 8 ust13r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13s : stateResult 8 ust13s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13t : stateResult 8 ust13t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc11r : List SearchState := [ust11s,ust11t,ust11u,ust11v,ust11w,ustcr,ust11x,ust11y,ust11z,ust120,ust121,ust122,ust111,ust123,ust124,ust125,ust126,ust127,ust132,ust133,ust134,ust135,ust136,ust137,ust138,ust13n,ust13o,ust13p,ust13q,ust13r,ust13s,ust13t]
theorem uhf11r : stateResult 9 ust11r = false := by
  apply coverResult (k := 6) (states := uhc11r)
  · change uhc11r.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc11r, List.all_cons, List.all_nil, uhf11s, uhf11t, uhf11u, uhf11v, uhf11w, uhfcr, uhf11x, uhf11y, uhf11z, uhf120, uhf121, uhf122, uhf111, uhf123, uhf124, uhf125, uhf126, uhf127, uhf132, uhf133, uhf134, uhf135, uhf136, uhf137, uhf138, uhf13n, uhf13o, uhf13p, uhf13q, uhf13r, uhf13s, uhf13t, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13v : stateResult 8 ust13v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13w : stateResult 8 ust13w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13x : stateResult 8 ust13x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13y : stateResult 8 ust13y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf13z : stateResult 8 ust13z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf140 : stateResult 8 ust140 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf141 : stateResult 8 ust141 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf142 : stateResult 8 ust142 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf143 : stateResult 8 ust143 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf144 : stateResult 8 ust144 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf145 : stateResult 8 ust145 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf146 : stateResult 8 ust146 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf147 : stateResult 8 ust147 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf148 : stateResult 8 ust148 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf149 : stateResult 8 ust149 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14a : stateResult 8 ust14a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14b : stateResult 8 ust14b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14c : stateResult 8 ust14c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14d : stateResult 8 ust14d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14e : stateResult 8 ust14e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14f : stateResult 8 ust14f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14g : stateResult 8 ust14g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14h : stateResult 8 ust14h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14i : stateResult 8 ust14i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14j : stateResult 8 ust14j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14k : stateResult 8 ust14k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14l : stateResult 8 ust14l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14m : stateResult 8 ust14m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14n : stateResult 8 ust14n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14o : stateResult 8 ust14o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14p : stateResult 8 ust14p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14q : stateResult 8 ust14q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14r : stateResult 8 ust14r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14s : stateResult 8 ust14s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14t : stateResult 8 ust14t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14u : stateResult 8 ust14u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14v : stateResult 8 ust14v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14w : stateResult 8 ust14w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14x : stateResult 8 ust14x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14y : stateResult 8 ust14y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf14z : stateResult 8 ust14z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf150 : stateResult 8 ust150 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf151 : stateResult 8 ust151 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf152 : stateResult 8 ust152 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf153 : stateResult 8 ust153 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf154 : stateResult 8 ust154 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc13u : List SearchState := [ust13v,ust13w,ust13x,ust13y,ust13z,ust140,ust141,ust142,ust143,ust144,ust145,ust146,ust147,ust148,ust149,ust14a,ust14b,ust14c,ust14d,ust14e,ust14f,ust14g,ust14h,ust14i,ust14j,ust14k,ust14l,ust14m,ust14n,ust14o,ust14p,ust14q,ust14r,ust14s,ust14t,ust14u,ust14v,ust14w,ust14x,ust14y,ust14z,ust150,ust151,ust152,ust153,ust154]
theorem uhf13u : stateResult 9 ust13u = false := by
  apply coverResult (k := 6) (states := uhc13u)
  · change uhc13u.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc13u, List.all_cons, List.all_nil, uhf13v, uhf13w, uhf13x, uhf13y, uhf13z, uhf140, uhf141, uhf142, uhf143, uhf144, uhf145, uhf146, uhf147, uhf148, uhf149, uhf14a, uhf14b, uhf14c, uhf14d, uhf14e, uhf14f, uhf14g, uhf14h, uhf14i, uhf14j, uhf14k, uhf14l, uhf14m, uhf14n, uhf14o, uhf14p, uhf14q, uhf14r, uhf14s, uhf14t, uhf14u, uhf14v, uhf14w, uhf14x, uhf14y, uhf14z, uhf150, uhf151, uhf152, uhf153, uhf154, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf156 : stateResult 8 ust156 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf157 : stateResult 8 ust157 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf158 : stateResult 8 ust158 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf159 : stateResult 8 ust159 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15a : stateResult 8 ust15a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15b : stateResult 8 ust15b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15c : stateResult 8 ust15c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15d : stateResult 8 ust15d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15e : stateResult 8 ust15e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15f : stateResult 8 ust15f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15g : stateResult 8 ust15g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15h : stateResult 8 ust15h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15i : stateResult 8 ust15i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15j : stateResult 8 ust15j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15k : stateResult 8 ust15k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15l : stateResult 8 ust15l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15m : stateResult 8 ust15m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15n : stateResult 8 ust15n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15o : stateResult 8 ust15o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15p : stateResult 8 ust15p = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15q : stateResult 8 ust15q = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15r : stateResult 8 ust15r = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15s : stateResult 8 ust15s = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15t : stateResult 8 ust15t = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15u : stateResult 8 ust15u = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15v : stateResult 8 ust15v = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15w : stateResult 8 ust15w = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15x : stateResult 8 ust15x = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15y : stateResult 8 ust15y = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf15z : stateResult 8 ust15z = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf160 : stateResult 8 ust160 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf161 : stateResult 8 ust161 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf162 : stateResult 8 ust162 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf163 : stateResult 8 ust163 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf164 : stateResult 8 ust164 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf165 : stateResult 8 ust165 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf166 : stateResult 8 ust166 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf167 : stateResult 8 ust167 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf168 : stateResult 8 ust168 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf169 : stateResult 8 ust169 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16a : stateResult 8 ust16a = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16b : stateResult 8 ust16b = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16c : stateResult 8 ust16c = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16d : stateResult 8 ust16d = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16e : stateResult 8 ust16e = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16f : stateResult 8 ust16f = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16g : stateResult 8 ust16g = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16h : stateResult 8 ust16h = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16i : stateResult 8 ust16i = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16j : stateResult 8 ust16j = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16k : stateResult 8 ust16k = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16l : stateResult 8 ust16l = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16m : stateResult 8 ust16m = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16n : stateResult 8 ust16n = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem uhf16o : stateResult 8 ust16o = false := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
def uhc155 : List SearchState := [ust156,ust157,ust158,ust159,ust15a,ust15b,ust15c,ust15d,ust15e,ust111,ust15f,ust15g,ust15h,ust15i,ust15j,ust15k,ust15l,ust15m,ust15n,ust15o,ust15p,ust15q,ust15r,ust15s,ust15t,ust15u,ust15v,ust15w,ust15x,ust15y,ust15z,ust160,ust161,ust162,ust163,ust164,ust165,ust166,ust167,ust168,ust169,ust16a,ust16b,ust16c,ust16d,ust16e,ust16f,ust16g,ust16h,ust16i,ust16j,ust16k,ust16l,ust16m,ust16n,ust16o]
theorem uhf155 : stateResult 9 ust155 = false := by
  apply coverResult (k := 6) (states := uhc155)
  · change uhc155.all (fun c => !(stateResult 8 c)) = true
    simp only [uhc155, List.all_cons, List.all_nil, uhf156, uhf157, uhf158, uhf159, uhf15a, uhf15b, uhf15c, uhf15d, uhf15e, uhf111, uhf15f, uhf15g, uhf15h, uhf15i, uhf15j, uhf15k, uhf15l, uhf15m, uhf15n, uhf15o, uhf15p, uhf15q, uhf15r, uhf15s, uhf15t, uhf15u, uhf15v, uhf15w, uhf15x, uhf15y, uhf15z, uhf160, uhf161, uhf162, uhf163, uhf164, uhf165, uhf166, uhf167, uhf168, uhf169, uhf16a, uhf16b, uhf16c, uhf16d, uhf16e, uhf16f, uhf16g, uhf16h, uhf16i, uhf16j, uhf16k, uhf16l, uhf16m, uhf16n, uhf16o, Bool.not_false, Bool.and_self]
  · decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf0 : tab0.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf1 : tab1.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf2 : tab2.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf3 : tab3.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf4 : tab4.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust0 && true) = true
  simp [uhf0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf5 : tab5.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf6 : tab6.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf7 : tab7.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 usty && true) = true
  simp [uhfy]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf8 : tab8.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf9 : tab9.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf10 : tab10.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf11 : tab11.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust1d && true) = true
  simp [uhf1d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf12 : tab12.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf13 : tab13.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust2l && true) = true
  simp [uhf2l]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf14 : tab14.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf15 : tab15.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf16 : tab16.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf17 : tab17.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf18 : tab18.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust3v && true) = true
  simp [uhf3v]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf19 : tab19.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf20 : tab20.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust4c && true) = true
  simp [uhf4c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf21 : tab21.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf22 : tab22.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf23 : tab23.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust58 && true) = true
  simp [uhf58]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf24 : tab24.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust7d && true) = true
  simp [uhf7d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf25 : tab25.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust8k && true) = true
  simp [uhf8k]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf26 : tab26.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf27 : tab27.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust9v && true) = true
  simp [uhf9v]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf28 : tab28.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf29 : tab29.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustb5 && true) = true
  simp [uhfb5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf30 : tab30.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf31 : tab31.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustcf && true) = true
  simp [uhfcf]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf32 : tab32.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf33 : tab33.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustdh && true) = true
  simp [uhfdh]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf34 : tab34.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf35 : tab35.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustep && true) = true
  simp [uhfep]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf36 : tab36.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf37 : tab37.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustfz && true) = true
  simp [uhffz]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf38 : tab38.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf39 : tab39.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf40 : tab40.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustkp && true) = true
  simp [uhfkp]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf41 : tab41.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustpm && true) = true
  simp [uhfpm]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf42 : tab42.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 usts7 && true) = true
  simp [uhfs7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf43 : tab43.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf44 : tab44.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustto && true) = true
  simp [uhfto]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf45 : tab45.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf46 : tab46.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustuu && true) = true
  simp [uhfuu]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf47 : tab47.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf48 : tab48.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf49 : tab49.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustw0 && true) = true
  simp [uhfw0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf50 : tab50.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ustzm && true) = true
  simp [uhfzm]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf51 : tab51.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust10o && true) = true
  simp [uhf10o]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf52 : tab52.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf53 : tab53.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf54 : tab54.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust11r && true) = true
  simp [uhf11r]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf55 : tab55.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust13u && true) = true
  simp [uhf13u]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf56 : tab56.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf57 : tab57.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf58 : tab58.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf59 : tab59.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf60 : tab60.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf61 : tab61.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf62 : tab62.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf63 : tab63.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf64 : tab64.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  change (!stateResult 9 ust155 && true) = true
  simp [uhf155]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf65 : tab65.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem leaf_all : table.all (fun c => !(optimized 9 c.1 c.2.1 c.2.2)) = true := by
  simp only [table, List.all_append, leaf0, leaf1, leaf2, leaf3, leaf4, leaf5, leaf6, leaf7, leaf8, leaf9, leaf10, leaf11, leaf12, leaf13, leaf14, leaf15, leaf16, leaf17, leaf18, leaf19, leaf20, leaf21, leaf22, leaf23, leaf24, leaf25, leaf26, leaf27, leaf28, leaf29, leaf30, leaf31, leaf32, leaf33, leaf34, leaf35, leaf36, leaf37, leaf38, leaf39, leaf40, leaf41, leaf42, leaf43, leaf44, leaf45, leaf46, leaf47, leaf48, leaf49, leaf50, leaf51, leaf52, leaf53, leaf54, leaf55, leaf56, leaf57, leaf58, leaf59, leaf60, leaf61, leaf62, leaf63, leaf64, leaf65, Bool.and_self]

def optT (e last : ℕ) (ws : List W) : Bool := if (e, last, ws) ∈ table then false else optimized 9 e last ws

theorem optT_eq : optT = optimized 9 := by
  funext e last ws
  unfold optT
  split_ifs with h
  · have hc := List.all_eq_true.mp leaf_all _ h
    dsimp only at hc
    revert hc
    cases optimized 9 e last ws <;> simp
  · rfl

def optRoot (e last : ℕ) (ws : List W) : Bool :=
  scoreGuard e ws && (ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatch e last optT a b r))

theorem optRoot_eq : optRoot = optimized 10 := by
  funext e last ws
  simp only [optRoot, optT_eq, optimized]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem all_front : inputs.sublists.all
    (fun l => decide (11 < l.length) || (cuts l != -1) || !(optRoot (11 - l.length) 0 l)) = true := by
  decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨gs, hlen, hord, S, hsub, hl⟩ := normalize_build BitVec.toNat (get_build C hm hr)
  have hlenk : gs.length ≤ 10 := Nat.le_trans hlen hs
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := chain_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcuts : cuts l = -1 := cuts_full (hlS ▸ hl)
  have hsearch := optimized_complete 10 l (11 - l.length) 0 gs hnd hlenk (by omega) hord (hlS ▸ hl)
  rw [← optRoot_eq] at hsearch
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (11 < l.length) = false := by simp; omega
  have h5 : (cuts l != -1) = false := by simp [hcuts]
  rw [h4, h5, hsearch] at hrow
  exact Bool.noConfusion hrow


theorem main : ¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 4 => (14285 : ℕ).testBit (4 * u.val + v.val)) 10 := by
  rintro ⟨C, hm, hs, hr⟩
  exact no_small C hm hs hr
end KnownLower

namespace Minor

namespace Erase
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def readRef (w : List Bool) : Option Nat → Bool
  | none => false
  | some i => w.getD i false

private def reduce : GateOp → List (Option Nat) → Sum (Option Nat) Gate
  | .and, [] => .inr ⟨.and, []⟩
  | .and, [some x] => .inl (some x)
  | .and, [some x, some y] => .inr ⟨.and, [x,y]⟩
  | .or, [some x, some y] => .inr ⟨.or, [x,y]⟩
  | .or, [some x] | .or, [some x, none] | .or, [none, some x] => .inl (some x)
  | _, _ => .inl none

private theorem reduce_spec (op : GateOp) (r : List (Option Nat)) (w : List Bool)
    (kind : op = .and ∨ op = .or) (small : r.length ≤ 2) :
    match reduce op r with
    | .inl a => readRef w a = op.eval (r.map (readRef w)) ∧ ∀ i, a = some i → some i ∈ r
    | .inr g => g.op = op ∧ g.inputs.length ≤ 2 ∧ (∀ i ∈ g.inputs, some i ∈ r) ∧
        none ∉ r ∧ g.op.eval (g.inputs.map (fun i => w.getD i false)) = op.eval (r.map (readRef w)) := by
  rcases kind with rfl|rfl <;>
    rcases r with _|⟨a,_|⟨b,_|⟨c,tail⟩⟩⟩
  all_goals simp only [List.length_cons,List.length_nil] at small
  all_goals try omega
  all_goals try cases a
  all_goals try cases b
  all_goals simp [reduce, readRef, GateOp.eval, or_comm]

private def State := List Gate × List (Option Nat)

private def step (m : Nat) (s : State) (g : Gate) : State :=
  let r := g.inputs.map (fun i => s.2.getD i none)
  match reduce g.op r with
  | .inl a => (s.1, s.2 ++ [a])
  | .inr h => (s.1 ++ [h], s.2 ++ [some (m + s.1.length)])

private def init (n m : Nat) : State :=
  ([], (List.range n).map some ++ [none] ++ (List.range m).map (fun i => some (n+i)))

private def run (s : List Gate) (xs : List Bool) : List Bool := (Circuit.mk s 0).wires xs

private theorem run_snoc (s : List Gate) (g : Gate) (xs : List Bool) :
    run (s ++ [g]) xs = run s xs ++ [g.op.eval (g.inputs.map (fun i => (run s xs).getD i false))] := by
  simp [run, Circuit.wires, List.foldl_append]

private theorem run_length (s : List Gate) (xs : List Bool) : (run s xs).length=xs.length+s.length := by
  induction s using List.reverseRecOn with
  | nil => simp [run, Circuit.wires]
  | append_singleton s g ih => simp [run_snoc, ih, Nat.add_assoc]

private theorem getD_map_ref (r : List (Option Nat)) (w : List Bool) (i : Nat) :
    (r.map (readRef w)).getD i false = readRef w (r.getD i none) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r[i]? <;> rfl

private theorem read_before_append (w : List Bool) (b : Bool) (a : Option Nat)
    (below : ∀ i, a=some i → i<w.length) : readRef (w++[b]) a=readRef w a := by
  cases a with
  | none => rfl
  | some i =>
    simp only [readRef, List.getD_eq_getElem?_getD, List.getElem?_append_left (below i rfl)]

private def WireBound (m : Nat) (s : State) : Prop :=
  ∀ a ∈ s.2, ∀ i, a = some i → i < m+s.1.length

private def GateBound (s : State) : Prop :=
  ∀ g∈s.1, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2

private theorem bound_input (m : Nat) (s : State) (bound : WireBound m s)
    (j i : Nat) (same : s.2.getD j none = some i) : i < m + s.1.length := by
  have below : j < s.2.length := by
    by_contra not
    rw [List.getD_eq_default _ _ (by omega)] at same
    cases same
  exact bound _ (by simpa only [List.getD_eq_getElem _ _ below] using List.getElem_mem (l:=s.2) below) i same

private theorem step_spec (m : Nat) (s : State) (g : Gate) (xs : List Bool) (hx : xs.length=m)
    (bounded : WireBound m s) (normal : GateBound s) (kind : g.op=.and ∨ g.op=.or) (small : g.inputs.length≤2) :
    WireBound m (step m s g) ∧ GateBound (step m s g) ∧
    s.1.length ≤ (step m s g).1.length ∧ (step m s g).1.length ≤ s.1.length + 1 ∧
    (none ∈ g.inputs.map (fun i=>s.2.getD i none) → (step m s g).1.length=s.1.length) ∧
    (step m s g).2.map (readRef (run (step m s g).1 xs)) =
      (s.2.map (readRef (run s.1 xs))) ++
        [g.op.eval (g.inputs.map (fun i => (s.2.map (readRef (run s.1 xs))).getD i false))] := by
  let r := g.inputs.map (fun i=>s.2.getD i none)
  let w := run s.1 xs
  have spec := reduce_spec g.op r w kind (by simpa [r] using small)
  have rhs : g.op.eval (g.inputs.map (fun i => (s.2.map (readRef w)).getD i false)) =
      g.op.eval (r.map (readRef w)) := by
    simp only [r, List.map_map, Function.comp_def, getD_map_ref]
  have rBelow (i : Nat) (mem : some i ∈ r) : i < m + s.1.length := by
    obtain ⟨j,_,same⟩ := List.mem_map.mp mem
    exact bound_input m s bounded j i same
  cases h : reduce g.op r with
  | inl a =>
    change reduce g.op r = .inl a at h
    rw [h] at spec
    change (readRef w a = g.op.eval (r.map (readRef w))) ∧ (∀ i,a=some i → some i∈r) at spec
    have byStep : step m s g=(s.1,s.2++[a]) := by unfold step; change (match reduce g.op r with | .inl a => _ | .inr k => _) = _; rw [h]
    rw [byStep]
    refine ⟨?_,normal,le_rfl,Nat.le_succ _,fun _=>rfl,?_⟩
    · intro b bm i same
      rcases List.mem_append.mp bm with old|new
      · exact bounded b old i same
      · have ba : b=a := by simpa using new
        exact rBelow i (spec.2 i (ba.symm ▸ same))
    · simp only [List.map_append,List.map_cons,List.map_nil]
      rw [rhs, spec.1]
  | inr k =>
    rw [h] at spec
    change k.op=g.op ∧ k.inputs.length≤2 ∧ (∀ i∈k.inputs,some i∈r) ∧ none∉r ∧
      k.op.eval (k.inputs.map (fun i=>w.getD i false))=g.op.eval (r.map (readRef w)) at spec
    have byStep : step m s g=(s.1++[k],s.2++[some (m+s.1.length)]) := by unfold step; change (match reduce g.op r with | .inl a => _ | .inr k => _) = _; rw [h]
    rw [byStep]
    simp only [List.length_append,List.length_singleton]
    refine ⟨?_,?_,by omega,by omega,fun mem=>False.elim (spec.2.2.2.1 mem),?_⟩
    · intro a am i same
      change i < m + (s.1++[k]).length
      simp only [List.length_append,List.length_singleton]
      rcases List.mem_append.mp am with old|new
      · have lt := bounded a old i same
        omega
      · simp at new
        rw [new] at same
        injection same with eq
        omega
    · intro l lm
      rcases List.mem_append.mp lm with old|new
      · exact normal l old
      · have lk : l=k := by simpa using new
        exact lk.symm ▸ ⟨spec.1.symm ▸ kind,spec.2.1⟩
    · let b := k.op.eval (k.inputs.map (fun i=>w.getD i false))
      have len : w.length=m+s.1.length := by simp [w, run_length, hx]
      have newW : run (s.1++[k]) xs = w++[b] := run_snoc s.1 k xs
      rw [newW]
      simp only [List.map_append,List.map_cons,List.map_nil]
      have older : s.2.map (readRef (w++[b])) = s.2.map (readRef w) := by
        apply List.map_congr_left
        intro a am
        exact read_before_append w b a (fun i ai=>by rw [len]; exact bounded a am i ai)
      have last : readRef (w++[b]) (some (m+s.1.length)) = b := by
        rw [readRef, ←len, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp
      rw [older,last,rhs]
      exact congrArg (fun t => s.2.map (readRef w) ++ [t]) spec.2.2.2.2

private theorem step_ref_prefix (m : Nat) (s : State) (g : Gate) :
    s.2 <+: (step m s g).2 := by
  cases h : reduce g.op (g.inputs.map (fun i=>s.2.getD i none)) <;>
    simp only [step,h] <;> exact List.prefix_append _ _

private theorem ref_prefix_getD {r t : List (Option Nat)} (hpre : r <+: t) (p : Nat)
    (hp : p < r.length) : t.getD p none = r.getD p none := by
  obtain ⟨suffix,rfl⟩ := hpre
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hp]

private def oldStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i=>w.getD i false))]

private theorem process_spec (m p : Nat) (gs : List Gate) (s : State) (xs : List Bool)
    (hx : xs.length=m) (bounded : WireBound m s) (normal : GateBound s)
    (primary : p < s.2.length) (missing : s.2.getD p none=none)
    (legal : ∀g∈gs, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2) :
    let t := gs.foldl (step m) s
    WireBound m t ∧ GateBound t ∧ t.1.length ≤ s.1.length+gs.length ∧
      ((∃g∈gs,p∈g.inputs) → t.1.length+1 ≤ s.1.length+gs.length) ∧
      t.2.map (readRef (run t.1 xs)) = gs.foldl oldStep (s.2.map (readRef (run s.1 xs))) := by
  induction gs generalizing s with
  | nil => simp [bounded,normal]
  | cons g gs ih =>
    have head := legal g (by simp)
    obtain ⟨bnd,norm,_,size,drop,sem⟩ := step_spec m s g xs hx bounded normal head.1 head.2
    let u := step m s g
    have hpre : s.2 <+: u.2 := step_ref_prefix m s g
    have prime : p < u.2.length := lt_of_lt_of_le primary hpre.length_le
    have miss' : u.2.getD p none=none := (ref_prefix_getD hpre p primary).trans missing
    obtain ⟨finB,finN,cap,saved,finalSem⟩ := ih u bnd norm prime miss'
      (fun g' gm=>legal g' (List.mem_cons_of_mem _ gm))
    let t := gs.foldl (step m) u
    change WireBound m t ∧ GateBound t ∧ t.1.length ≤ s.1.length+(g::gs).length ∧
      ((∃g'∈g::gs,p∈g'.inputs) → t.1.length+1 ≤ s.1.length+(g::gs).length) ∧ _
    change t.1.length ≤ u.1.length+gs.length at cap
    change u.1.length ≤ s.1.length+1 at size
    refine ⟨finB,finN,by simp only [List.length_cons];omega,?_,?_⟩
    · rintro ⟨v,vm,use⟩
      simp only [List.length_cons]
      rcases List.mem_cons.mp vm with rfl|tail
      · have erased : u.1.length=s.1.length := drop (List.mem_map.mpr ⟨p,use,missing⟩)
        omega
      · have cut : t.1.length+1 ≤ u.1.length+gs.length := saved ⟨v,tail,use⟩
        omega
    · change t.2.map (readRef (run t.1 xs)) = gs.foldl oldStep (oldStep _ g)
      rw [finalSem,show u.2.map (readRef (run u.1 xs))=oldStep (s.2.map (readRef (run s.1 xs))) g from sem]

private theorem init_bounds (n m : Nat) : WireBound (n+m) (init n m) := by
  intro a am i eq
  change a ∈ ((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i)) at am
  rcases List.mem_append.mp am with prev|right
  · rcases List.mem_append.mp prev with left|middle
    · obtain ⟨j,jm,js⟩ := List.mem_map.mp left
      have hj := List.mem_range.mp jm
      have e : j=i := Option.some.inj (js.trans eq)
      change i < n+m+0
      omega
    · have emp : a=none := List.mem_singleton.mp middle
      rw [emp] at eq
      cases eq
  · obtain ⟨j,jm,js⟩ := List.mem_map.mp right
    have hj := List.mem_range.mp jm
    have e : n+j=i := Option.some.inj (js.trans eq)
    change i < n+m+0
    omega

private theorem init_getD_none (n m : Nat) : (init n m).2.getD n none=none := by
  unfold init
  change (((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i))).getD n none=none
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
  simp

private theorem init_sem (n m : Nat) (xs : List Bool) (hx : xs.length=n+m) :
    (init n m).2.map (readRef (run (init n m).1 xs)) = xs.take n ++ [false] ++ xs.drop n := by
  have left : (List.range n).map (fun i=>xs.getD i false)=xs.take n := by
    apply List.ext_getElem
    · simp [List.length_take, hx]
    · intro i il ir
      rw [List.getElem_map,List.getElem_range,List.getElem_take]
      exact List.getD_eq_getElem _ _ (by simp at il; omega)
  have right : (List.range m).map (fun i=>xs.getD (n+i) false)=xs.drop n := by
    apply List.ext_getElem
    · simp [hx]
    · intro i il ir
      rw [List.getElem_map,List.getElem_range,List.getElem_drop]
      have hi : i < m := by simpa using il
      rw [List.getD_eq_getElem _ _ (by omega)]
  change (((List.range n).map some ++ [none]) ++ (List.range m).map (fun i=>some (n+i))).map
    (readRef xs) = _
  simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,readRef,left,right]

private theorem inserted_agree (n m : Nat) (xs : List Bool) (hx : xs.length=n+m) :
    ∀ i, i≠n → (xs.take n++[true]++xs.drop n).getD i false =
      (xs.take n++[false]++xs.drop n).getD i false := by
  intro i different
  have takeLen : (xs.take n).length=n := by simp [List.length_take,hx]
  simp only [List.getD_eq_getElem?_getD]
  by_cases lt : i<n
  · have pre : i<(xs.take n).length := by omega
    rw [List.getElem?_append_left (by simp [takeLen]; omega),List.getElem?_append_left pre,
      List.getElem?_append_left (by simp [takeLen]; omega),List.getElem?_append_left pre]
  · have ge : n + 1 ≤ i := by omega
    rw [List.getElem?_append_right (by simpa [takeLen]),List.getElem?_append_right (by simpa [takeLen])]
    simp [takeLen]

private theorem append_agree (p : Nat) (w v : List Bool) (size : w.length=v.length)
    (agree : ∀ i,i≠p → w.getD i false=v.getD i false) (bit : Bool) :
    ∀ i,i≠p → (w++[bit]).getD i false=(v++[bit]).getD i false := by
  intro i different
  by_cases left : i<w.length
  · have right : i<v.length := by omega
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left left,List.getElem?_append_left right] using
      agree i different
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),size]

private theorem unread_fold (p : Nat) (gs : List Gate) (w v : List Bool)
    (size : w.length=v.length) (agree : ∀ i,i≠p → w.getD i false=v.getD i false)
    (unread : ∀ g∈gs, p∉g.inputs) :
    ∀ i,i≠p → (gs.foldl oldStep w).getD i false=(gs.foldl oldStep v).getD i false := by
  induction gs generalizing w v with
  | nil => exact agree
  | cons g tail ih =>
    have same : g.inputs.map (fun i=>w.getD i false)=g.inputs.map (fun i=>v.getD i false) := by
      apply List.map_congr_left
      intro i im
      exact agree i (fun ip=>unread g (by simp) (ip ▸ im))
    have oldSize : (oldStep w g).length=(oldStep v g).length := by simp [oldStep,size]
    have oldAgree : ∀ i,i≠p → (oldStep w g).getD i false=(oldStep v g).getD i false := by
      unfold oldStep
      rw [same]
      exact append_agree p w v size agree _
    exact ih (oldStep w g) (oldStep v g) oldSize oldAgree
      (fun g' gm=>unread g' (List.mem_cons_of_mem _ gm))

theorem remove_last_row (n m : Nat) (C : Circuit) (mono : Monotone2 C) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ C.size ∧
      (∀ xs : List Bool, xs.length=n+m → D.eval xs=C.eval (xs.take n++[false]++xs.drop n)) ∧
      (D.size+1≤C.size ∨
        (∀ xs : List Bool, xs.length=n+m →
          C.eval (xs.take n++[true]++xs.drop n)=C.eval (xs.take n++[false]++xs.drop n)) ∨ C.output=n) := by
  classical
  let t := C.gates.foldl (step (n+m)) (init n m)
  let r := t.2.getD C.output none
  let D : Circuit := ⟨t.1,r.getD (n+m+t.1.length)⟩
  have pInit : n < (init n m).2.length := by simp [init]
  have gInit : GateBound (init n m) := by simp [GateBound,init]
  have good (xs : List Bool) (hx : xs.length=n+m) :=
    process_spec (n+m) n C.gates (init n m) xs hx (init_bounds n m) gInit pInit (init_getD_none n m) mono
  obtain ⟨_,normal,cap,saving,_⟩ := good (List.replicate (n+m) false) (by simp)
  change t.1.length ≤ (init n m).1.length + C.gates.length at cap
  change (∃g∈C.gates,n∈g.inputs) → t.1.length + 1 ≤ (init n m).1.length + C.gates.length at saving
  refine ⟨D,normal,by simpa only [D,Circuit.size,init,Prod.fst,List.length_nil,Nat.zero_add] using cap,?_,?_⟩
  · intro xs hx
    have mapped : t.2.map (readRef (run t.1 xs))=C.wires (xs.take n++[false]++xs.drop n) := by
      have sem := (good xs hx).2.2.2.2
      rw [init_sem n m xs hx] at sem
      exact sem
    have eq : readRef (run t.1 xs) r = C.eval (xs.take n++[false]++xs.drop n) := by
      unfold Circuit.eval
      rw [←mapped,getD_map_ref]
    rw [←eq]
    change (run t.1 xs).getD (r.getD (n+m+t.1.length)) false=readRef (run t.1 xs) r
    cases h : r with
    | none =>
      exact List.getD_eq_default _ _ (by simp [run_length,hx])
    | some i => rfl
  · by_cases read : ∃g∈C.gates,n∈g.inputs
    · exact .inl (by simpa only [D,Circuit.size,init,Prod.fst,List.length_nil,Nat.zero_add] using saving read)
    right
    by_cases out : C.output=n
    · exact .inr out
    left
    intro xs hx
    exact unread_fold n C.gates (xs.take n++[true]++xs.drop n) (xs.take n++[false]++xs.drop n)
      (by simp) (inserted_agree n m xs hx) (fun g gm readInput=>read ⟨g,gm,readInput⟩) C.output out

end Erase
namespace Pos
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem fold_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, gs.foldl step w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (step w g)
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    rw [List.foldl_cons, ht]; simp [step]

theorem fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl step w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := fold_prefix gs w
  rw [ht]; simp [hl]

theorem fold_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (gs.foldl step w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := fold_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem wires_input (C : Circuit) (x : List Bool) (i : ℕ) (h : i < x.length) :
    (C.wires x).getD i false = x.getD i false := fold_getD_lt _ _ _ h
def LeL (a b : List Bool) : Prop := ∀ i, a.getD i false = true → b.getD i false = true

theorem eval_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

theorem fold_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → LeL a b →
      LeL (gs.foldl step a) (gs.foldl step b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hl]
    · intro i hi
      unfold step at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact eval_mono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi; simp at hi

theorem wires_mono (C : Circuit) (hC : IsMonotoneCircuit C) (a b : List Bool)
    (hl : a.length = b.length) (h : LeL a b) : LeL (C.wires a) (C.wires b) :=
  fold_mono C.gates hC a b hl h
end Pos
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def insertBit (p : Nat) (b : Bool) (x : List Bool) := x.take p ++ [b] ++ x.drop p
def eraseBit (p : Nat) (x : List Bool) := x.take p ++ x.drop (p+1)

def Distinguishes {r c : Nat} (A : Fin r → Fin c → Bool) (p q : Nat) : Prop :=
  (∃ i : Fin r, ∃ j : Fin c, ∃ i' : Fin r, ∃ j' : Fin c,
    let x := eraseBit p (oneEach i j)
    A i j = true ∧ A i' j' = false ∧ x.length = p+q ∧
    insertBit p true x = oneEach i j ∧
    ∀ z : Fin (r+c), (insertBit p false x).getD z.val false = true →
      (oneEach i' j').getD z.val false = true) ∧
  ∃ i : Fin r, ∃ j : Fin c, A i j ≠ (oneEach i j).getD p false

theorem delete {r c r' c' : Nat} (A : Fin r → Fin c → Bool) (B : Fin r' → Fin c' → Bool)
    (p q : Nat) (dims : r+c = p+q+1) (minorDims : r'+c' = p+q)
    (R : Fin r' → Fin r) (K : Fin c' → Fin c)
    (layout : ∀ i j, insertBit p false (oneEach i j) = oneEach (R i) (K j))
    (table : ∀ i j, B i j = A (R i) (K j)) (essential : Distinguishes A p q)
    (C : Circuit) (hm : Monotone2 C) (hr : Represents A C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents B D ∧ D.size + 1 ≤ C.size := by
  obtain ⟨D, hmD, _, sem, alt⟩ := Erase.remove_last_row p q C hm
  refine ⟨D, hmD, ?_, ?_⟩
  · intro i j
    rw [sem _ (by simpa [oneEach] using minorDims)]
    change C.eval (insertBit p false (oneEach i j)) = B i j
    rw [layout, hr, table]
  · rcases alt with saves | independent | out
    · exact saves
    · obtain ⟨i, j, i', j', positive, negative, xlen, pos, order⟩ := essential.1
      let x := eraseBit p (oneEach i j)
      let off := insertBit p false x
      have flip := independent x xlen
      change C.eval (insertBit p true x) = C.eval off at flip
      rw [pos, hr, positive] at flip
      have offLen : off.length = r+c := by
        have hx : x.length = p+q := xlen
        simp [off, insertBit, List.length_take, hx]
        omega
      have horder : Pos.LeL off (oneEach i' j') := by
        intro z hz
        by_cases h : z < r+c
        · exact order ⟨z,h⟩ hz
        · rw [List.getD_eq_default _ _ (by omega : off.length ≤ z)] at hz
          contradiction
      have hcm : IsMonotoneCircuit C := by
        intro g hg
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hm g hg).1
      have htrue : C.eval (oneEach i' j') = true :=
        Pos.wires_mono C hcm off (oneEach i' j') (by simp [offLen,oneEach]) horder C.output flip.symm
      rw [hr, negative] at htrue
      contradiction
    · obtain ⟨i,j,hbad⟩ := essential.2
      have hlen : p < (oneEach i j).length := by simp [oneEach]; omega
      have e := Pos.wires_input C (oneEach i j) p hlen
      have e' : C.eval (oneEach i j) = (oneEach i j).getD p false := by
        simpa only [Circuit.eval,out] using e
      exact False.elim (hbad ((hr i j).symm.trans e'))

end Minor

namespace Perm
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private theorem getD_snoc_eq {α : Type} (l : List α) (s d : α) : (l ++ [s]).getD l.length d = s := by simp
def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]
end Perm

namespace Transfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def A (i : Fin 4) (j : Fin 4) := Nat.testBit 51171 (4*i.val+j.val)
def B (i : Fin 4) (j : Fin 4) := Nat.testBit 14285 (4*i.val+j.val)
private def oldRow (i : Fin 4) : Fin 4 := (#[1,3,2,0] : Array (Fin 4))[i.val]!
private def oldCol (j : Fin 4) : Fin 4 := (#[1,0,2,3] : Array (Fin 4))[j.val]!
private def pi (v : Fin 8) : Fin 8 := (#[3,0,2,1,5,4,6,7] : Array (Fin 8))[v.val]!
private def line (i : Fin 4) (j : Fin 4) (v : Fin 8) := (oneEach i j).getD v.val false
private theorem cells : ∀ i j, A (oldRow i) (oldCol j) = B i j := by decide +kernel
private theorem freshInputs : ∀ i j, List.ofFn (line i j) = oneEach i j := by decide +kernel
private theorem oldInputs : ∀ i j, List.ofFn ((line i j) ∘ pi) = oneEach (oldRow i) (oldCol j) := by decide +kernel
theorem lower (C : Circuit) (hm : Monotone2 C) (hr : Represents A C) : 11 ≤ C.size := by
  let D := Perm.relabel 8 8 pi C
  have hmD : Monotone2 D := by
    intro g hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    exact ⟨(hm g0 hg0).1, by simpa [Perm.relGate] using (hm g0 hg0).2⟩
  have hrD : Represents B D := by
    intro i j
    have sim := (Perm.rel_fold 8 8 pi C.gates _ _ (Perm.rel_init 8 8 pi (line i j))).2.2 C.output
    change D.eval (List.ofFn (line i j)) = C.eval (List.ofFn ((line i j) ∘ pi)) at sim
    rw [freshInputs,oldInputs,hr,cells] at sim
    exact sim
  have sz : D.size = C.size := by simp [D,Perm.relabel,Circuit.size]
  by_contra! h
  exact KnownLower.main ⟨D,hmD,by omega,hrD⟩
end Transfer

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def M0 (i : Fin 6) (j : Fin 6) := Nat.testBit 13402806179 (6*i.val+j.val)
def M1 (i : Fin 6) (j : Fin 5) := Nat.testBit 434874307 (5*i.val+j.val)
def M2 (i : Fin 6) (j : Fin 4) := Nat.testBit 13531619 (4*i.val+j.val)
def M3 (i : Fin 5) (j : Fin 4) := Nat.testBit 817635 (4*i.val+j.val)
abbrev M4 := Transfer.A

private theorem step0 (C : Circuit) (hm : Monotone2 C) (hr : Represents M0 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M1 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M0 M1 11 0 rfl rfl id ((5 : Fin 6).succAbove)
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨0, 5, 0, 2, by decide +kernel⟩, ⟨0, 0, by decide +kernel⟩⟩

private theorem step1 (C : Circuit) (hm : Monotone2 C) (hr : Represents M1 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M2 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M1 M2 10 0 rfl rfl id ((4 : Fin 5).succAbove)
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨1, 4, 1, 0, by decide +kernel⟩, ⟨0, 0, by decide +kernel⟩⟩

private theorem step2 (C : Circuit) (hm : Monotone2 C) (hr : Represents M2 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M3 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M2 M3 4 5 rfl rfl ((4 : Fin 6).succAbove) id
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨4, 1, 2, 1, by decide +kernel⟩, ⟨0, 0, by decide +kernel⟩⟩

private theorem step3 (C : Circuit) (hm : Monotone2 C) (hr : Represents M3 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M4 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M3 M4 2 6 rfl rfl ((2 : Fin 5).succAbove) id
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨2, 0, 1, 0, by decide +kernel⟩, ⟨0, 0, by decide +kernel⟩⟩

theorem lower (C : Circuit) (hm : Monotone2 C) (hr : Represents M0 C) : 15 ≤ C.size := by
  obtain ⟨D1,m1,r1,h1⟩ := step0 C hm hr
  obtain ⟨D2,m2,r2,h2⟩ := step1 D1 m1 r1
  obtain ⟨D3,m3,r3,h3⟩ := step2 D2 m2 r2
  obtain ⟨D4,m4,r4,h4⟩ := step3 D3 m3 r3
  have h := Transfer.lower D4 m4 r4
  omega

private def matrixCircuit : Circuit :=
  ⟨[⟨.or, [1, 4]⟩,
    ⟨.or, [3, 9]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [15, 18]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [8, 10]⟩,
    ⟨.or, [20, 21]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.and, [22, 23]⟩,
    ⟨.or, [24, 25]⟩], 26⟩
theorem upper : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 15 ∧ Represents M0 C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 15 at hj
    interval_cases j <;> decide

end PEqualNP.Outside.V_meta_124431__k15_aux

theorem PEqualNP.Outside.V_meta_124431__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13402806179 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13402806179 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124431__k15_aux.upper, fun C hm _ hr => PEqualNP.Outside.V_meta_124431__k15_aux.lower C hm hr⟩
