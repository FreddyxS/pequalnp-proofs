import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124279__k15_aux

namespace KnownLower

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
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
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 62
def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 31 := x.setWidth 31 &&& ~~~((x >>> 31).setWidth 31)
def cuts (ws : List W) : BitVec 31 := ws.foldr (fun w v => sep w ||| v) 0
def target : W := (0 : BitVec 31) ++ (-1 : BitVec 31)

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 31) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (31 + i.val) = false

theorem ops_differs (i : Fin 31) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl
  · simp only [BitVec.getLsbD_and, Bool.and_eq_true, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨ha, hb⟩, hf⟩ := hd
    rcases hf with hf | hf
    · exact .inl ⟨ha, hf⟩
    · exact .inr ⟨hb, hf⟩
  · simp only [BitVec.getLsbD_or, Bool.or_eq_true, Bool.or_eq_false_iff] at hd
    obtain ⟨ht, hfa, hfb⟩ := hd
    rcases ht with ht | ht
    · exact .inl ⟨ht, hfa⟩
    · exact .inr ⟨ht, hfb⟩

theorem sep_spec (a : W) (i : Fin 31) : (sep a).getLsbD i.val = true ↔ differs i a := by
  have hi : i.val < 31 := i.isLt
  simp [sep, differs, hi, Nat.add_comm]

theorem cuts_spec (ws : List W) (i : Fin 31) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

theorem cuts_full {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst hg; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 31)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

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

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

noncomputable section Fast

def M31 : ℕ := 0x7fffffff
def P31 : ℕ := 0x80000000

def nsep (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P31) (Nat.sub M31 (Nat.mod (Nat.shiftRight x 31) P31))

def ncuts (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M31) (fun _ _ _ => false) t) ws

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w

def revK (xs : List ℕ) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc))
    xs acc

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)

def orB (x y : Bool) : Bool := Bool.rec y true x

def one0 (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  Bool.rec false
    (frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
      insK w2 r (fun c => call next c)))))
    (Nat.beq (Nat.lor (nsep w) base) M31)

def pair0 (next : List ℕ → Bool) (a b _sa _sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (one0 next base pre mid post (Nat.land a b))
    (one0 next base pre mid post (Nat.lor a b))

def oneG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    Bool :=
  frc w (fun w2 => revK mid post (fun m => revK pre m (fun r =>
    orB (Bool.rec false (insK w2 r (fun c => call next c))
      (Nat.beq (Nat.lor (nsep w2) base) M31))
    (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sa) M31))
    (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
      (Nat.beq (Nat.lor (Nat.lor (nsep w2) base) sb) M31))
      (Bool.rec false
        (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
        (Nat.ble 2 extra)))))))

def pairG (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (oneG next extra a b sa sb base pre mid post (Nat.land a b))
    (oneG next extra a b sa sb base pre mid post (Nat.lor a b))

def innerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a sa : ℕ)
    (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep b))) true
        (P a b sa (nsep b) (Nat.lor (Nat.lor preCut midCut) (ncuts post)) pre mid post))
    rest mid midCut

def outerAux (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (ws pre : List ℕ)
    (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep a))) true
        (innerAux P a (nsep a) pre preCut rest [] 0))
    ws pre preCut

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (outerAux (pairG next (Nat.sub (Nat.succ (Nat.succ k1)) (len ws))) ws [] 0)
      (outerAux (pair0 next) ws [] 0) (Nat.beq (len ws) (Nat.succ (Nat.succ k1))))
    true (nisGoal ws)

def nopt (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool) (fun ws => nisGoal ws)
    (fun k1 ih ws => stepF k1 ih ws) k ws

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep x)) 0

def baseOf (pre mid post : List ℕ) : ℕ := Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post)

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ :=
  [Nat.land a b, Nat.lor a b]

abbrev Split := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List Split
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List Split
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kids0 (base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if Nat.beq (Nat.lor (nsep w) base) M31 = true then [ins w r] else []

def kidsG (extra a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  (if Nat.beq (Nat.lor (nsep w) base) M31 = true then [ins w r] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M31 = true then [ins w (ins a r)] else []) ++
  ((if Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M31 = true then [ins w (ins b r)] else []) ++
   (if Nat.ble 2 extra = true then [ins w (ins a (ins b r))] else [])))

def kidsPair0 (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap (kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsPairG (extra : ℕ) (t : Split) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsG extra t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
      (rOf t.1 t.2.2.1 t.2.2.2.2))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  if Nat.beq (len ws) (Nat.succ (Nat.succ k1)) = true then (outerS ws []).flatMap kidsPair0
  else (outerS ws []).flatMap (kidsPairG (Nat.sub (Nat.succ (Nat.succ k1)) (len ws)))

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by
  cases w <;> rfl

theorem revK_eq (xs : List ℕ) : ∀ (acc : List ℕ) (k : List ℕ → Bool),
    revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro acc k; rfl
  | cons x xs ih =>
    intro acc k
    have e : revK (x :: xs) acc k = revK xs (x :: acc) k := rfl
    rw [e, ih]
    simp

theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k : List ℕ → Bool, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : insK w (x :: xs) k =
        Bool.rec (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) := rfl
    rw [e, brec, ih]
    by_cases h : Nat.ble w x = true <;> simp [ins, h]

theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call
  cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem one0_eq (next : List ℕ → Bool) (base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    one0 next base pre mid post w = (kids0 base (rOf pre mid post) w).any next := by
  unfold one0 kids0 rOf
  rw [brec]
  generalize Nat.beq (Nat.lor (nsep w) base) M31 = c
  cases c <;> simp [frc_eq, revK_eq, insK_eq, call_eq]

theorem oneG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ)
    (w : ℕ) :
    oneG next extra a b sa sb base pre mid post w =
      (kidsG extra a b sa sb base (rOf pre mid post) w).any next := by
  unfold oneG kidsG rOf
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec, List.any_append]
  generalize Nat.beq (Nat.lor (nsep w) base) M31 = c1
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M31 = c2
  generalize Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M31 = c3
  generalize Nat.ble 2 extra = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem pair0_eq (next : List ℕ → Bool) (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pair0 next a b sa sb base pre mid post =
      ((opsN a b).flatMap (kids0 base (rOf pre mid post))).any next := by
  unfold pair0 opsN
  simp only [orB_eq, one0_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

theorem pairG_eq (next : List ℕ → Bool) (extra a b sa sb base : ℕ) (pre mid post : List ℕ) :
    pairG next extra a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsG extra a b sa sb base (rOf pre mid post))).any next := by
  unfold pairG opsN
  simp only [orB_eq, oneG_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : Split) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep t.2.1) (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (a : ℕ)
    (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux P a (nsep a) pre (cutR pre) rest mid (cutR mid) =
      (innerS pre a rest mid).any (HP P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux P a (nsep a) pre (cutR pre) (b :: post) mid (cutR mid) =
        Bool.rec (innerAux P a (nsep a) pre (cutR pre) post (b :: mid)
            (Nat.lor (cutR mid) (nsep b)))
          true (P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
            pre mid post) := rfl
    have c : Nat.lor (cutR mid) (nsep b) = cutR (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOf]
    cases P a b (nsep a) (nsep b) (Nat.lor (Nat.lor (cutR pre) (cutR mid)) (ncuts post))
      pre mid post <;> simp

theorem outerAux_eq (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux P ws pre (cutR pre) = (outerS ws pre).any (HP P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux P (a :: rest) pre (cutR pre) =
        Bool.rec (outerAux P rest (a :: pre) (Nat.lor (cutR pre) (nsep a))) true
          (innerAux P a (nsep a) pre (cutR pre) rest [] 0) := rfl
    have c : Nat.lor (cutR pre) (nsep a) = cutR (a :: pre) := rfl
    have z : (0 : ℕ) = cutR [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP P) <;> simp

theorem HP_pair0 (next : List ℕ → Bool) :
    HP (pair0 next) = fun t => (kidsPair0 t).any next := by
  funext t
  simp only [HP, pair0_eq, kidsPair0]

theorem HP_pairG (next : List ℕ → Bool) (extra : ℕ) :
    HP (pairG next extra) = fun t => (kidsPairG extra t).any next := by
  funext t
  simp only [HP, pairG_eq, kidsPairG]

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = (nisGoal ws || (kidsL k1 ws).any next) := by
  have z : (0 : ℕ) = cutR [] := rfl
  unfold stepF kidsL
  rw [brec, brec, z, outerAux_eq, outerAux_eq, HP_pair0, HP_pairG]
  cases nisGoal ws
  · cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;> simp [List.any_flatMap]
  · simp

theorem nopt_zero (ws : List ℕ) : nopt 0 ws = nisGoal ws := rfl

theorem nopt_succ (k : ℕ) (ws : List ℕ) :
    nopt (k + 1) ws = (nisGoal ws || (kidsL k ws).any (nopt k)) := by
  rw [← stepF_eq]
  rfl

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOne31 : (-1 : BitVec 31).toNat = M31 := by decide

theorem nsep_toNat (w : W) : nsep w.toNat = (sep w).toNat := by
  simp only [nsep, sep, BitVec.toNat_and, BitVec.toNat_not, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight]
  rfl

theorem ncuts_cons (w : ℕ) (ws : List ℕ) : ncuts (w :: ws) = Nat.lor (nsep w) (ncuts ws) := rfl

theorem cuts_cons (a : W) (l : List W) : cuts (a :: l) = sep a ||| cuts l := rfl

theorem ncuts_map (l : List W) : ncuts (l.map BitVec.toNat) = (cuts l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cuts_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (l1 l2 : List ℕ) : ncuts (l1 ++ l2) = Nat.lor (ncuts l1) (ncuts l2) := by
  induction l1 with
  | nil =>
    have e : ncuts ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (l : List ℕ) : cutR l = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR (a :: l) = Nat.lor (cutR l) (nsep a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (l : List ℕ) : ncuts l.reverse = ncuts l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts [a] = nsep a ||| 0 := rfl
    have e2 : ncuts (a :: l) = nsep a ||| ncuts l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts l ||| (nsep a ||| 0)) = (nsep a ||| ncuts l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOf_map (xs ys zs : List W) :
    baseOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cuts (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOf
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem opsN_map (a b : W) : opsN a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [opsN, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or]
  rfl

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]
    rfl

def insW (w : W) : List W → List W
  | [] => [w]
  | x :: xs => if Nat.ble w.toNat x.toNat = true then w :: x :: xs else x :: insW w xs

theorem insW_map (w : W) (l : List W) :
    (insW w l).map BitVec.toNat = ins w.toNat (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insW, ins, List.map_cons]
    split_ifs
    · rfl
    · rw [List.map_cons, ih]

theorem insW_perm (w : W) (l : List W) : (insW w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insW]
    split_ifs
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem mem_innerS (pre : List ℕ) (a b : ℕ) (zs : List ℕ) : ∀ ys mid : List ℕ,
    (pre, a, ys.reverse ++ mid, b, zs) ∈ innerS pre a (ys ++ b :: zs) mid := by
  intro ys
  induction ys with
  | nil => intro mid; simp [innerS]
  | cons y ys ih =>
    intro mid
    simp only [List.cons_append, innerS, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (y :: mid))

theorem mem_outerS (a b : ℕ) (ys zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, ys.reverse, b, zs) ∈ outerS (xs ++ a :: (ys ++ b :: zs)) pre := by
  intro xs
  induction xs with
  | nil =>
    intro pre
    simp only [List.nil_append, List.reverse_nil, outerS]
    exact List.mem_append_left _ (by simpa using mem_innerS pre a b zs ys [])
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, outerS, List.reverse_cons, List.append_assoc]
    exact List.mem_append_right _ (ih (x :: pre))

theorem split_two {α : Type} {a b : α} {l : List α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    (∃ xs ys zs, l = xs ++ a :: (ys ++ b :: zs)) ∨ (∃ xs ys zs, l = xs ++ b :: (ys ++ a :: zs)) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨s1, s2, rfl⟩ := List.append_of_mem h
    exact .inr ⟨s1, s2, t, by simp⟩
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h.symm hne
    · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem h
      exact .inl ⟨s, t1, t2, rfl⟩

theorem nisGoal_goal {g : W} (hg : g = target) : nisGoal [g.toNat] = true := by
  subst hg
  decide +kernel

theorem mem_kids0 {base w : ℕ} {r : List ℕ} (h : Nat.beq (Nat.lor (nsep w) base) M31 = true) :
    ins w r ∈ kids0 base r w := by
  unfold kids0
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG1 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (nsep w) base) M31 = true) :
    ins w r ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_left _ ?_
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG2 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sa) M31 = true) :
    ins w (ins a r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG3 {extra a b sa sb base w : ℕ} {r : List ℕ}
    (h : Nat.beq (Nat.lor (Nat.lor (nsep w) base) sb) M31 = true) :
    ins w (ins b r) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsG4 {extra a b sa sb base w : ℕ} {r : List ℕ} (h : Nat.ble 2 extra = true) :
    ins w (ins a (ins b r)) ∈ kidsG extra a b sa sb base r w := by
  unfold kidsG
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
  exact List.mem_singleton.mpr rfl

theorem mem_kidsL {k : ℕ} {wsN : List ℕ} {t : Split} {w : ℕ} {c : List ℕ}
    (ht : t ∈ outerS wsN []) (hw : w ∈ opsN t.2.1 t.2.2.2.1)
    (h0 : Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kids0 (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w)
    (hG : ¬ Nat.beq (len wsN) (Nat.succ (Nat.succ k)) = true →
      c ∈ kidsG (Nat.sub (Nat.succ (Nat.succ k)) (len wsN)) t.2.1 t.2.2.2.1 (nsep t.2.1)
        (nsep t.2.2.2.1) (baseOf t.1 t.2.2.1 t.2.2.2.2) (rOf t.1 t.2.2.1 t.2.2.2.2) w) :
    c ∈ kidsL k wsN := by
  unfold kidsL
  split_ifs with hd
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, h0 hd⟩⟩
  · exact List.mem_flatMap.mpr ⟨t, ht, List.mem_flatMap.mpr ⟨w, hw, hG hd⟩⟩

theorem guard1 {z : W} {r : List W} (h : cuts (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep z.toNat) (cuts r).toNat) M31 = true := by
  rw [cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOne31] at e
  exact beq_of_eq e

theorem guard2 {z a : W} {r : List W} (h : cuts (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep z.toNat) (cuts r).toNat) (nsep a.toNat)) M31 = true := by
  rw [cuts_cons, cuts_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOne31] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep z.toNat ||| (cuts r).toNat ||| nsep a.toNat) =
    (nsep z.toNat ||| (nsep a.toNat ||| (cuts r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cuts r).toNat]

theorem child_of_split {g : W} (hg : g = target) {k : ℕ} {ws xs ys zs : List W}
    {a b z : W} {needed : Finset W} (hn : ws.Nodup)
    (hsplit : ws = xs ++ a :: (ys ++ b :: zs)) (hz : z ∈ basicOps a b) (hout : z ∉ ws.toFinset)
    (hs : ws.toFinset = insert a (insert b needed))
    (tail : live basicOps g k (insert z needed)) :
    ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hs
  have hznew : z ∉ kept := by
    intro hu
    apply hout
    rw [hs]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : live basicOps g k (z :: kept).toFinset := by
    simpa [hfin] using tail
  have hc := live_card hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
  have hcut := cuts_full hg hl2
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]
    simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := by
    rw [opsN_map]
    exact List.mem_map_of_mem (List.mem_toFinset.mp hz)
  have hr : rOf (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse
      (zs.map BitVec.toNat) = (xs ++ (ys ++ zs)).map BitVec.toNat := by
    simp [rOf]
  have hbase := baseOf_map xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by
    rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) :
      cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_, ?_⟩
    · rw [hp.length_eq, List.length_cons]
      exact hc
    · have e : cW.toFinset = (z :: kept).toFinset := List.toFinset_eq_of_perm _ _ hp
      rw [e]
      exact hl2
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2.1,
      (live_of _ (insW_perm _ _)).2.2, ?_⟩
    rw [insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro _
      simp only [hr, hbase]
      exact mem_kids0 (guard1 hcut)
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG1 (guard1 hcut)
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG2 (guard2 hcut)
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map]
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      simp only [List.length_cons] at hc
      omega
    · intro _
      simp only [hr, hbase]
      exact mem_kidsG3 (guard2 hcut)
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2.1, (live_of _ hp).2.2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    simp only [List.length_cons] at hc
    refine mem_kidsL ht hzN ?_ ?_
    · intro hd
      exfalso
      rw [hlenN] at hd
      have := Nat.eq_of_beq_eq_true hd
      omega
    · intro _
      simp only [hr]
      refine mem_kidsG4 ?_
      rw [hlenN]
      apply Nat.ble_eq_true_of_le
      change 2 ≤ k + 2 - ws.length
      omega

theorem child_exists {g : W} (hg : g = target) {k : ℕ} {ws : List W}
    (hn : ws.Nodup) (hl : live basicOps g (k + 1) ws.toFinset) :
    ws = [g] ∨ ∃ cW : List W, cW.Nodup ∧ cW.length ≤ k + 1 ∧ live basicOps g k cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsL k (ws.map BitVec.toNat) := by
  rcases first_live hl with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact .inl (singleton_list hn done)
  · right
    rcases split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab with
      ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
    · exact child_of_split hg hn e hz hout hs tail
    · exact child_of_split hg hn e (ops_swap a b ▸ hz) hout
        (by rw [hs, Finset.insert_comm]) tail

theorem nopt_complete {g : W} (hg : g = target) : ∀ (k : ℕ) (ws : List W),
    ws.Nodup → live basicOps g k ws.toFinset → nopt k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro ws hn h
    have e := singleton_list hn h
    rw [e]
    exact nisGoal_goal hg
  | succ k ih =>
    intro ws hn hl
    rw [nopt_succ]
    rcases child_exists hg hn hl with e | ⟨cW, hcn, _, hcl, hmem⟩
    · rw [e]
      have := nisGoal_goal hg
      simp only [List.map_cons, List.map_nil, this, Bool.true_or]
    · have := ih cW hcn hcl
      rw [Bool.or_eq_true]
      exact .inr (List.any_eq_true.mpr ⟨_, hmem, this⟩)

def rootsN (n : ℕ) (insN : List ℕ) : List (List ℕ) :=
  insN.sublists.filter (fun ws => Nat.ble ws.length (n + 1) && Nat.beq (ncuts ws) M31)

def allKids (m : ℕ) (insN : List ℕ) : List (List ℕ) := (rootsN (m + 1) insN).flatMap (kidsL m)

def isort (l : List ℕ) : List ℕ := l.foldr ins []

def sortK (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [])
    (fun x _ ih k => ih (fun s => frc x (fun x2 => insK x2 s k))) l k

theorem sortK_eq (l : List ℕ) : ∀ k : List ℕ → Bool, sortK l k = k (isort l) := by
  induction l with
  | nil => intro k; rfl
  | cons x xs ih =>
    intro k
    have e : sortK (x :: xs) k = sortK xs (fun s => frc x (fun x2 => insK x2 s k)) := rfl
    rw [e, ih, frc_eq, insK_eq]
    rfl

def isortW (l : List W) : List W := l.foldr insW []

theorem isortW_map (l : List W) :
    (isortW l).map BitVec.toNat = isort (l.map BitVec.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e1 : isortW (x :: xs) = insW x (isortW xs) := rfl
    have e2 : isort (x.toNat :: xs.map BitVec.toNat) =
        ins x.toNat (isort (xs.map BitVec.toNat)) := rfl
    rw [List.map_cons, e1, e2, insW_map, ih]

theorem isortW_perm (l : List W) : (isortW l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (insW_perm x (isortW xs)).trans (ih.cons x)

def dead (m : ℕ) (c : List ℕ) : Bool := sortK c (fun c2 => Bool.rec true false (nopt m c2))

theorem dead_eq (m : ℕ) (c : List ℕ) : dead m c = !nopt m (isort c) := by
  unfold dead
  rw [sortK_eq, brec]
  cases nopt m (isort c) <;> rfl

theorem refute (m : ℕ) (inputs : List W) (hnd : inputs.Nodup)
    (h0 : (rootsN (m + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKids m (inputs.map BitVec.toNat)).all (dead m) = true) :
    ∀ t, t = target → build basicOps t (m + 1) inputs.toFinset → False := by
  intro g hg hb
  classical
  obtain ⟨s, hs, hl⟩ := compress hb
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd2 : ws.Nodup := hnd.filter _
  have hl2 : live basicOps g (m + 1) ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl2
  rw [List.toFinset_card_of_nodup hnd2] at sz
  have hroot : ws.map BitVec.toNat ∈ rootsN (m + 1) (inputs.map BitVec.toNat) := by
    unfold rootsN
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr ((List.filter_sublist).map _), ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply Nat.ble_eq_true_of_le
      rw [List.length_map]
      exact sz
    · rw [ncuts_map, cuts_full hg hl2, negOne31]
      exact Nat.beq_refl _
  rcases child_exists hg hnd2 hl2 with e | ⟨cW, hcn, _, hcl, hmem⟩
  · have h1 := List.all_eq_true.mp h0 _ hroot
    rw [e] at h1
    have h2 := nisGoal_goal hg
    simp only [List.map_cons, List.map_nil, h2] at h1
    exact absurd h1 (by decide)
  · have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem⟩)
    have hp := isortW_perm cW
    have e : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hp
    have run := nopt_complete hg m (isortW cW) (hp.nodup_iff.mpr hcn) (e ▸ hcl)
    rw [isortW_map] at run
    rw [dead_eq, run] at hd
    exact absurd hd (by decide)

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]
    exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]
  rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj
  exact all_chunk p l i n h1 h2

end Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 62 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem or_all (x : W) : x ||| BitVec.allOnes 62 = BitVec.allOnes 62 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.or_true]

theorem all_or (x : W) : BitVec.allOnes 62 ||| x = BitVec.allOnes 62 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_or, BitVec.getElem_allOnes, Bool.true_or]

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]
    exact .inl (.inl rfl)
  · rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]
    exact .inl (.inl rfl)
  · rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst h
    rw [BitVec.and_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]
    exact .inl hy
  · rw [all_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]
    exact .inl (.inr (.inr ha))
  · rw [or_all]
    exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst h
    rw [BitVec.or_self]
    exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self _ _))⟩

def bit (k : Fin 62) (z : W) : Bool := z[k.val]

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 62) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem bit_zero (k : Fin 62) : (0 : W)[k.val] = false := by
  change (0#62)[k.val] = false
  simp

theorem bit_ones (k : Fin 62) : (BitVec.allOnes 62)[k.val] = true := by
  rw [BitVec.getElem_allOnes]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (BitVec.allOnes 62)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 62) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;>
    simp only [step, List.map_cons, List.map_nil, read_bit, List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons, List.foldr_nil, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, List.map_cons, List.map_nil, id_eq, Bool.and_true,
      Bool.or_false, bit, BitVec.getElem_and, BitVec.getElem_or, bit_zero k, bit_ones k]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl | rfl <;> simp only [action, List.map_nil, List.map_cons,
    List.foldr_nil, List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& BitVec.allOnes 62 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k target) :
    build basicOps target gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | mem
    · exact False.elim ((by decide : target ≠ 0) zero)
    · exact False.elim ((by decide : target ≠ BitVec.allOnes 62) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false =
        bit k target := by
      intro k
      simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    change build basicOps target (gs.length + 1) av
    rcases gate_reach w av hw g (hg g (by simp)) with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a, ha, b, hb, ne, new, op,
        cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

def inputs : List W := [0x204092a00000ff, 0x40b0414007f00, 0x99020483f8000, 0x3fd2244903c00000, 0x204092d3c18300, 0x84204012c060c03, 0x12940b0c0038001c, 0x2509b060000070e0]

def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 1, 2, 1, 0, 2, 0, 3, 0, 1, 3, 0, 2, 3, 0, 1, 1, 3, 1, 2, 3, 0, 2, 2, 3, 1, 2, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3]

def cellV : List ℕ := [1, 1, 2, 2, 2, 3, 3, 3, 0, 0, 1, 1, 3, 3, 3, 0, 0, 1, 1, 2, 2, 2, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 2, 2, 0, 3, 3, 0, 2, 2, 1, 2, 3, 3, 0, 3, 3, 1, 2, 3, 2, 0, 1, 2, 3, 2, 3, 1, 2, 3]

def uOf (k : Fin 62) : Fin 4 := Fin.ofNat 4 (cellU.getD k.val 0)

def vOf (k : Fin 62) : Fin 4 := Fin.ofNat 4 (cellV.getD k.val 0)

def graph (u : Fin 4) (v : Fin 4) : Bool := (6078 : ℕ).testBit (4 * u.val + v.val)

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 62,
    inputs.map (bit k) = PEqualNP.Represents.oneEach (uOf k) (vOf k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 62, graph (uOf k) (vOf k) = bit k target := by
  decide +kernel

theorem no_rep (s : ℕ) (impossible : build basicOps target s inputs.toFinset → False) :
    ¬ PEqualNP.Represents.RepSizeAtMost graph s := by
  rintro ⟨C, hmono, hsize, hrep⟩
  have hg : ∀ g ∈ C.gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa using hop, hlen⟩
  have he : ∀ k : Fin 62,
      (C.gates.foldl step (inputs.map (bit k))).getD C.output false = bit k target := by
    intro k
    have h := hrep (uOf k) (vOf k)
    rw [← sample_inputs k, sample_target k] at h
    exact h
  have run := compile C.gates C.output hg inputs inputs.toFinset
    (fun u hu => .inr (.inr (List.mem_toFinset.mpr hu))) he
  have lift : ∀ {a b : ℕ}, a ≤ b → build basicOps target a inputs.toFinset →
      build basicOps target b inputs.toFinset := by
    intro a b h hr
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible (lift hsize run)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem roots_ok :
    (rootsN (9 + 1) (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by
  decide +kernel

def word0 : Nat := 0x0

def word1 : Nat := 0x40b0414007f00

def word2 : Nat := 0x99020483f8000

def word3 : Nat := 0x204092a00000ff

def word4 : Nat := 0x3fd2244903c00000

def word5 : Nat := 0x204092d3c18300

def word6 : Nat := 0x84204012c060c03

def word7 : Nat := 0x12940b0c0038001c

def word8 : Nat := 0x2509b060000070e0

def word9 : Nat := 0x244b96b4007fff

def word10 : Nat := 0x29d0b2e83f80ff

def word11 : Nat := 0x3ff264dba3c000ff

def word12 : Nat := 0x20409280000000

def word13 : Nat := 0x204092f3c183ff

def word14 : Nat := 0x20000003

def word15 : Nat := 0x8624493ac060cff

def word16 : Nat := 0x1c

def word17 : Nat := 0x12b44b9ea03800ff

def word18 : Nat := 0xe0

def word19 : Nat := 0x2529f0f2a00070ff

def word20 : Nat := 0xd9b245c3fff00

def word21 : Nat := 0x3fd62f4d17c07f00

def word22 : Nat := 0x10000300

def word23 : Nat := 0x244b96d7c1ff00

def word24 : Nat := 0x4000c00

def word25 : Nat := 0x8460f053c067f03

def word26 : Nat := 0x40b0400000000

def word27 : Nat := 0x12940b0c14387f1c

def word28 : Nat := 0x7000

def word29 : Nat := 0x250dbb6414007fe0

def word30 : Nat := 0x3fdbb4694bff8000

def word31 : Nat := 0x40018000

def word32 : Nat := 0x29d0b2dbff8300

def word33 : Nat := 0x8060000

def word34 : Nat := 0x84b94216c3f8c03

def word35 : Nat := 0x380000

def word36 : Nat := 0x129d9b2c483f801c

def word37 : Nat := 0x9902000000000

def word38 : Nat := 0x2509b060483ff0e0

def word39 : Nat := 0x3c00000

def word40 : Nat := 0x3ff264dbd3c18300

def word41 : Nat := 0x842040100000000

def word42 : Nat := 0x3fd224492fc60c03

def word43 : Nat := 0x1290000800000000

def word44 : Nat := 0x3fd62f4d03f8001c

def word45 : Nat := 0x2500204000000000

def word46 : Nat := 0x3fdbb46903c070e0

def word47 : Nat := 0x8624493ffc78f03

def word48 : Nat := 0x12b44b9ed3f9831c

def word49 : Nat := 0x2529f0f2d3c1f3e0

def word50 : Nat := 0x1ad60f0d2c3e0c1f

def word51 : Nat := 0x2d4bb4612c067ce3

def word52 : Nat := 0x379dbb6c003870fc

def child0 : List Nat := [word0, word1, word2, word3, word4, word5, word6, word7, word8]

def child1 : List Nat := [word1, word2, word3, word9, word4, word5, word6, word7, word8]

def child2 : List Nat := [word0, word1, word2, word3, word4, word5, word6, word7, word8]

def child3 : List Nat := [word1, word2, word3, word10, word4, word5, word6, word7, word8]

def child4 : List Nat := [word0, word1, word2, word3, word5, word6, word7, word8, word4]

def child5 : List Nat := [word1, word2, word3, word5, word6, word7, word8, word4, word11]

def child6 : List Nat := [word1, word2, word12, word3, word5, word4, word6, word7, word8]

def child7 : List Nat := [word1, word2, word13, word4, word6, word7, word8]

def child8 : List Nat := [word1, word2, word3, word13, word4, word6, word7, word8]

def child9 : List Nat := [word1, word2, word5, word13, word4, word6, word7, word8]

def child10 : List Nat := [word1, word2, word3, word5, word13, word4, word6, word7, word8]

def child11 : List Nat := [word14, word1, word2, word3, word6, word4, word5, word7, word8]

def child12 : List Nat := [word1, word2, word3, word6, word15, word4, word5, word7, word8]

def child13 : List Nat := [word16, word1, word2, word3, word7, word4, word5, word6, word8]

def child14 : List Nat := [word1, word2, word3, word7, word17, word4, word5, word6, word8]

def child15 : List Nat := [word18, word1, word2, word3, word8, word4, word5, word6, word7]

def child16 : List Nat := [word1, word2, word3, word8, word19, word4, word5, word6, word7]

def child17 : List Nat := [word0, word1, word2, word3, word4, word5, word6, word7, word8]

def child18 : List Nat := [word1, word2, word20, word3, word4, word5, word6, word7, word8]

def child19 : List Nat := [word0, word1, word3, word2, word5, word6, word7, word8, word4]

def child20 : List Nat := [word1, word3, word2, word5, word6, word7, word8, word21]

def child21 : List Nat := [word1, word3, word2, word5, word6, word7, word8, word4, word21]

def child22 : List Nat := [word22, word1, word3, word2, word5, word4, word6, word7, word8]

def child23 : List Nat := [word1, word3, word2, word5, word23, word4, word6, word7, word8]

def child24 : List Nat := [word24, word1, word3, word2, word6, word4, word5, word7, word8]

def child25 : List Nat := [word1, word3, word2, word6, word25, word4, word5, word7, word8]

def child26 : List Nat := [word26, word1, word3, word2, word7, word4, word5, word6, word8]

def child27 : List Nat := [word3, word2, word27, word4, word5, word6, word8]

def child28 : List Nat := [word1, word3, word2, word27, word4, word5, word6, word8]

def child29 : List Nat := [word3, word2, word7, word27, word4, word5, word6, word8]

def child30 : List Nat := [word1, word3, word2, word7, word27, word4, word5, word6, word8]

def child31 : List Nat := [word28, word1, word3, word2, word8, word4, word5, word6, word7]

def child32 : List Nat := [word1, word3, word2, word8, word29, word4, word5, word6, word7]

def child33 : List Nat := [word0, word2, word3, word1, word5, word6, word7, word8, word4]

def child34 : List Nat := [word2, word3, word1, word5, word6, word7, word8, word30]

def child35 : List Nat := [word2, word3, word1, word5, word6, word7, word8, word4, word30]

def child36 : List Nat := [word31, word2, word3, word1, word5, word4, word6, word7, word8]

def child37 : List Nat := [word2, word3, word1, word5, word32, word4, word6, word7, word8]

def child38 : List Nat := [word33, word2, word3, word1, word6, word4, word5, word7, word8]

def child39 : List Nat := [word2, word3, word1, word6, word34, word4, word5, word7, word8]

def child40 : List Nat := [word35, word2, word3, word1, word7, word4, word5, word6, word8]

def child41 : List Nat := [word2, word3, word1, word7, word36, word4, word5, word6, word8]

def child42 : List Nat := [word37, word2, word3, word1, word8, word4, word5, word6, word7]

def child43 : List Nat := [word3, word1, word38, word4, word5, word6, word7]

def child44 : List Nat := [word2, word3, word1, word38, word4, word5, word6, word7]

def child45 : List Nat := [word3, word1, word8, word38, word4, word5, word6, word7]

def child46 : List Nat := [word2, word3, word1, word8, word38, word4, word5, word6, word7]

def child47 : List Nat := [word39, word3, word1, word2, word5, word6, word7, word8]

def child48 : List Nat := [word39, word3, word1, word2, word5, word6, word7, word8, word4]

def child49 : List Nat := [word3, word1, word2, word5, word6, word7, word8, word4, word40]

def child50 : List Nat := [word3, word1, word2, word5, word41, word6, word7, word8, word4]

def child51 : List Nat := [word3, word1, word2, word5, word7, word8, word42]

def child52 : List Nat := [word3, word1, word2, word5, word7, word8, word4, word42]

def child53 : List Nat := [word3, word1, word2, word5, word6, word7, word8, word42]

def child54 : List Nat := [word3, word1, word2, word5, word6, word7, word8, word4, word42]

def child55 : List Nat := [word3, word1, word2, word5, word6, word43, word7, word8, word4]

def child56 : List Nat := [word3, word1, word2, word5, word6, word8, word44]

def child57 : List Nat := [word3, word1, word2, word5, word6, word8, word4, word44]

def child58 : List Nat := [word3, word1, word2, word5, word6, word7, word8, word44]

def child59 : List Nat := [word3, word1, word2, word5, word6, word7, word8, word4, word44]

def child60 : List Nat := [word3, word1, word2, word5, word6, word7, word45, word8, word4]

def child61 : List Nat := [word3, word1, word2, word5, word6, word7, word46]

def child62 : List Nat := [word3, word1, word2, word5, word6, word7, word4, word46]

def child63 : List Nat := [word3, word1, word2, word5, word6, word7, word8, word46]

def child64 : List Nat := [word3, word1, word2, word5, word6, word7, word8, word4, word46]

def child65 : List Nat := [word0, word3, word1, word2, word5, word6, word4, word7, word8]

def child66 : List Nat := [word3, word1, word2, word5, word6, word47, word4, word7, word8]

def child67 : List Nat := [word0, word3, word1, word2, word5, word7, word4, word6, word8]

def child68 : List Nat := [word3, word1, word2, word5, word7, word48, word4, word6, word8]

def child69 : List Nat := [word0, word3, word1, word2, word5, word8, word4, word6, word7]

def child70 : List Nat := [word3, word1, word2, word5, word8, word49, word4, word6, word7]

def child71 : List Nat := [word0, word3, word1, word2, word6, word7, word4, word5, word8]

def child72 : List Nat := [word3, word1, word2, word6, word50, word4, word5, word8]

def child73 : List Nat := [word3, word1, word2, word6, word7, word50, word4, word5, word8]

def child74 : List Nat := [word0, word3, word1, word2, word6, word8, word4, word5, word7]

def child75 : List Nat := [word3, word1, word2, word6, word51, word4, word5, word7]

def child76 : List Nat := [word3, word1, word2, word6, word8, word51, word4, word5, word7]

def child77 : List Nat := [word0, word3, word1, word2, word7, word8, word4, word5, word6]

def child78 : List Nat := [word3, word1, word2, word7, word8, word52, word4, word5, word6]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem firstLayout : allKids 9 (inputs.map BitVec.toNat) = [child0, child1, child2, child3, child4, child5, child6, child7, child8, child9, child10, child11, child12, child13, child14, child15, child16, child17, child18, child19, child20, child21, child22, child23, child24, child25, child26, child27, child28, child29, child30, child31, child32, child33, child34, child35, child36, child37, child38, child39, child40, child41, child42, child43, child44, child45, child46, child47, child48, child49, child50, child51, child52, child53, child54, child55, child56, child57, child58, child59, child60, child61, child62, child63, child64, child65, child66, child67, child68, child69, child70, child71, child72, child73, child74, child75, child76, child77, child78] := by decide +kernel

theorem noByIndex (k n : Nat) (ws : List Nat)
    (base : nisGoal ws = false) (length : (kidsL k ws).length = n)
    (branch : ∀ i : Fin n, nopt k ((kidsL k ws).getD i.val []) = false) :
    nopt (k+1) ws = false := by
  rw [nopt_succ,base]
  have h : ¬ (kidsL k ws).any (nopt k) = true := by
    intro ht
    obtain ⟨c,hc,yes⟩ := List.any_eq_true.mp ht
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
    let i : Fin n := ⟨j, length ▸ hj⟩
    have no := branch i
    simp [i,List.getD_eq_getElem?_getD,hj] at no
    rw [no] at yes
    contradiction
  cases v : (kidsL k ws).any (nopt k) <;> simp_all

theorem closeShared (ws : List Nat) (cs : List (List Nat)) (hc : kidsL 8 (isort ws)=cs)
    (base : nisGoal (isort ws)=false) (hm : cs.any (nopt 8)=false) : dead 9 ws=true := by
  rw [dead_eq,nopt_succ,base,hc,hm]
  rfl

def v_0 : Nat := 0x0
def v_1 : Nat := 0x40b0414007f00
def v_2 : Nat := 0x99020483f8000
def v_3 : Nat := 0x204092a00000ff
def v_4 : Nat := 0x204092d3c18300
def v_5 : Nat := 0x84204012c060c03
def v_6 : Nat := 0x12940b0c0038001c
def v_7 : Nat := 0x2509b060000070e0
def v_8 : Nat := 0x3fd2244903c00000
def v_9 : Nat := 0x12940b0c14387f1c
def v_a : Nat := 0x3fd62f4d17c07f00
def v_b : Nat := 0x2509b060483ff0e0
def v_c : Nat := 0x3fdbb4694bff8000
def v_d : Nat := 0x204092f3c183ff
def v_e : Nat := 0x3c00000
def v_f : Nat := 0x1ad60f0d2c3e0c1f
def v_g : Nat := 0x2d4bb4612c067ce3
def v_h : Nat := 0x3fd224492fc60c03
def v_i : Nat := 0x3fd62f4d03f8001c
def v_j : Nat := 0x3fdbb46903c070e0
def v_k : Nat := 0xd9b245c3fff00
def v_l : Nat := 0x244b96b4007fff
def v_m : Nat := 0x10000300
def v_n : Nat := 0x8460f053c067f03
def v_o : Nat := 0x250dbb6414007fe0
def v_p : Nat := 0x29d0b2e83f80ff
def v_q : Nat := 0x2ddbb6fc3fffff
def v_r : Nat := 0x8624493ac060cff
def v_s : Nat := 0x1c
def v_t : Nat := 0x2529f0f2a00070ff
def v_u : Nat := 0x3ff264dba3c000ff
def v_v : Nat := 0x20409290000300
def v_w : Nat := 0x244b96f7c1ffff
def v_x : Nat := 0x24000c03
def v_y : Nat := 0x8664f97bc067fff
def v_z : Nat := 0x40b040000001c
def v_10 : Nat := 0x12b44b9eb4387fff
def v_11 : Nat := 0x70e0
def v_12 : Nat := 0x252dfbf6b4007fff
def v_13 : Nat := 0x3ff66fdfb7c07fff
def v_14 : Nat := 0x40018000
def v_15 : Nat := 0x84b94216c3f8c03
def v_16 : Nat := 0x129d9b2c483f801c
def v_17 : Nat := 0x12b44b9ea03800ff
def v_18 : Nat := 0xe0
def v_19 : Nat := 0x204092c0018000
def v_1a : Nat := 0x29d0b2fbff83ff
def v_1b : Nat := 0x28060003
def v_1c : Nat := 0x86bd4b3ec3f8cff
def v_1d : Nat := 0x38001c
def v_1e : Nat := 0x12bddbbee83f80ff
def v_1f : Nat := 0x99020000000e0
def v_1g : Nat := 0x2529f0f2e83ff0ff
def v_1h : Nat := 0x3ffbf4fbebff80ff
def v_1i : Nat := 0x20409283c00000
def v_1j : Nat := 0x3ff264dbf3c183ff
def v_1k : Nat := 0x842040120000003
def v_1l : Nat := 0x3ff264dbafc60cff
def v_1m : Nat := 0x129000080000001c
def v_1n : Nat := 0x3ff66fdfa3f800ff
def v_1o : Nat := 0x25002040000000e0
def v_1p : Nat := 0x3ffbf4fba3c070ff
def v_1q : Nat := 0x244b9694007f00
def v_1r : Nat := 0x20409280000000
def v_1s : Nat := 0x29d0b2c83f8000
def v_1t : Nat := 0x8624493ac060c03
def v_1u : Nat := 0x12b44b9e8038001c
def v_1v : Nat := 0x2529f0f2800070e0
def v_1w : Nat := 0x3ff264db83c00000
def v_1x : Nat := 0x4000c00
def v_1y : Nat := 0x40b0400000000
def v_1z : Nat := 0x7000
def v_20 : Nat := 0x8060000
def v_21 : Nat := 0x380000
def v_22 : Nat := 0x9902000000000
def v_23 : Nat := 0x20000003
def v_24 : Nat := 0x8624493ffc78fff
def v_25 : Nat := 0x12b44b9ef3f983ff
def v_26 : Nat := 0x2529f0f2f3c1f3ff
def v_27 : Nat := 0x842040100000000
def v_28 : Nat := 0x379dbb6c003870fc
def v_29 : Nat := 0x1290000800000000
def v_2a : Nat := 0x2500204000000000
def v_2b : Nat := 0x244b96d7c1ff00
def v_2c : Nat := 0x29d0b2dbff8300
def v_2d : Nat := 0x8624493ffc78f03
def v_2e : Nat := 0x12b44b9ed3f9831c
def v_2f : Nat := 0x2529f0f2d3c1f3e0
def v_2g : Nat := 0x3ff264dbd3c18300
def v_2h : Nat := 0x40b0434007f03
def v_2i : Nat := 0x99020683f8003
def v_2j : Nat := 0x204092f3c18303
def v_2k : Nat := 0x12940b0c2038001f
def v_2l : Nat := 0x2509b060200070e3
def v_2m : Nat := 0x3fd2244923c00003
def v_2n : Nat := 0x1af64f9fac3e0cff
def v_2o : Nat := 0x2d6bf4f3ac067cff
def v_2p : Nat := 0x40b0414007f1c
def v_2q : Nat := 0x99020483f801c
def v_2r : Nat := 0x204092d3c1831c
def v_2s : Nat := 0x84204012c060c1f
def v_2t : Nat := 0x2509b060000070fc
def v_2u : Nat := 0x3fd2244903c0001c
def v_2v : Nat := 0x37bdfbfea03870ff
def v_2w : Nat := 0x40b0414007fe0
def v_2x : Nat := 0x99020483f80e0
def v_2y : Nat := 0x204092d3c183e0
def v_2z : Nat := 0x84204012c060ce3
def v_30 : Nat := 0x12940b0c003800fc
def v_31 : Nat := 0x3fd2244903c000e0
def v_32 : Nat := 0x50018300
def v_33 : Nat := 0x2ddbb6dfffff00
def v_34 : Nat := 0xc060c00
def v_35 : Nat := 0x84f9f257c3fff03
def v_36 : Nat := 0x40b0400380000
def v_37 : Nat := 0x129d9b2c5c3fff1c
def v_38 : Nat := 0x9902000007000
def v_39 : Nat := 0x250dbb645c3fffe0
def v_3a : Nat := 0x3fdfbf6d5fffff00
def v_3b : Nat := 0x13c00300
def v_3c : Nat := 0x3ff66fdfd7c1ff00
def v_3d : Nat := 0x842040104000c00
def v_3e : Nat := 0x3fd62f4d3fc67f03
def v_3f : Nat := 0x12940b0c00000000
def v_3g : Nat := 0x3fd62f4d17f87f1c
def v_3h : Nat := 0x2500204000007000
def v_3i : Nat := 0x3fdfbf6d17c07fe0
def v_3j : Nat := 0x99020583f8300
def v_3k : Nat := 0x204092b00003ff
def v_3l : Nat := 0x84204013c060f03
def v_3m : Nat := 0x12940b0c1038031c
def v_3n : Nat := 0x2509b060100073e0
def v_3o : Nat := 0x3fd2244913c00300
def v_3p : Nat := 0x8664f97ffc7ff03
def v_3q : Nat := 0x12b44b9ed7f9ff1c
def v_3r : Nat := 0x252dfbf6d7c1ffe0
def v_3s : Nat := 0x990204c3f8c00
def v_3t : Nat := 0x204092a4000cff
def v_3u : Nat := 0x204092d7c18f00
def v_3v : Nat := 0x12940b0c04380c1c
def v_3w : Nat := 0x2509b06004007ce0
def v_3x : Nat := 0x3fd2244907c00c00
def v_3y : Nat := 0x1ad60f0d3c3e7f1f
def v_3z : Nat := 0x2d4fbf653c067fe3
def v_40 : Nat := 0xd9b24483f8000
def v_41 : Nat := 0x244b96a00000ff
def v_42 : Nat := 0x244b96d3c18300
def v_43 : Nat := 0x8460f052c060c03
def v_44 : Nat := 0x250dbb64000070e0
def v_45 : Nat := 0x3fd62f4d03c00000
def v_46 : Nat := 0x379dbb6c14387ffc
def v_47 : Nat := 0x99020483ff000
def v_48 : Nat := 0x204092a00070ff
def v_49 : Nat := 0x204092d3c1f300
def v_4a : Nat := 0x84204012c067c03
def v_4b : Nat := 0x12940b0c0038701c
def v_4c : Nat := 0x3fd2244903c07000
def v_4d : Nat := 0x43c18000
def v_4e : Nat := 0x3ffbf4fbdbff8300
def v_4f : Nat := 0x842040108060000
def v_4g : Nat := 0x3fdbb4696fff8c03
def v_4h : Nat := 0x1290000800380000
def v_4i : Nat := 0x3fdfbf6d4bff801c
def v_4j : Nat := 0x2509b06000000000
def v_4k : Nat := 0x3fdbb4694bfff0e0
def v_4l : Nat := 0x40b045401ff00
def v_4m : Nat := 0x204092e00180ff
def v_4n : Nat := 0x84204016c078c03
def v_4o : Nat := 0x12940b0c4039801c
def v_4p : Nat := 0x2509b0604001f0e0
def v_4q : Nat := 0x3fd2244943c18000
def v_4r : Nat := 0x86bd4b3ffff8f03
def v_4s : Nat := 0x12bddbbedbff831c
def v_4t : Nat := 0x2529f0f2dbfff3e0
def v_4u : Nat := 0x40b041c067f00
def v_4v : Nat := 0x204092a80600ff
def v_4w : Nat := 0x204092dbc78300
def v_4x : Nat := 0x12940b0c083e001c
def v_4y : Nat := 0x2509b060080670e0
def v_4z : Nat := 0x3fd224490bc60000
def v_50 : Nat := 0x1adf9f2d6c3f8c1f
def v_51 : Nat := 0x2d4bb4616c3ffce3
def v_52 : Nat := 0x40b0414387f00
def v_53 : Nat := 0x204092a03800ff
def v_54 : Nat := 0x204092d3f98300
def v_55 : Nat := 0x84204012c3e0c03
def v_56 : Nat := 0x2509b060003870e0
def v_57 : Nat := 0x3fd2244903f80000
def v_58 : Nat := 0x379dbb6c483ff0fc
def v_59 : Nat := 0xd9b2414007f00
def v_5a : Nat := 0x29d0b2a00000ff
def v_5b : Nat := 0x29d0b2d3c18300
def v_5c : Nat := 0x84b94212c060c03
def v_5d : Nat := 0x129d9b2c0038001c
def v_5e : Nat := 0x3fdbb46903c00000
def v_5f : Nat := 0x40b0417c07f00
def v_5g : Nat := 0x990204bff8000
def v_5h : Nat := 0x204092a3c000ff
def v_5i : Nat := 0x84204012fc60c03
def v_5j : Nat := 0x12940b0c03f8001c
def v_5k : Nat := 0x2509b06003c070e0
def v_5l : Nat := 0x3ff264dbffc78f03
def v_5m : Nat := 0x3ff66fdfd3f9831c
def v_5n : Nat := 0x3ffbf4fbd3c1f3e0
def v_5o : Nat := 0x8460f0514007f00
def v_5p : Nat := 0x84b9421483f8000
def v_5q : Nat := 0x8624493a00000ff
def v_5r : Nat := 0x8624493d3c18300
def v_5s : Nat := 0x1ad60f0d0038001c
def v_5t : Nat := 0x2d4bb461000070e0
def v_5u : Nat := 0x3fd62f4d2ffe0c1f
def v_5v : Nat := 0x3fdbb4692fc67ce3
def v_5w : Nat := 0x12940b0c14007f00
def v_5x : Nat := 0x12999028483f8000
def v_5y : Nat := 0x12b0409aa00000ff
def v_5z : Nat := 0x12b0409ad3c18300
def v_60 : Nat := 0x1ad204092c060c03
def v_61 : Nat := 0x3799b068000070e0
def v_62 : Nat := 0x3fdfbf6d03f870fc
def v_63 : Nat := 0x25042b4414007f00
def v_64 : Nat := 0x2509b060483f8000
def v_65 : Nat := 0x252060d2a00000ff
def v_66 : Nat := 0x252060d2d3c18300
def v_67 : Nat := 0x2d4224412c060c03
def v_68 : Nat := 0x37942b4c0038001c
def v_69 : Nat := 0x14000f00
def v_6a : Nat := 0x48078000
def v_6b : Nat := 0x204092a0000003
def v_6c : Nat := 0x1af64f9fffff8f1f
def v_6d : Nat := 0x2d6bf4f3ffc7ffe3
def v_6e : Nat := 0x842040103c00000
def v_6f : Nat := 0x40b0410000300
def v_6g : Nat := 0x40398000
def v_6h : Nat := 0x2040928000001c
def v_6i : Nat := 0x37bdfbfed3f9f3fc
def v_6j : Nat := 0x1290000803c00000
def v_6k : Nat := 0x10007300
def v_6l : Nat := 0x9902040018000
def v_6m : Nat := 0x204092800000e0
def v_6n : Nat := 0x2500204003c00000
def v_6o : Nat := 0x40b0404000c00
def v_6p : Nat := 0x83e0000
def v_6q : Nat := 0x2000001f
def v_6r : Nat := 0x3fdfbf6d2c3e7cff
def v_6s : Nat := 0x1ad2040900000000
def v_6t : Nat := 0x4007c00
def v_6u : Nat := 0x9902008060000
def v_6v : Nat := 0x200000e3
def v_6w : Nat := 0x2d42244100000000
def v_6x : Nat := 0x40b0400007000
def v_6y : Nat := 0x9902000380000
def v_6z : Nat := 0xfc
def v_70 : Nat := 0x3790204800000000
def s_0 : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_0 : nopt 8 s_0 = false := by decide +kernel
def s_1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1 : nopt 8 s_1 = false := by decide +kernel
def s_2 : List Nat := [v_1,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2 : nopt 8 s_2 = false := by decide +kernel
def s_3 : List Nat := [v_1,v_2,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3 : nopt 8 s_3 = false := by decide +kernel
def s_4 : List Nat := [v_1,v_2,v_3,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4 : nopt 8 s_4 = false := by decide +kernel
def s_5 : List Nat := [v_1,v_2,v_3,v_4,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5 : nopt 8 s_5 = false := by decide +kernel
def s_6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6 : nopt 8 s_6 = false := by decide +kernel
def s_7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7 : nopt 8 s_7 = false := by decide +kernel
def s_8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8 : nopt 8 s_8 = false := by decide +kernel
def s_9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9 : nopt 8 s_9 = false := by decide +kernel
def s_a : List Nat := [v_0,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a : nopt 8 s_a = false := by 
  apply noByIndex 7 42 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_b : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b : nopt 8 s_b = false := by decide +kernel
def s_c : List Nat := [v_0,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c : nopt 8 s_c = false := by decide +kernel
def s_d : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d : nopt 8 s_d = false := by decide +kernel
def s_e : List Nat := [v_0,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e : nopt 8 s_e = false := by decide +kernel
def s_f : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f : nopt 8 s_f = false := by decide +kernel
def s_g : List Nat := [v_0,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g : nopt 8 s_g = false := by decide +kernel
def s_h : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h : nopt 8 s_h = false := by decide +kernel
def s_i : List Nat := [v_0,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i : nopt 8 s_i = false := by decide +kernel
def s_j : List Nat := [v_0,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j : nopt 8 s_j = false := by decide +kernel
def s_k : List Nat := [v_0,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k : nopt 8 s_k = false := by decide +kernel
def s_l : List Nat := [v_0,v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l : nopt 8 s_l = false := by decide +kernel
def s_m : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m : nopt 8 s_m = false := by decide +kernel
def s_n : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n : nopt 8 s_n = false := by decide +kernel
def s_o : List Nat := [v_0,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o : nopt 8 s_o = false := by decide +kernel
def s_p : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p : nopt 8 s_p = false := by decide +kernel
def s_q : List Nat := [v_0,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q : nopt 8 s_q = false := by decide +kernel
def s_r : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r : nopt 8 s_r = false := by decide +kernel
def s_s : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s : nopt 8 s_s = false := by decide +kernel
def s_t : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t : nopt 8 s_t = false := by decide +kernel
def s_u : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u : nopt 8 s_u = false := by decide +kernel
def s_v : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v : nopt 8 s_v = false := by decide +kernel
def s_w : List Nat := [v_0,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w : nopt 8 s_w = false := by decide +kernel
def s_x : List Nat := [v_2,v_k,v_3,v_4,v_l,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x : nopt 8 s_x = false := by decide +kernel
def s_y : List Nat := [v_m,v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y : nopt 8 s_y = false := by decide +kernel
def s_z : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z : nopt 8 s_z = false := by decide +kernel
def s_10 : List Nat := [v_2,v_3,v_4,v_l,v_5,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10 : nopt 8 s_10 = false := by decide +kernel
def s_11 : List Nat := [v_2,v_3,v_4,v_l,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11 : nopt 8 s_11 = false := by decide +kernel
def s_12 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12 : nopt 8 s_12 = false := by decide +kernel
def s_13 : List Nat := [v_2,v_3,v_4,v_l,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13 : nopt 8 s_13 = false := by decide +kernel
def s_14 : List Nat := [v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14 : nopt 8 s_14 = false := by decide +kernel
def s_15 : List Nat := [v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15 : nopt 8 s_15 = false := by decide +kernel
def s_16 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16 : nopt 8 s_16 = false := by decide +kernel
def s_17 : List Nat := [v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17 : nopt 8 s_17 = false := by decide +kernel
def s_18 : List Nat := [v_1,v_2,v_4,v_l,v_p,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18 : nopt 8 s_18 = false := by decide +kernel
def s_19 : List Nat := [v_1,v_2,v_3,v_4,v_q,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19 : nopt 8 s_19 = false := by decide +kernel
def s_1a : List Nat := [v_1,v_3,v_4,v_l,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a : nopt 8 s_1a = false := by decide +kernel
def s_1b : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b : nopt 8 s_1b = false := by decide +kernel
def s_1c : List Nat := [v_1,v_3,v_4,v_l,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c : nopt 8 s_1c = false := by decide +kernel
def s_1d : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d : nopt 8 s_1d = false := by decide +kernel
def s_1e : List Nat := [v_1,v_2,v_d,v_l,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e : nopt 8 s_1e = false := by decide +kernel
def s_1f : List Nat := [v_1,v_2,v_3,v_d,v_l,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f : nopt 8 s_1f = false := by decide +kernel
def s_1g : List Nat := [v_1,v_2,v_4,v_d,v_l,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g : nopt 8 s_1g = false := by decide +kernel
def s_1h : List Nat := [v_1,v_2,v_4,v_l,v_5,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h : nopt 8 s_1h = false := by decide +kernel
def s_1i : List Nat := [v_s,v_1,v_2,v_4,v_l,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i : nopt 8 s_1i = false := by decide +kernel
def s_1j : List Nat := [v_1,v_2,v_4,v_l,v_5,v_6,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1j : nopt 8 s_1j = false := by decide +kernel
def s_1k : List Nat := [v_1,v_2,v_4,v_l,v_5,v_6,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1k : nopt 8 s_1k = false := by decide +kernel
def s_1l : List Nat := [v_1,v_2,v_v,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1l : nopt 8 s_1l = false := by decide +kernel
def s_1m : List Nat := [v_1,v_2,v_3,v_4,v_w,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1m : nopt 8 s_1m = false := by decide +kernel
def s_1n : List Nat := [v_e,v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1n : nopt 8 s_1n = false := by decide +kernel
def s_1o : List Nat := [v_x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1o : nopt 8 s_1o = false := by decide +kernel
def s_1p : List Nat := [v_1,v_2,v_3,v_4,v_5,v_y,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1p : nopt 8 s_1p = false := by decide +kernel
def s_1q : List Nat := [v_z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1q : nopt 8 s_1q = false := by decide +kernel
def s_1r : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_10,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1r : nopt 8 s_1r = false := by decide +kernel
def s_1s : List Nat := [v_11,v_1,v_2,v_3,v_4,v_5,v_6,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1s : nopt 8 s_1s = false := by decide +kernel
def s_1t : List Nat := [v_11,v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1t : nopt 8 s_1t = false := by decide +kernel
def s_1u : List Nat := [v_11,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1u : nopt 8 s_1u = false := by decide +kernel
def s_1v : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_12,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1v : nopt 8 s_1v = false := by decide +kernel
def s_1w : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_13]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1w : nopt 8 s_1w = false := by decide +kernel
def s_1x : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1x : nopt 8 s_1x = false := by decide +kernel
def s_1y : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1y : nopt 8 s_1y = false := by decide +kernel
def s_1z : List Nat := [v_1,v_2,v_3,v_4,v_l,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1z : nopt 8 s_1z = false := by decide +kernel
def s_20 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_20 : nopt 8 s_20 = false := by decide +kernel
def s_21 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_21 : nopt 8 s_21 = false := by decide +kernel
def s_22 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_22 : nopt 8 s_22 = false := by decide +kernel
def s_23 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_23 : nopt 8 s_23 = false := by decide +kernel
def s_24 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_24 : nopt 8 s_24 = false := by decide +kernel
def s_25 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_25 : nopt 8 s_25 = false := by decide +kernel
def s_26 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_26 : nopt 8 s_26 = false := by decide +kernel
def s_27 : List Nat := [v_1,v_2,v_3,v_4,v_l,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_27 : nopt 8 s_27 = false := by decide +kernel
def s_28 : List Nat := [v_1,v_k,v_3,v_4,v_p,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_28 : nopt 8 s_28 = false := by decide +kernel
def s_29 : List Nat := [v_2,v_3,v_4,v_p,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_29 : nopt 8 s_29 = false := by 
  apply noByIndex 7 41 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_2a : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2a : nopt 8 s_2a = false := by decide +kernel
def s_2b : List Nat := [v_2,v_3,v_4,v_p,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2b : nopt 8 s_2b = false := by decide +kernel
def s_2c : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2c : nopt 8 s_2c = false := by decide +kernel
def s_2d : List Nat := [v_14,v_1,v_3,v_4,v_p,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2d : nopt 8 s_2d = false := by decide +kernel
def s_2e : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2e : nopt 8 s_2e = false := by decide +kernel
def s_2f : List Nat := [v_1,v_3,v_4,v_p,v_5,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2f : nopt 8 s_2f = false := by decide +kernel
def s_2g : List Nat := [v_1,v_3,v_4,v_p,v_5,v_6,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2g : nopt 8 s_2g = false := by decide +kernel
def s_2h : List Nat := [v_1,v_3,v_4,v_p,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2h : nopt 8 s_2h = false := by decide +kernel
def s_2i : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2i : nopt 8 s_2i = false := by decide +kernel
def s_2j : List Nat := [v_1,v_3,v_4,v_p,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2j : nopt 8 s_2j = false := by decide +kernel
def s_2k : List Nat := [v_1,v_3,v_4,v_p,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2k : nopt 8 s_2k = false := by decide +kernel
def s_2l : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2l : nopt 8 s_2l = false := by decide +kernel
def s_2m : List Nat := [v_1,v_3,v_4,v_p,v_5,v_6,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2m : nopt 8 s_2m = false := by decide +kernel
def s_2n : List Nat := [v_1,v_2,v_d,v_p,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2n : nopt 8 s_2n = false := by decide +kernel
def s_2o : List Nat := [v_1,v_2,v_3,v_d,v_p,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2o : nopt 8 s_2o = false := by decide +kernel
def s_2p : List Nat := [v_1,v_2,v_4,v_d,v_p,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2p : nopt 8 s_2p = false := by decide +kernel
def s_2q : List Nat := [v_1,v_2,v_4,v_p,v_5,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2q : nopt 8 s_2q = false := by decide +kernel
def s_2r : List Nat := [v_1,v_2,v_4,v_p,v_5,v_6,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2r : nopt 8 s_2r = false := by decide +kernel
def s_2s : List Nat := [v_18,v_1,v_2,v_4,v_p,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2s : nopt 8 s_2s = false := by decide +kernel
def s_2t : List Nat := [v_1,v_2,v_4,v_p,v_5,v_6,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2t : nopt 8 s_2t = false := by decide +kernel
def s_2u : List Nat := [v_1,v_2,v_3,v_19,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2u : nopt 8 s_2u = false := by decide +kernel
def s_2v : List Nat := [v_1,v_2,v_3,v_4,v_1a,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2v : nopt 8 s_2v = false := by decide +kernel
def s_2w : List Nat := [v_e,v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2w : nopt 8 s_2w = false := by decide +kernel
def s_2x : List Nat := [v_1b,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2x : nopt 8 s_2x = false := by decide +kernel
def s_2y : List Nat := [v_1,v_2,v_3,v_4,v_5,v_1c,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2y : nopt 8 s_2y = false := by decide +kernel
def s_2z : List Nat := [v_1d,v_1,v_2,v_3,v_4,v_5,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_2z : nopt 8 s_2z = false := by decide +kernel
def s_30 : List Nat := [v_1d,v_1,v_2,v_3,v_4,v_p,v_5,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_30 : nopt 8 s_30 = false := by decide +kernel
def s_31 : List Nat := [v_1d,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_31 : nopt 8 s_31 = false := by decide +kernel
def s_32 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_1e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_32 : nopt 8 s_32 = false := by decide +kernel
def s_33 : List Nat := [v_1,v_1f,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_33 : nopt 8 s_33 = false := by decide +kernel
def s_34 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_1g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_34 : nopt 8 s_34 = false := by decide +kernel
def s_35 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_1h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_35 : nopt 8 s_35 = false := by decide +kernel
def s_36 : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_36 : nopt 8 s_36 = false := by decide +kernel
def s_37 : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_37 : nopt 8 s_37 = false := by decide +kernel
def s_38 : List Nat := [v_1,v_2,v_3,v_4,v_p,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_38 : nopt 8 s_38 = false := by decide +kernel
def s_39 : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_39 : nopt 8 s_39 = false := by decide +kernel
def s_3a : List Nat := [v_1,v_2,v_3,v_4,v_p,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3a : nopt 8 s_3a = false := by decide +kernel
def s_3b : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3b : nopt 8 s_3b = false := by decide +kernel
def s_3c : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3c : nopt 8 s_3c = false := by decide +kernel
def s_3d : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3d : nopt 8 s_3d = false := by decide +kernel
def s_3e : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3e : nopt 8 s_3e = false := by decide +kernel
def s_3f : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3f : nopt 8 s_3f = false := by decide +kernel
def s_3g : List Nat := [v_1,v_2,v_3,v_4,v_p,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3g : nopt 8 s_3g = false := by decide +kernel
def s_3h : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3h : nopt 8 s_3h = false := by 
  apply noByIndex 7 33 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_3i : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3i : nopt 8 s_3i = false := by decide +kernel
def s_3j : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3j : nopt 8 s_3j = false := by decide +kernel
def s_3k : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3k : nopt 8 s_3k = false := by decide +kernel
def s_3l : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3l : nopt 8 s_3l = false := by decide +kernel
def s_3m : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3m : nopt 8 s_3m = false := by decide +kernel
def s_3n : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3n : nopt 8 s_3n = false := by decide +kernel
def s_3o : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3o : nopt 8 s_3o = false := by decide +kernel
def s_3p : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3p : nopt 8 s_3p = false := by decide +kernel
def s_3q : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3q : nopt 8 s_3q = false := by decide +kernel
def s_3r : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3r : nopt 8 s_3r = false := by decide +kernel
def s_3s : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3s : nopt 8 s_3s = false := by decide +kernel
def s_3t : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3t : nopt 8 s_3t = false := by decide +kernel
def s_3u : List Nat := [v_1,v_2,v_1i,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3u : nopt 8 s_3u = false := by decide +kernel
def s_3v : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_1j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3v : nopt 8 s_3v = false := by decide +kernel
def s_3w : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3w : nopt 8 s_3w = false := by decide +kernel
def s_3x : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3x : nopt 8 s_3x = false := by decide +kernel
def s_3y : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3y : nopt 8 s_3y = false := by decide +kernel
def s_3z : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_3z : nopt 8 s_3z = false := by decide +kernel
def s_40 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_40 : nopt 8 s_40 = false := by decide +kernel
def s_41 : List Nat := [v_1,v_2,v_3,v_4,v_1k,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_41 : nopt 8 s_41 = false := by decide +kernel
def s_42 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_1l]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_42 : nopt 8 s_42 = false := by decide +kernel
def s_43 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_43 : nopt 8 s_43 = false := by decide +kernel
def s_44 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_44 : nopt 8 s_44 = false := by decide +kernel
def s_45 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_45 : nopt 8 s_45 = false := by decide +kernel
def s_46 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_1m,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_46 : nopt 8 s_46 = false := by decide +kernel
def s_47 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_1n]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_47 : nopt 8 s_47 = false := by decide +kernel
def s_48 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_48 : nopt 8 s_48 = false := by decide +kernel
def s_49 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_49 : nopt 8 s_49 = false := by decide +kernel
def s_4a : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4a : nopt 8 s_4a = false := by decide +kernel
def s_4b : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_1o,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4b : nopt 8 s_4b = false := by decide +kernel
def s_4c : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_1p]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4c : nopt 8 s_4c = false := by decide +kernel
def s_4d : List Nat := [v_1,v_2,v_3,v_4,v_1q,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4d : nopt 8 s_4d = false := by decide +kernel
def s_4e : List Nat := [v_2,v_1r,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4e : nopt 8 s_4e = false := by 
  apply noByIndex 7 32 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_4f : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4f : nopt 8 s_4f = false := by decide +kernel
def s_4g : List Nat := [v_2,v_1r,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4g : nopt 8 s_4g = false := by decide +kernel
def s_4h : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4h : nopt 8 s_4h = false := by decide +kernel
def s_4i : List Nat := [v_1,v_2,v_3,v_4,v_1s,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4i : nopt 8 s_4i = false := by decide +kernel
def s_4j : List Nat := [v_1,v_1r,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4j : nopt 8 s_4j = false := by decide +kernel
def s_4k : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4k : nopt 8 s_4k = false := by decide +kernel
def s_4l : List Nat := [v_1,v_1r,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4l : nopt 8 s_4l = false := by decide +kernel
def s_4m : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4m : nopt 8 s_4m = false := by decide +kernel
def s_4n : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4n : nopt 8 s_4n = false := by decide +kernel
def s_4o : List Nat := [v_1,v_2,v_3,v_4,v_5,v_1t,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4o : nopt 8 s_4o = false := by decide +kernel
def s_4p : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_1u,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4p : nopt 8 s_4p = false := by decide +kernel
def s_4q : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_1v,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4q : nopt 8 s_4q = false := by decide +kernel
def s_4r : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_1w]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4r : nopt 8 s_4r = false := by decide +kernel
def s_4s : List Nat := [v_1,v_2,v_1r,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4s : nopt 8 s_4s = false := by decide +kernel
def s_4t : List Nat := [v_1,v_2,v_1r,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4t : nopt 8 s_4t = false := by decide +kernel
def s_4u : List Nat := [v_1,v_2,v_1r,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4u : nopt 8 s_4u = false := by decide +kernel
def s_4v : List Nat := [v_e,v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4v : nopt 8 s_4v = false := by decide +kernel
def s_4w : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4w : nopt 8 s_4w = false := by decide +kernel
def s_4x : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4x : nopt 8 s_4x = false := by decide +kernel
def s_4y : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4y : nopt 8 s_4y = false := by decide +kernel
def s_4z : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_4z : nopt 8 s_4z = false := by decide +kernel
def s_50 : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_50 : nopt 8 s_50 = false := by decide +kernel
def s_51 : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_51 : nopt 8 s_51 = false := by decide +kernel
def s_52 : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_52 : nopt 8 s_52 = false := by decide +kernel
def s_53 : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_53 : nopt 8 s_53 = false := by decide +kernel
def s_54 : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_54 : nopt 8 s_54 = false := by decide +kernel
def s_55 : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_55 : nopt 8 s_55 = false := by decide +kernel
def s_56 : List Nat := [v_1,v_2,v_1r,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_56 : nopt 8 s_56 = false := by decide +kernel
def s_57 : List Nat := [v_1,v_2,v_k,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_57 : nopt 8 s_57 = false := by decide +kernel
def s_58 : List Nat := [v_m,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_58 : nopt 8 s_58 = false := by decide +kernel
def s_59 : List Nat := [v_1,v_2,v_d,v_w,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_59 : nopt 8 s_59 = false := by decide +kernel
def s_5a : List Nat := [v_1x,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5a : nopt 8 s_5a = false := by decide +kernel
def s_5b : List Nat := [v_1,v_2,v_d,v_5,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5b : nopt 8 s_5b = false := by decide +kernel
def s_5c : List Nat := [v_1y,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5c : nopt 8 s_5c = false := by decide +kernel
def s_5d : List Nat := [v_2,v_d,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5d : nopt 8 s_5d = false := by 
  apply noByIndex 7 41 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_5e : List Nat := [v_1,v_2,v_d,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5e : nopt 8 s_5e = false := by decide +kernel
def s_5f : List Nat := [v_2,v_d,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5f : nopt 8 s_5f = false := by decide +kernel
def s_5g : List Nat := [v_1,v_2,v_d,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5g : nopt 8 s_5g = false := by decide +kernel
def s_5h : List Nat := [v_1z,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5h : nopt 8 s_5h = false := by decide +kernel
def s_5i : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5i : nopt 8 s_5i = false := by decide +kernel
def s_5j : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5j : nopt 8 s_5j = false := by decide +kernel
def s_5k : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5k : nopt 8 s_5k = false := by decide +kernel
def s_5l : List Nat := [v_14,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5l : nopt 8 s_5l = false := by decide +kernel
def s_5m : List Nat := [v_1,v_2,v_d,v_1a,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5m : nopt 8 s_5m = false := by decide +kernel
def s_5n : List Nat := [v_20,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5n : nopt 8 s_5n = false := by decide +kernel
def s_5o : List Nat := [v_1,v_2,v_d,v_5,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5o : nopt 8 s_5o = false := by decide +kernel
def s_5p : List Nat := [v_21,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5p : nopt 8 s_5p = false := by decide +kernel
def s_5q : List Nat := [v_1,v_2,v_d,v_5,v_6,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5q : nopt 8 s_5q = false := by decide +kernel
def s_5r : List Nat := [v_1,v_22,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5r : nopt 8 s_5r = false := by decide +kernel
def s_5s : List Nat := [v_1,v_d,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5s : nopt 8 s_5s = false := by decide +kernel
def s_5t : List Nat := [v_1,v_2,v_d,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5t : nopt 8 s_5t = false := by decide +kernel
def s_5u : List Nat := [v_1,v_d,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5u : nopt 8 s_5u = false := by decide +kernel
def s_5v : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5v : nopt 8 s_5v = false := by decide +kernel
def s_5w : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5w : nopt 8 s_5w = false := by decide +kernel
def s_5x : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5x : nopt 8 s_5x = false := by decide +kernel
def s_5y : List Nat := [v_23,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5y : nopt 8 s_5y = false := by decide +kernel
def s_5z : List Nat := [v_1,v_2,v_d,v_5,v_24,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_5z : nopt 8 s_5z = false := by decide +kernel
def s_60 : List Nat := [v_s,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_60 : nopt 8 s_60 = false := by decide +kernel
def s_61 : List Nat := [v_1,v_2,v_d,v_5,v_6,v_25,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_61 : nopt 8 s_61 = false := by decide +kernel
def s_62 : List Nat := [v_18,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_62 : nopt 8 s_62 = false := by decide +kernel
def s_63 : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_26,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_63 : nopt 8 s_63 = false := by decide +kernel
def s_64 : List Nat := [v_e,v_1,v_2,v_d,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_64 : nopt 8 s_64 = false := by decide +kernel
def s_65 : List Nat := [v_e,v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_65 : nopt 8 s_65 = false := by decide +kernel
def s_66 : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8,v_1j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_66 : nopt 8 s_66 = false := by decide +kernel
def s_67 : List Nat := [v_1,v_2,v_d,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_67 : nopt 8 s_67 = false := by decide +kernel
def s_68 : List Nat := [v_1,v_2,v_d,v_5,v_6,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_68 : nopt 8 s_68 = false := by decide +kernel
def s_69 : List Nat := [v_1,v_2,v_d,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_69 : nopt 8 s_69 = false := by decide +kernel
def s_6a : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6a : nopt 8 s_6a = false := by decide +kernel
def s_6b : List Nat := [v_1,v_2,v_d,v_27,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6b : nopt 8 s_6b = false := by decide +kernel
def s_6c : List Nat := [v_1,v_2,v_d,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6c : nopt 8 s_6c = false := by decide +kernel
def s_6d : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6d : nopt 8 s_6d = false := by decide +kernel
def s_6e : List Nat := [v_1,v_2,v_d,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6e : nopt 8 s_6e = false := by decide +kernel
def s_6f : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6f : nopt 8 s_6f = false := by decide +kernel
def s_6g : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6g : nopt 8 s_6g = false := by decide +kernel
def s_6h : List Nat := [v_1,v_2,v_d,v_5,v_29,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6h : nopt 8 s_6h = false := by decide +kernel
def s_6i : List Nat := [v_1,v_2,v_d,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6i : nopt 8 s_6i = false := by decide +kernel
def s_6j : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6j : nopt 8 s_6j = false := by decide +kernel
def s_6k : List Nat := [v_1,v_2,v_d,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6k : nopt 8 s_6k = false := by decide +kernel
def s_6l : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6l : nopt 8 s_6l = false := by decide +kernel
def s_6m : List Nat := [v_1,v_2,v_d,v_5,v_6,v_2a,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6m : nopt 8 s_6m = false := by decide +kernel
def s_6n : List Nat := [v_1,v_2,v_d,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6n : nopt 8 s_6n = false := by decide +kernel
def s_6o : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6o : nopt 8 s_6o = false := by decide +kernel
def s_6p : List Nat := [v_1,v_2,v_d,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6p : nopt 8 s_6p = false := by decide +kernel
def s_6q : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6q : nopt 8 s_6q = false := by decide +kernel
def s_6r : List Nat := [v_1,v_2,v_k,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6r : nopt 8 s_6r = false := by decide +kernel
def s_6s : List Nat := [v_m,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6s : nopt 8 s_6s = false := by decide +kernel
def s_6t : List Nat := [v_1,v_2,v_3,v_d,v_w,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6t : nopt 8 s_6t = false := by decide +kernel
def s_6u : List Nat := [v_1x,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6u : nopt 8 s_6u = false := by decide +kernel
def s_6v : List Nat := [v_1,v_2,v_3,v_d,v_5,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6v : nopt 8 s_6v = false := by decide +kernel
def s_6w : List Nat := [v_1y,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6w : nopt 8 s_6w = false := by decide +kernel
def s_6x : List Nat := [v_2,v_3,v_d,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6x : nopt 8 s_6x = false := by 
  apply noByIndex 7 67 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_6y : List Nat := [v_1,v_2,v_3,v_d,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6y : nopt 8 s_6y = false := by decide +kernel
def s_6z : List Nat := [v_2,v_3,v_d,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_6z : nopt 8 s_6z = false := by decide +kernel
def s_70 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_70 : nopt 8 s_70 = false := by decide +kernel
def s_71 : List Nat := [v_1z,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_71 : nopt 8 s_71 = false := by decide +kernel
def s_72 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_72 : nopt 8 s_72 = false := by decide +kernel
def s_73 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_73 : nopt 8 s_73 = false := by decide +kernel
def s_74 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_74 : nopt 8 s_74 = false := by decide +kernel
def s_75 : List Nat := [v_14,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_75 : nopt 8 s_75 = false := by decide +kernel
def s_76 : List Nat := [v_1,v_2,v_3,v_d,v_1a,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_76 : nopt 8 s_76 = false := by decide +kernel
def s_77 : List Nat := [v_20,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_77 : nopt 8 s_77 = false := by decide +kernel
def s_78 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_78 : nopt 8 s_78 = false := by decide +kernel
def s_79 : List Nat := [v_21,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_79 : nopt 8 s_79 = false := by decide +kernel
def s_7a : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7a : nopt 8 s_7a = false := by decide +kernel
def s_7b : List Nat := [v_1,v_22,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7b : nopt 8 s_7b = false := by decide +kernel
def s_7c : List Nat := [v_1,v_3,v_d,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7c : nopt 8 s_7c = false := by decide +kernel
def s_7d : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7d : nopt 8 s_7d = false := by decide +kernel
def s_7e : List Nat := [v_1,v_3,v_d,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7e : nopt 8 s_7e = false := by decide +kernel
def s_7f : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7f : nopt 8 s_7f = false := by decide +kernel
def s_7g : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7g : nopt 8 s_7g = false := by decide +kernel
def s_7h : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7h : nopt 8 s_7h = false := by decide +kernel
def s_7i : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7i : nopt 8 s_7i = false := by decide +kernel
def s_7j : List Nat := [v_1,v_2,v_3,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7j : nopt 8 s_7j = false := by decide +kernel
def s_7k : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7k : nopt 8 s_7k = false := by decide +kernel
def s_7l : List Nat := [v_1,v_2,v_d,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7l : nopt 8 s_7l = false := by decide +kernel
def s_7m : List Nat := [v_1,v_2,v_3,v_d,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7m : nopt 8 s_7m = false := by decide +kernel
def s_7n : List Nat := [v_23,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7n : nopt 8 s_7n = false := by decide +kernel
def s_7o : List Nat := [v_1,v_2,v_d,v_5,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7o : nopt 8 s_7o = false := by decide +kernel
def s_7p : List Nat := [v_1,v_2,v_3,v_d,v_5,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7p : nopt 8 s_7p = false := by decide +kernel
def s_7q : List Nat := [v_s,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7q : nopt 8 s_7q = false := by decide +kernel
def s_7r : List Nat := [v_1,v_2,v_d,v_5,v_6,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7r : nopt 8 s_7r = false := by decide +kernel
def s_7s : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7s : nopt 8 s_7s = false := by decide +kernel
def s_7t : List Nat := [v_18,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7t : nopt 8 s_7t = false := by decide +kernel
def s_7u : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7u : nopt 8 s_7u = false := by decide +kernel
def s_7v : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7v : nopt 8 s_7v = false := by decide +kernel
def s_7w : List Nat := [v_1,v_2,v_3,v_d,v_5,v_24,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7w : nopt 8 s_7w = false := by decide +kernel
def s_7x : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_25,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7x : nopt 8 s_7x = false := by decide +kernel
def s_7y : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_26,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7y : nopt 8 s_7y = false := by decide +kernel
def s_7z : List Nat := [v_e,v_1,v_2,v_3,v_d,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_7z : nopt 8 s_7z = false := by decide +kernel
def s_80 : List Nat := [v_e,v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_80 : nopt 8 s_80 = false := by decide +kernel
def s_81 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8,v_1j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_81 : nopt 8 s_81 = false := by decide +kernel
def s_82 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_82 : nopt 8 s_82 = false := by decide +kernel
def s_83 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_83 : nopt 8 s_83 = false := by decide +kernel
def s_84 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_84 : nopt 8 s_84 = false := by decide +kernel
def s_85 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_85 : nopt 8 s_85 = false := by decide +kernel
def s_86 : List Nat := [v_1,v_2,v_3,v_d,v_27,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_86 : nopt 8 s_86 = false := by decide +kernel
def s_87 : List Nat := [v_1,v_2,v_3,v_d,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_87 : nopt 8 s_87 = false := by decide +kernel
def s_88 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_88 : nopt 8 s_88 = false := by decide +kernel
def s_89 : List Nat := [v_1,v_2,v_3,v_d,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_89 : nopt 8 s_89 = false := by decide +kernel
def s_8a : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8a : nopt 8 s_8a = false := by decide +kernel
def s_8b : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8b : nopt 8 s_8b = false := by decide +kernel
def s_8c : List Nat := [v_1,v_2,v_3,v_d,v_5,v_29,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8c : nopt 8 s_8c = false := by decide +kernel
def s_8d : List Nat := [v_1,v_2,v_3,v_d,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8d : nopt 8 s_8d = false := by decide +kernel
def s_8e : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8e : nopt 8 s_8e = false := by decide +kernel
def s_8f : List Nat := [v_1,v_2,v_3,v_d,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8f : nopt 8 s_8f = false := by decide +kernel
def s_8g : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8g : nopt 8 s_8g = false := by decide +kernel
def s_8h : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_2a,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8h : nopt 8 s_8h = false := by decide +kernel
def s_8i : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8i : nopt 8 s_8i = false := by decide +kernel
def s_8j : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8j : nopt 8 s_8j = false := by decide +kernel
def s_8k : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8k : nopt 8 s_8k = false := by decide +kernel
def s_8l : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8l : nopt 8 s_8l = false := by decide +kernel
def s_8m : List Nat := [v_1,v_2,v_k,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8m : nopt 8 s_8m = false := by decide +kernel
def s_8n : List Nat := [v_m,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8n : nopt 8 s_8n = false := by decide +kernel
def s_8o : List Nat := [v_1,v_2,v_d,v_2b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8o : nopt 8 s_8o = false := by decide +kernel
def s_8p : List Nat := [v_1,v_2,v_4,v_d,v_2b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8p : nopt 8 s_8p = false := by decide +kernel
def s_8q : List Nat := [v_1,v_2,v_4,v_d,v_w,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8q : nopt 8 s_8q = false := by decide +kernel
def s_8r : List Nat := [v_1x,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8r : nopt 8 s_8r = false := by decide +kernel
def s_8s : List Nat := [v_1,v_2,v_4,v_d,v_5,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8s : nopt 8 s_8s = false := by decide +kernel
def s_8t : List Nat := [v_1y,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8t : nopt 8 s_8t = false := by decide +kernel
def s_8u : List Nat := [v_2,v_4,v_d,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8u : nopt 8 s_8u = false := by 
  apply noByIndex 7 69 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_8v : List Nat := [v_1,v_2,v_4,v_d,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8v : nopt 8 s_8v = false := by decide +kernel
def s_8w : List Nat := [v_2,v_4,v_d,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8w : nopt 8 s_8w = false := by decide +kernel
def s_8x : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8x : nopt 8 s_8x = false := by decide +kernel
def s_8y : List Nat := [v_1z,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8y : nopt 8 s_8y = false := by decide +kernel
def s_8z : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_8z : nopt 8 s_8z = false := by decide +kernel
def s_90 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_90 : nopt 8 s_90 = false := by decide +kernel
def s_91 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_91 : nopt 8 s_91 = false := by decide +kernel
def s_92 : List Nat := [v_14,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_92 : nopt 8 s_92 = false := by decide +kernel
def s_93 : List Nat := [v_1,v_2,v_d,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_93 : nopt 8 s_93 = false := by decide +kernel
def s_94 : List Nat := [v_1,v_2,v_4,v_d,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_94 : nopt 8 s_94 = false := by decide +kernel
def s_95 : List Nat := [v_1,v_2,v_4,v_d,v_1a,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_95 : nopt 8 s_95 = false := by decide +kernel
def s_96 : List Nat := [v_20,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_96 : nopt 8 s_96 = false := by decide +kernel
def s_97 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_97 : nopt 8 s_97 = false := by decide +kernel
def s_98 : List Nat := [v_21,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_98 : nopt 8 s_98 = false := by decide +kernel
def s_99 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_99 : nopt 8 s_99 = false := by decide +kernel
def s_9a : List Nat := [v_1,v_22,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9a : nopt 8 s_9a = false := by decide +kernel
def s_9b : List Nat := [v_1,v_4,v_d,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9b : nopt 8 s_9b = false := by decide +kernel
def s_9c : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9c : nopt 8 s_9c = false := by decide +kernel
def s_9d : List Nat := [v_1,v_4,v_d,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9d : nopt 8 s_9d = false := by decide +kernel
def s_9e : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9e : nopt 8 s_9e = false := by decide +kernel
def s_9f : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9f : nopt 8 s_9f = false := by decide +kernel
def s_9g : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9g : nopt 8 s_9g = false := by decide +kernel
def s_9h : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9h : nopt 8 s_9h = false := by decide +kernel
def s_9i : List Nat := [v_1,v_2,v_4,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9i : nopt 8 s_9i = false := by decide +kernel
def s_9j : List Nat := [v_1,v_2,v_4,v_d,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9j : nopt 8 s_9j = false := by decide +kernel
def s_9k : List Nat := [v_1,v_2,v_d,v_5,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9k : nopt 8 s_9k = false := by decide +kernel
def s_9l : List Nat := [v_1,v_2,v_4,v_d,v_5,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9l : nopt 8 s_9l = false := by decide +kernel
def s_9m : List Nat := [v_1,v_2,v_d,v_5,v_6,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9m : nopt 8 s_9m = false := by decide +kernel
def s_9n : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9n : nopt 8 s_9n = false := by decide +kernel
def s_9o : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9o : nopt 8 s_9o = false := by decide +kernel
def s_9p : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9p : nopt 8 s_9p = false := by decide +kernel
def s_9q : List Nat := [v_e,v_1,v_2,v_4,v_d,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9q : nopt 8 s_9q = false := by decide +kernel
def s_9r : List Nat := [v_e,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9r : nopt 8 s_9r = false := by decide +kernel
def s_9s : List Nat := [v_1,v_2,v_d,v_5,v_6,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9s : nopt 8 s_9s = false := by decide +kernel
def s_9t : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9t : nopt 8 s_9t = false := by decide +kernel
def s_9u : List Nat := [v_23,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9u : nopt 8 s_9u = false := by decide +kernel
def s_9v : List Nat := [v_1,v_2,v_4,v_d,v_5,v_24,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9v : nopt 8 s_9v = false := by decide +kernel
def s_9w : List Nat := [v_s,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9w : nopt 8 s_9w = false := by decide +kernel
def s_9x : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_25,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9x : nopt 8 s_9x = false := by decide +kernel
def s_9y : List Nat := [v_18,v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9y : nopt 8 s_9y = false := by decide +kernel
def s_9z : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_26,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_9z : nopt 8 s_9z = false := by decide +kernel
def s_a0 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8,v_1j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a0 : nopt 8 s_a0 = false := by decide +kernel
def s_a1 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a1 : nopt 8 s_a1 = false := by decide +kernel
def s_a2 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a2 : nopt 8 s_a2 = false := by decide +kernel
def s_a3 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a3 : nopt 8 s_a3 = false := by decide +kernel
def s_a4 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a4 : nopt 8 s_a4 = false := by decide +kernel
def s_a5 : List Nat := [v_1,v_2,v_4,v_d,v_27,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a5 : nopt 8 s_a5 = false := by decide +kernel
def s_a6 : List Nat := [v_1,v_2,v_4,v_d,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a6 : nopt 8 s_a6 = false := by decide +kernel
def s_a7 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a7 : nopt 8 s_a7 = false := by decide +kernel
def s_a8 : List Nat := [v_1,v_2,v_4,v_d,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a8 : nopt 8 s_a8 = false := by decide +kernel
def s_a9 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_a9 : nopt 8 s_a9 = false := by decide +kernel
def s_aa : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_aa : nopt 8 s_aa = false := by decide +kernel
def s_ab : List Nat := [v_1,v_2,v_4,v_d,v_5,v_29,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ab : nopt 8 s_ab = false := by decide +kernel
def s_ac : List Nat := [v_1,v_2,v_4,v_d,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ac : nopt 8 s_ac = false := by decide +kernel
def s_ad : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ad : nopt 8 s_ad = false := by decide +kernel
def s_ae : List Nat := [v_1,v_2,v_4,v_d,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ae : nopt 8 s_ae = false := by decide +kernel
def s_af : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_af : nopt 8 s_af = false := by decide +kernel
def s_ag : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_2a,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ag : nopt 8 s_ag = false := by decide +kernel
def s_ah : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ah : nopt 8 s_ah = false := by decide +kernel
def s_ai : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ai : nopt 8 s_ai = false := by decide +kernel
def s_aj : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_aj : nopt 8 s_aj = false := by decide +kernel
def s_ak : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ak : nopt 8 s_ak = false := by decide +kernel
def s_al : List Nat := [v_1,v_2,v_3,v_d,v_2b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_al : nopt 8 s_al = false := by decide +kernel
def s_am : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_am : nopt 8 s_am = false := by decide +kernel
def s_an : List Nat := [v_2,v_3,v_4,v_d,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_an : nopt 8 s_an = false := by 
  apply noByIndex 7 62 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_ao : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ao : nopt 8 s_ao = false := by decide +kernel
def s_ap : List Nat := [v_2,v_3,v_4,v_d,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ap : nopt 8 s_ap = false := by decide +kernel
def s_aq : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_aq : nopt 8 s_aq = false := by decide +kernel
def s_ar : List Nat := [v_1,v_2,v_3,v_d,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ar : nopt 8 s_ar = false := by decide +kernel
def s_as : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_as : nopt 8 s_as = false := by decide +kernel
def s_at : List Nat := [v_1,v_3,v_4,v_d,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_at : nopt 8 s_at = false := by decide +kernel
def s_au : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_au : nopt 8 s_au = false := by decide +kernel
def s_av : List Nat := [v_1,v_3,v_4,v_d,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_av : nopt 8 s_av = false := by decide +kernel
def s_aw : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_aw : nopt 8 s_aw = false := by decide +kernel
def s_ax : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ax : nopt 8 s_ax = false := by decide +kernel
def s_ay : List Nat := [v_1,v_2,v_4,v_d,v_5,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ay : nopt 8 s_ay = false := by decide +kernel
def s_az : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_az : nopt 8 s_az = false := by decide +kernel
def s_b0 : List Nat := [v_1,v_2,v_4,v_d,v_5,v_6,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b0 : nopt 8 s_b0 = false := by decide +kernel
def s_b1 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b1 : nopt 8 s_b1 = false := by decide +kernel
def s_b2 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b2 : nopt 8 s_b2 = false := by decide +kernel
def s_b3 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b3 : nopt 8 s_b3 = false := by decide +kernel
def s_b4 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b4 : nopt 8 s_b4 = false := by decide +kernel
def s_b5 : List Nat := [v_1,v_2,v_3,v_d,v_5,v_6,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b5 : nopt 8 s_b5 = false := by decide +kernel
def s_b6 : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b6 : nopt 8 s_b6 = false := by decide +kernel
def s_b7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_24,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b7 : nopt 8 s_b7 = false := by decide +kernel
def s_b8 : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b8 : nopt 8 s_b8 = false := by decide +kernel
def s_b9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_25,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_b9 : nopt 8 s_b9 = false := by decide +kernel
def s_ba : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ba : nopt 8 s_ba = false := by decide +kernel
def s_bb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_26,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bb : nopt 8 s_bb = false := by decide +kernel
def s_bc : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bc : nopt 8 s_bc = false := by decide +kernel
def s_bd : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bd : nopt 8 s_bd = false := by decide +kernel
def s_be : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_be : nopt 8 s_be = false := by decide +kernel
def s_bf : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bf : nopt 8 s_bf = false := by decide +kernel
def s_bg : List Nat := [v_1,v_2,v_3,v_4,v_d,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bg : nopt 8 s_bg = false := by decide +kernel
def s_bh : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bh : nopt 8 s_bh = false := by decide +kernel
def s_bi : List Nat := [v_1,v_2,v_3,v_4,v_d,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bi : nopt 8 s_bi = false := by decide +kernel
def s_bj : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bj : nopt 8 s_bj = false := by decide +kernel
def s_bk : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bk : nopt 8 s_bk = false := by decide +kernel
def s_bl : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bl : nopt 8 s_bl = false := by decide +kernel
def s_bm : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bm : nopt 8 s_bm = false := by decide +kernel
def s_bn : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bn : nopt 8 s_bn = false := by decide +kernel
def s_bo : List Nat := [v_1,v_2,v_3,v_4,v_d,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bo : nopt 8 s_bo = false := by decide +kernel
def s_bp : List Nat := [v_2h,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bp : nopt 8 s_bp = false := by decide +kernel
def s_bq : List Nat := [v_23,v_2h,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bq : nopt 8 s_bq = false := by decide +kernel
def s_br : List Nat := [v_1,v_2h,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_br : nopt 8 s_br = false := by decide +kernel
def s_bs : List Nat := [v_1,v_2i,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bs : nopt 8 s_bs = false := by decide +kernel
def s_bt : List Nat := [v_23,v_1,v_2i,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bt : nopt 8 s_bt = false := by decide +kernel
def s_bu : List Nat := [v_1,v_2,v_2i,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bu : nopt 8 s_bu = false := by decide +kernel
def s_bv : List Nat := [v_1,v_2,v_3,v_2j,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bv : nopt 8 s_bv = false := by decide +kernel
def s_bw : List Nat := [v_23,v_1,v_2,v_3,v_2j,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bw : nopt 8 s_bw = false := by decide +kernel
def s_bx : List Nat := [v_1,v_2,v_3,v_4,v_2j,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bx : nopt 8 s_bx = false := by decide +kernel
def s_by : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2k,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_by : nopt 8 s_by = false := by decide +kernel
def s_bz : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_2k,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_bz : nopt 8 s_bz = false := by decide +kernel
def s_c0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2k,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c0 : nopt 8 s_c0 = false := by decide +kernel
def s_c1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2l,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c1 : nopt 8 s_c1 = false := by decide +kernel
def s_c2 : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_2l,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c2 : nopt 8 s_c2 = false := by decide +kernel
def s_c3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2l,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c3 : nopt 8 s_c3 = false := by decide +kernel
def s_c4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2m]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c4 : nopt 8 s_c4 = false := by decide +kernel
def s_c5 : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2m]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c5 : nopt 8 s_c5 = false := by decide +kernel
def s_c6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_2m]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c6 : nopt 8 s_c6 = false := by decide +kernel
def s_c7 : List Nat := [v_23,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c7 : nopt 8 s_c7 = false := by 
  apply noByIndex 7 46 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_c8 : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c8 : nopt 8 s_c8 = false := by decide +kernel
def s_c9 : List Nat := [v_23,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_c9 : nopt 8 s_c9 = false := by decide +kernel
def s_ca : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ca : nopt 8 s_ca = false := by decide +kernel
def s_cb : List Nat := [v_23,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cb : nopt 8 s_cb = false := by decide +kernel
def s_cc : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cc : nopt 8 s_cc = false := by decide +kernel
def s_cd : List Nat := [v_23,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cd : nopt 8 s_cd = false := by decide +kernel
def s_ce : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ce : nopt 8 s_ce = false := by decide +kernel
def s_cf : List Nat := [v_23,v_1,v_2,v_4,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cf : nopt 8 s_cf = false := by decide +kernel
def s_cg : List Nat := [v_23,v_1,v_2,v_3,v_4,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cg : nopt 8 s_cg = false := by decide +kernel
def s_ch : List Nat := [v_23,v_1,v_2,v_4,v_5,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ch : nopt 8 s_ch = false := by decide +kernel
def s_ci : List Nat := [v_23,v_1,v_2,v_3,v_4,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ci : nopt 8 s_ci = false := by decide +kernel
def s_cj : List Nat := [v_e,v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cj : nopt 8 s_cj = false := by decide +kernel
def s_ck : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ck : nopt 8 s_ck = false := by decide +kernel
def s_cl : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cl : nopt 8 s_cl = false := by decide +kernel
def s_cm : List Nat := [v_23,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cm : nopt 8 s_cm = false := by decide +kernel
def s_cn : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cn : nopt 8 s_cn = false := by decide +kernel
def s_co : List Nat := [v_23,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_co : nopt 8 s_co = false := by decide +kernel
def s_cp : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cp : nopt 8 s_cp = false := by decide +kernel
def s_cq : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cq : nopt 8 s_cq = false := by decide +kernel
def s_cr : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cr : nopt 8 s_cr = false := by decide +kernel
def s_cs : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cs : nopt 8 s_cs = false := by decide +kernel
def s_ct : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ct : nopt 8 s_ct = false := by decide +kernel
def s_cu : List Nat := [v_23,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cu : nopt 8 s_cu = false := by decide +kernel
def s_cv : List Nat := [v_1,v_2,v_3,v_4,v_n,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cv : nopt 8 s_cv = false := by decide +kernel
def s_cw : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cw : nopt 8 s_cw = false := by decide +kernel
def s_cx : List Nat := [v_2,v_3,v_4,v_5,v_r,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cx : nopt 8 s_cx = false := by 
  apply noByIndex 7 44 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_cy : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cy : nopt 8 s_cy = false := by decide +kernel
def s_cz : List Nat := [v_2,v_3,v_4,v_5,v_r,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_cz : nopt 8 s_cz = false := by decide +kernel
def s_d0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d0 : nopt 8 s_d0 = false := by decide +kernel
def s_d1 : List Nat := [v_1,v_2,v_3,v_4,v_15,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d1 : nopt 8 s_d1 = false := by decide +kernel
def s_d2 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d2 : nopt 8 s_d2 = false := by decide +kernel
def s_d3 : List Nat := [v_1,v_3,v_4,v_5,v_r,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d3 : nopt 8 s_d3 = false := by decide +kernel
def s_d4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d4 : nopt 8 s_d4 = false := by decide +kernel
def s_d5 : List Nat := [v_1,v_3,v_4,v_5,v_r,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d5 : nopt 8 s_d5 = false := by decide +kernel
def s_d6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d6 : nopt 8 s_d6 = false := by decide +kernel
def s_d7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d7 : nopt 8 s_d7 = false := by decide +kernel
def s_d8 : List Nat := [v_1,v_2,v_4,v_5,v_r,v_6,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d8 : nopt 8 s_d8 = false := by decide +kernel
def s_d9 : List Nat := [v_1,v_2,v_4,v_5,v_r,v_6,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_d9 : nopt 8 s_d9 = false := by decide +kernel
def s_da : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_da : nopt 8 s_da = false := by decide +kernel
def s_db : List Nat := [v_1,v_2,v_3,v_4,v_r,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_db : nopt 8 s_db = false := by decide +kernel
def s_dc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dc : nopt 8 s_dc = false := by decide +kernel
def s_dd : List Nat := [v_1,v_2,v_3,v_4,v_r,v_6,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dd : nopt 8 s_dd = false := by decide +kernel
def s_de : List Nat := [v_1,v_2,v_3,v_4,v_r,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_de : nopt 8 s_de = false := by decide +kernel
def s_df : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_df : nopt 8 s_df = false := by decide +kernel
def s_dg : List Nat := [v_1,v_2,v_3,v_4,v_r,v_6,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dg : nopt 8 s_dg = false := by decide +kernel
def s_dh : List Nat := [v_1,v_2,v_3,v_4,v_r,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dh : nopt 8 s_dh = false := by decide +kernel
def s_di : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_di : nopt 8 s_di = false := by decide +kernel
def s_dj : List Nat := [v_1,v_2,v_3,v_4,v_r,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dj : nopt 8 s_dj = false := by decide +kernel
def s_dk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2n,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dk : nopt 8 s_dk = false := by decide +kernel
def s_dl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dl : nopt 8 s_dl = false := by decide +kernel
def s_dm : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dm : nopt 8 s_dm = false := by decide +kernel
def s_dn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dn : nopt 8 s_dn = false := by decide +kernel
def s_do : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_do : nopt 8 s_do = false := by decide +kernel
def s_dp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dp : nopt 8 s_dp = false := by decide +kernel
def s_dq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dq : nopt 8 s_dq = false := by decide +kernel
def s_dr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dr : nopt 8 s_dr = false := by decide +kernel
def s_ds : List Nat := [v_1,v_2,v_3,v_4,v_5,v_r,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ds : nopt 8 s_ds = false := by decide +kernel
def s_dt : List Nat := [v_2p,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dt : nopt 8 s_dt = false := by decide +kernel
def s_du : List Nat := [v_s,v_2p,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_du : nopt 8 s_du = false := by decide +kernel
def s_dv : List Nat := [v_1,v_2p,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dv : nopt 8 s_dv = false := by decide +kernel
def s_dw : List Nat := [v_1,v_2q,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dw : nopt 8 s_dw = false := by decide +kernel
def s_dx : List Nat := [v_s,v_1,v_2q,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dx : nopt 8 s_dx = false := by decide +kernel
def s_dy : List Nat := [v_1,v_2,v_2q,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dy : nopt 8 s_dy = false := by decide +kernel
def s_dz : List Nat := [v_1,v_2,v_3,v_2r,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_dz : nopt 8 s_dz = false := by decide +kernel
def s_e0 : List Nat := [v_s,v_1,v_2,v_3,v_2r,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e0 : nopt 8 s_e0 = false := by decide +kernel
def s_e1 : List Nat := [v_1,v_2,v_3,v_4,v_2r,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e1 : nopt 8 s_e1 = false := by decide +kernel
def s_e2 : List Nat := [v_1,v_2,v_3,v_4,v_2s,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e2 : nopt 8 s_e2 = false := by decide +kernel
def s_e3 : List Nat := [v_s,v_1,v_2,v_3,v_4,v_2s,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e3 : nopt 8 s_e3 = false := by decide +kernel
def s_e4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2s,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e4 : nopt 8 s_e4 = false := by decide +kernel
def s_e5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e5 : nopt 8 s_e5 = false := by decide +kernel
def s_e6 : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_2t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e6 : nopt 8 s_e6 = false := by decide +kernel
def s_e7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e7 : nopt 8 s_e7 = false := by decide +kernel
def s_e8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e8 : nopt 8 s_e8 = false := by decide +kernel
def s_e9 : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_e9 : nopt 8 s_e9 = false := by decide +kernel
def s_ea : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_2u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ea : nopt 8 s_ea = false := by decide +kernel
def s_eb : List Nat := [v_s,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_eb : nopt 8 s_eb = false := by 
  apply noByIndex 7 43 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_ec : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ec : nopt 8 s_ec = false := by decide +kernel
def s_ed : List Nat := [v_s,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ed : nopt 8 s_ed = false := by decide +kernel
def s_ee : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ee : nopt 8 s_ee = false := by decide +kernel
def s_ef : List Nat := [v_s,v_21,v_1,v_2,v_3,v_4,v_5,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ef : nopt 8 s_ef = false := by decide +kernel
def s_eg : List Nat := [v_s,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_eg : nopt 8 s_eg = false := by decide +kernel
def s_eh : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_eh : nopt 8 s_eh = false := by decide +kernel
def s_ei : List Nat := [v_s,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ei : nopt 8 s_ei = false := by decide +kernel
def s_ej : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ej : nopt 8 s_ej = false := by decide +kernel
def s_ek : List Nat := [v_s,v_1,v_2,v_4,v_5,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ek : nopt 8 s_ek = false := by decide +kernel
def s_el : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_el : nopt 8 s_el = false := by decide +kernel
def s_em : List Nat := [v_s,v_1,v_2,v_4,v_5,v_6,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_em : nopt 8 s_em = false := by decide +kernel
def s_en : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_en : nopt 8 s_en = false := by decide +kernel
def s_eo : List Nat := [v_s,v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_eo : nopt 8 s_eo = false := by decide +kernel
def s_ep : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ep : nopt 8 s_ep = false := by decide +kernel
def s_eq : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_eq : nopt 8 s_eq = false := by decide +kernel
def s_er : List Nat := [v_s,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_er : nopt 8 s_er = false := by decide +kernel
def s_es : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_es : nopt 8 s_es = false := by decide +kernel
def s_et : List Nat := [v_s,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_et : nopt 8 s_et = false := by decide +kernel
def s_eu : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_eu : nopt 8 s_eu = false := by decide +kernel
def s_ev : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ev : nopt 8 s_ev = false := by decide +kernel
def s_ew : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ew : nopt 8 s_ew = false := by decide +kernel
def s_ex : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ex : nopt 8 s_ex = false := by decide +kernel
def s_ey : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ey : nopt 8 s_ey = false := by decide +kernel
def s_ez : List Nat := [v_s,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ez : nopt 8 s_ez = false := by decide +kernel
def s_f0 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f0 : nopt 8 s_f0 = false := by decide +kernel
def s_f1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f1 : nopt 8 s_f1 = false := by decide +kernel
def s_f2 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f2 : nopt 8 s_f2 = false := by decide +kernel
def s_f3 : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f3 : nopt 8 s_f3 = false := by decide +kernel
def s_f4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f4 : nopt 8 s_f4 = false := by decide +kernel
def s_f5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_16,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f5 : nopt 8 s_f5 = false := by decide +kernel
def s_f6 : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f6 : nopt 8 s_f6 = false := by decide +kernel
def s_f7 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_17,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f7 : nopt 8 s_f7 = false := by decide +kernel
def s_f8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f8 : nopt 8 s_f8 = false := by decide +kernel
def s_f9 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_17,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_f9 : nopt 8 s_f9 = false := by decide +kernel
def s_fa : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fa : nopt 8 s_fa = false := by decide +kernel
def s_fb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fb : nopt 8 s_fb = false := by decide +kernel
def s_fc : List Nat := [v_1,v_2,v_4,v_5,v_6,v_17,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fc : nopt 8 s_fc = false := by decide +kernel
def s_fd : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fd : nopt 8 s_fd = false := by decide +kernel
def s_fe : List Nat := [v_1,v_2,v_3,v_4,v_5,v_17,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fe : nopt 8 s_fe = false := by decide +kernel
def s_ff : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ff : nopt 8 s_ff = false := by decide +kernel
def s_fg : List Nat := [v_1,v_2,v_3,v_4,v_6,v_17,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fg : nopt 8 s_fg = false := by decide +kernel
def s_fh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fh : nopt 8 s_fh = false := by decide +kernel
def s_fi : List Nat := [v_1,v_2,v_3,v_4,v_6,v_17,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fi : nopt 8 s_fi = false := by decide +kernel
def s_fj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_17,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fj : nopt 8 s_fj = false := by decide +kernel
def s_fk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_17,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fk : nopt 8 s_fk = false := by decide +kernel
def s_fl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fl : nopt 8 s_fl = false := by decide +kernel
def s_fm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_17,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fm : nopt 8 s_fm = false := by decide +kernel
def s_fn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2v,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fn : nopt 8 s_fn = false := by decide +kernel
def s_fo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fo : nopt 8 s_fo = false := by decide +kernel
def s_fp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fp : nopt 8 s_fp = false := by decide +kernel
def s_fq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fq : nopt 8 s_fq = false := by decide +kernel
def s_fr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_17,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fr : nopt 8 s_fr = false := by decide +kernel
def s_fs : List Nat := [v_2w,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fs : nopt 8 s_fs = false := by decide +kernel
def s_ft : List Nat := [v_18,v_2w,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ft : nopt 8 s_ft = false := by decide +kernel
def s_fu : List Nat := [v_1,v_2w,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fu : nopt 8 s_fu = false := by decide +kernel
def s_fv : List Nat := [v_1,v_2x,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fv : nopt 8 s_fv = false := by decide +kernel
def s_fw : List Nat := [v_18,v_1,v_2x,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fw : nopt 8 s_fw = false := by decide +kernel
def s_fx : List Nat := [v_1,v_2,v_2x,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fx : nopt 8 s_fx = false := by decide +kernel
def s_fy : List Nat := [v_1,v_2,v_3,v_2y,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fy : nopt 8 s_fy = false := by decide +kernel
def s_fz : List Nat := [v_18,v_1,v_2,v_3,v_2y,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_fz : nopt 8 s_fz = false := by decide +kernel
def s_g0 : List Nat := [v_1,v_2,v_3,v_4,v_2y,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g0 : nopt 8 s_g0 = false := by decide +kernel
def s_g1 : List Nat := [v_1,v_2,v_3,v_4,v_2z,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g1 : nopt 8 s_g1 = false := by decide +kernel
def s_g2 : List Nat := [v_18,v_1,v_2,v_3,v_4,v_2z,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g2 : nopt 8 s_g2 = false := by decide +kernel
def s_g3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2z,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g3 : nopt 8 s_g3 = false := by decide +kernel
def s_g4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_30,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g4 : nopt 8 s_g4 = false := by decide +kernel
def s_g5 : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_30,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g5 : nopt 8 s_g5 = false := by decide +kernel
def s_g6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_30,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g6 : nopt 8 s_g6 = false := by decide +kernel
def s_g7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_31]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g7 : nopt 8 s_g7 = false := by decide +kernel
def s_g8 : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_31]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g8 : nopt 8 s_g8 = false := by decide +kernel
def s_g9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_31]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_g9 : nopt 8 s_g9 = false := by decide +kernel
def s_ga : List Nat := [v_18,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ga : nopt 8 s_ga = false := by 
  apply noByIndex 7 48 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_gb : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gb : nopt 8 s_gb = false := by decide +kernel
def s_gc : List Nat := [v_18,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gc : nopt 8 s_gc = false := by decide +kernel
def s_gd : List Nat := [v_18,v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gd : nopt 8 s_gd = false := by decide +kernel
def s_ge : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ge : nopt 8 s_ge = false := by decide +kernel
def s_gf : List Nat := [v_18,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gf : nopt 8 s_gf = false := by decide +kernel
def s_gg : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gg : nopt 8 s_gg = false := by decide +kernel
def s_gh : List Nat := [v_18,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gh : nopt 8 s_gh = false := by decide +kernel
def s_gi : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gi : nopt 8 s_gi = false := by decide +kernel
def s_gj : List Nat := [v_18,v_1,v_2,v_4,v_5,v_6,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gj : nopt 8 s_gj = false := by decide +kernel
def s_gk : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gk : nopt 8 s_gk = false := by decide +kernel
def s_gl : List Nat := [v_18,v_1,v_2,v_4,v_5,v_6,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gl : nopt 8 s_gl = false := by decide +kernel
def s_gm : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gm : nopt 8 s_gm = false := by decide +kernel
def s_gn : List Nat := [v_18,v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gn : nopt 8 s_gn = false := by decide +kernel
def s_go : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_go : nopt 8 s_go = false := by decide +kernel
def s_gp : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gp : nopt 8 s_gp = false := by decide +kernel
def s_gq : List Nat := [v_18,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gq : nopt 8 s_gq = false := by decide +kernel
def s_gr : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gr : nopt 8 s_gr = false := by decide +kernel
def s_gs : List Nat := [v_18,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gs : nopt 8 s_gs = false := by decide +kernel
def s_gt : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gt : nopt 8 s_gt = false := by decide +kernel
def s_gu : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gu : nopt 8 s_gu = false := by decide +kernel
def s_gv : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gv : nopt 8 s_gv = false := by decide +kernel
def s_gw : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gw : nopt 8 s_gw = false := by decide +kernel
def s_gx : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gx : nopt 8 s_gx = false := by decide +kernel
def s_gy : List Nat := [v_18,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gy : nopt 8 s_gy = false := by decide +kernel
def s_gz : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_gz : nopt 8 s_gz = false := by 
  apply noByIndex 7 38 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_h0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h0 : nopt 8 s_h0 = false := by decide +kernel
def s_h1 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h1 : nopt 8 s_h1 = false := by decide +kernel
def s_h2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_o,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h2 : nopt 8 s_h2 = false := by decide +kernel
def s_h3 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h3 : nopt 8 s_h3 = false := by decide +kernel
def s_h4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_t,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h4 : nopt 8 s_h4 = false := by decide +kernel
def s_h5 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h5 : nopt 8 s_h5 = false := by decide +kernel
def s_h6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h6 : nopt 8 s_h6 = false := by decide +kernel
def s_h7 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h7 : nopt 8 s_h7 = false := by decide +kernel
def s_h8 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h8 : nopt 8 s_h8 = false := by decide +kernel
def s_h9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_t,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_h9 : nopt 8 s_h9 = false := by decide +kernel
def s_ha : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ha : nopt 8 s_ha = false := by decide +kernel
def s_hb : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_t]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hb : nopt 8 s_hb = false := by decide +kernel
def s_hc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hc : nopt 8 s_hc = false := by decide +kernel
def s_hd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_t,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hd : nopt 8 s_hd = false := by decide +kernel
def s_he : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_t,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_he : nopt 8 s_he = false := by decide +kernel
def s_hf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_t,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hf : nopt 8 s_hf = false := by decide +kernel
def s_hg : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_t,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hg : nopt 8 s_hg = false := by decide +kernel
def s_hh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_t,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hh : nopt 8 s_hh = false := by decide +kernel
def s_hi : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_t,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hi : nopt 8 s_hi = false := by decide +kernel
def s_hj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_t,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hj : nopt 8 s_hj = false := by decide +kernel
def s_hk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_t,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hk : nopt 8 s_hk = false := by decide +kernel
def s_hl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_t,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hl : nopt 8 s_hl = false := by decide +kernel
def s_hm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_t,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hm : nopt 8 s_hm = false := by decide +kernel
def s_hn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_t,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hn : nopt 8 s_hn = false := by decide +kernel
def s_ho : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ho : nopt 8 s_ho = false := by decide +kernel
def s_hp : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hp : nopt 8 s_hp = false := by decide +kernel
def s_hq : List Nat := [v_2,v_k,v_3,v_4,v_2b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hq : nopt 8 s_hq = false := by decide +kernel
def s_hr : List Nat := [v_2,v_k,v_3,v_4,v_5,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hr : nopt 8 s_hr = false := by decide +kernel
def s_hs : List Nat := [v_2,v_k,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hs : nopt 8 s_hs = false := by decide +kernel
def s_ht : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ht : nopt 8 s_ht = false := by decide +kernel
def s_hu : List Nat := [v_2,v_k,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hu : nopt 8 s_hu = false := by decide +kernel
def s_hv : List Nat := [v_1z,v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hv : nopt 8 s_hv = false := by decide +kernel
def s_hw : List Nat := [v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hw : nopt 8 s_hw = false := by decide +kernel
def s_hx : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hx : nopt 8 s_hx = false := by decide +kernel
def s_hy : List Nat := [v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hy : nopt 8 s_hy = false := by decide +kernel
def s_hz : List Nat := [v_1,v_k,v_3,v_4,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_hz : nopt 8 s_hz = false := by decide +kernel
def s_i0 : List Nat := [v_1,v_k,v_3,v_4,v_5,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i0 : nopt 8 s_i0 = false := by decide +kernel
def s_i1 : List Nat := [v_21,v_1,v_k,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i1 : nopt 8 s_i1 = false := by decide +kernel
def s_i2 : List Nat := [v_1,v_k,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i2 : nopt 8 s_i2 = false := by decide +kernel
def s_i3 : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i3 : nopt 8 s_i3 = false := by decide +kernel
def s_i4 : List Nat := [v_1,v_k,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i4 : nopt 8 s_i4 = false := by decide +kernel
def s_i5 : List Nat := [v_1,v_k,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i5 : nopt 8 s_i5 = false := by decide +kernel
def s_i6 : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i6 : nopt 8 s_i6 = false := by decide +kernel
def s_i7 : List Nat := [v_1,v_k,v_3,v_4,v_5,v_6,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i7 : nopt 8 s_i7 = false := by decide +kernel
def s_i8 : List Nat := [v_32,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i8 : nopt 8 s_i8 = false := by decide +kernel
def s_i9 : List Nat := [v_1,v_2,v_3,v_4,v_33,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_i9 : nopt 8 s_i9 = false := by decide +kernel
def s_ia : List Nat := [v_34,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ia : nopt 8 s_ia = false := by decide +kernel
def s_ib : List Nat := [v_1,v_2,v_3,v_4,v_5,v_35,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ib : nopt 8 s_ib = false := by decide +kernel
def s_ic : List Nat := [v_36,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ic : nopt 8 s_ic = false := by decide +kernel
def s_id : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_37,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_id : nopt 8 s_id = false := by decide +kernel
def s_ie : List Nat := [v_1,v_38,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ie : nopt 8 s_ie = false := by decide +kernel
def s_if : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_39,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_if : nopt 8 s_if = false := by decide +kernel
def s_ig : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ig : nopt 8 s_ig = false := by decide +kernel
def s_ih : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_3a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ih : nopt 8 s_ih = false := by decide +kernel
def s_ii : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_3a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ii : nopt 8 s_ii = false := by decide +kernel
def s_ij : List Nat := [v_e,v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ij : nopt 8 s_ij = false := by decide +kernel
def s_ik : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ik : nopt 8 s_ik = false := by decide +kernel
def s_il : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_il : nopt 8 s_il = false := by decide +kernel
def s_im : List Nat := [v_1,v_2,v_k,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_im : nopt 8 s_im = false := by decide +kernel
def s_in : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_in : nopt 8 s_in = false := by decide +kernel
def s_io : List Nat := [v_1,v_2,v_k,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_io : nopt 8 s_io = false := by decide +kernel
def s_ip : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ip : nopt 8 s_ip = false := by decide +kernel
def s_iq : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_iq : nopt 8 s_iq = false := by decide +kernel
def s_ir : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ir : nopt 8 s_ir = false := by decide +kernel
def s_is : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_is : nopt 8 s_is = false := by decide +kernel
def s_it : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_it : nopt 8 s_it = false := by decide +kernel
def s_iu : List Nat := [v_1,v_2,v_k,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_iu : nopt 8 s_iu = false := by decide +kernel
def s_iv : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_iv : nopt 8 s_iv = false := by decide +kernel
def s_iw : List Nat := [v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_iw : nopt 8 s_iw = false := by decide +kernel
def s_ix : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ix : nopt 8 s_ix = false := by decide +kernel
def s_iy : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_iy : nopt 8 s_iy = false := by decide +kernel
def s_iz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_iz : nopt 8 s_iz = false := by decide +kernel
def s_j0 : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j0 : nopt 8 s_j0 = false := by decide +kernel
def s_j1 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j1 : nopt 8 s_j1 = false := by decide +kernel
def s_j2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j2 : nopt 8 s_j2 = false := by decide +kernel
def s_j3 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j3 : nopt 8 s_j3 = false := by decide +kernel
def s_j4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j4 : nopt 8 s_j4 = false := by decide +kernel
def s_j5 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j5 : nopt 8 s_j5 = false := by decide +kernel
def s_j6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_o,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j6 : nopt 8 s_j6 = false := by decide +kernel
def s_j7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j7 : nopt 8 s_j7 = false := by decide +kernel
def s_j8 : List Nat := [v_1,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j8 : nopt 8 s_j8 = false := by decide +kernel
def s_j9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_j9 : nopt 8 s_j9 = false := by decide +kernel
def s_ja : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ja : nopt 8 s_ja = false := by decide +kernel
def s_jb : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jb : nopt 8 s_jb = false := by decide +kernel
def s_jc : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jc : nopt 8 s_jc = false := by decide +kernel
def s_jd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jd : nopt 8 s_jd = false := by decide +kernel
def s_je : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_je : nopt 8 s_je = false := by decide +kernel
def s_jf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jf : nopt 8 s_jf = false := by decide +kernel
def s_jg : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jg : nopt 8 s_jg = false := by decide +kernel
def s_jh : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jh : nopt 8 s_jh = false := by decide +kernel
def s_ji : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ji : nopt 8 s_ji = false := by decide +kernel
def s_jj : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jj : nopt 8 s_jj = false := by decide +kernel
def s_jk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_b,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jk : nopt 8 s_jk = false := by decide +kernel
def s_jl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_3a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jl : nopt 8 s_jl = false := by decide +kernel
def s_jm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_13]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jm : nopt 8 s_jm = false := by decide +kernel
def s_jn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jn : nopt 8 s_jn = false := by decide +kernel
def s_jo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jo : nopt 8 s_jo = false := by decide +kernel
def s_jp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2f,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jp : nopt 8 s_jp = false := by decide +kernel
def s_jq : List Nat := [v_3b,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jq : nopt 8 s_jq = false := by decide +kernel
def s_jr : List Nat := [v_3b,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jr : nopt 8 s_jr = false := by decide +kernel
def s_js : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_3c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_js : nopt 8 s_js = false := by decide +kernel
def s_jt : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jt : nopt 8 s_jt = false := by decide +kernel
def s_ju : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ju : nopt 8 s_ju = false := by decide +kernel
def s_jv : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jv : nopt 8 s_jv = false := by decide +kernel
def s_jw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_g,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jw : nopt 8 s_jw = false := by decide +kernel
def s_jx : List Nat := [v_1,v_2,v_3,v_4,v_3d,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jx : nopt 8 s_jx = false := by decide +kernel
def s_jy : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jy : nopt 8 s_jy = false := by decide +kernel
def s_jz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_3e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_jz : nopt 8 s_jz = false := by decide +kernel
def s_k0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_28,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k0 : nopt 8 s_k0 = false := by decide +kernel
def s_k1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_3f,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k1 : nopt 8 s_k1 = false := by decide +kernel
def s_k2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k2 : nopt 8 s_k2 = false := by decide +kernel
def s_k3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k3 : nopt 8 s_k3 = false := by decide +kernel
def s_k4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_a,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k4 : nopt 8 s_k4 = false := by decide +kernel
def s_k5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k5 : nopt 8 s_k5 = false := by decide +kernel
def s_k6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_3h,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k6 : nopt 8 s_k6 = false := by decide +kernel
def s_k7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k7 : nopt 8 s_k7 = false := by decide +kernel
def s_k8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_3i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k8 : nopt 8 s_k8 = false := by decide +kernel
def s_k9 : List Nat := [v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_k9 : nopt 8 s_k9 = false := by decide +kernel
def s_ka : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ka : nopt 8 s_ka = false := by decide +kernel
def s_kb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kb : nopt 8 s_kb = false := by decide +kernel
def s_kc : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kc : nopt 8 s_kc = false := by decide +kernel
def s_kd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kd : nopt 8 s_kd = false := by decide +kernel
def s_ke : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ke : nopt 8 s_ke = false := by decide +kernel
def s_kf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kf : nopt 8 s_kf = false := by decide +kernel
def s_kg : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kg : nopt 8 s_kg = false := by decide +kernel
def s_kh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kh : nopt 8 s_kh = false := by decide +kernel
def s_ki : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ki : nopt 8 s_ki = false := by decide +kernel
def s_kj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kj : nopt 8 s_kj = false := by decide +kernel
def s_kk : List Nat := [v_3b,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kk : nopt 8 s_kk = false := by decide +kernel
def s_kl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_3c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kl : nopt 8 s_kl = false := by decide +kernel
def s_km : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_km : nopt 8 s_km = false := by decide +kernel
def s_kn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kn : nopt 8 s_kn = false := by decide +kernel
def s_ko : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ko : nopt 8 s_ko = false := by decide +kernel
def s_kp : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kp : nopt 8 s_kp = false := by decide +kernel
def s_kq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kq : nopt 8 s_kq = false := by decide +kernel
def s_kr : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kr : nopt 8 s_kr = false := by decide +kernel
def s_ks : List Nat := [v_1,v_2,v_3,v_4,v_3d,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ks : nopt 8 s_ks = false := by decide +kernel
def s_kt : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_3e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kt : nopt 8 s_kt = false := by decide +kernel
def s_ku : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ku : nopt 8 s_ku = false := by decide +kernel
def s_kv : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kv : nopt 8 s_kv = false := by decide +kernel
def s_kw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kw : nopt 8 s_kw = false := by decide +kernel
def s_kx : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kx : nopt 8 s_kx = false := by decide +kernel
def s_ky : List Nat := [v_1,v_2,v_3,v_4,v_5,v_3f,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ky : nopt 8 s_ky = false := by decide +kernel
def s_kz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_kz : nopt 8 s_kz = false := by decide +kernel
def s_l0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l0 : nopt 8 s_l0 = false := by decide +kernel
def s_l1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_a,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l1 : nopt 8 s_l1 = false := by decide +kernel
def s_l2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_7,v_a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l2 : nopt 8 s_l2 = false := by decide +kernel
def s_l3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_a,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l3 : nopt 8 s_l3 = false := by decide +kernel
def s_l4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_a,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l4 : nopt 8 s_l4 = false := by decide +kernel
def s_l5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_a,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l5 : nopt 8 s_l5 = false := by decide +kernel
def s_l6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_3h,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l6 : nopt 8 s_l6 = false := by decide +kernel
def s_l7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_3i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l7 : nopt 8 s_l7 = false := by decide +kernel
def s_l8 : List Nat := [v_1,v_3j,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l8 : nopt 8 s_l8 = false := by decide +kernel
def s_l9 : List Nat := [v_m,v_1,v_3j,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_l9 : nopt 8 s_l9 = false := by decide +kernel
def s_la : List Nat := [v_1,v_2,v_3j,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_la : nopt 8 s_la = false := by decide +kernel
def s_lb : List Nat := [v_1,v_2,v_3k,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lb : nopt 8 s_lb = false := by decide +kernel
def s_lc : List Nat := [v_m,v_1,v_2,v_3k,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lc : nopt 8 s_lc = false := by decide +kernel
def s_ld : List Nat := [v_1,v_2,v_3,v_3k,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ld : nopt 8 s_ld = false := by decide +kernel
def s_le : List Nat := [v_1,v_2,v_3,v_4,v_3l,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_le : nopt 8 s_le = false := by decide +kernel
def s_lf : List Nat := [v_m,v_1,v_2,v_3,v_4,v_3l,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lf : nopt 8 s_lf = false := by decide +kernel
def s_lg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_3l,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lg : nopt 8 s_lg = false := by decide +kernel
def s_lh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_3m,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lh : nopt 8 s_lh = false := by decide +kernel
def s_li : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_3m,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_li : nopt 8 s_li = false := by decide +kernel
def s_lj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_3m,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lj : nopt 8 s_lj = false := by decide +kernel
def s_lk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_3n,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lk : nopt 8 s_lk = false := by decide +kernel
def s_ll : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_3n,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ll : nopt 8 s_ll = false := by decide +kernel
def s_lm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3n,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lm : nopt 8 s_lm = false := by decide +kernel
def s_ln : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3o]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ln : nopt 8 s_ln = false := by decide +kernel
def s_lo : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3o]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lo : nopt 8 s_lo = false := by decide +kernel
def s_lp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_3o]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lp : nopt 8 s_lp = false := by decide +kernel
def s_lq : List Nat := [v_m,v_2,v_3,v_2b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lq : nopt 8 s_lq = false := by decide +kernel
def s_lr : List Nat := [v_m,v_1,v_2,v_3,v_2b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lr : nopt 8 s_lr = false := by decide +kernel
def s_ls : List Nat := [v_m,v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ls : nopt 8 s_ls = false := by decide +kernel
def s_lt : List Nat := [v_m,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lt : nopt 8 s_lt = false := by 
  apply noByIndex 7 42 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_lu : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lu : nopt 8 s_lu = false := by decide +kernel
def s_lv : List Nat := [v_m,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lv : nopt 8 s_lv = false := by decide +kernel
def s_lw : List Nat := [v_m,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lw : nopt 8 s_lw = false := by decide +kernel
def s_lx : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lx : nopt 8 s_lx = false := by decide +kernel
def s_ly : List Nat := [v_m,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ly : nopt 8 s_ly = false := by decide +kernel
def s_lz : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_lz : nopt 8 s_lz = false := by decide +kernel
def s_m0 : List Nat := [v_e,v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m0 : nopt 8 s_m0 = false := by decide +kernel
def s_m1 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m1 : nopt 8 s_m1 = false := by decide +kernel
def s_m2 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m2 : nopt 8 s_m2 = false := by decide +kernel
def s_m3 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m3 : nopt 8 s_m3 = false := by decide +kernel
def s_m4 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m4 : nopt 8 s_m4 = false := by decide +kernel
def s_m5 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m5 : nopt 8 s_m5 = false := by decide +kernel
def s_m6 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m6 : nopt 8 s_m6 = false := by decide +kernel
def s_m7 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m7 : nopt 8 s_m7 = false := by decide +kernel
def s_m8 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m8 : nopt 8 s_m8 = false := by decide +kernel
def s_m9 : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_m9 : nopt 8 s_m9 = false := by decide +kernel
def s_ma : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ma : nopt 8 s_ma = false := by decide +kernel
def s_mb : List Nat := [v_m,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mb : nopt 8 s_mb = false := by decide +kernel
def s_mc : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mc : nopt 8 s_mc = false := by decide +kernel
def s_md : List Nat := [v_2,v_3,v_4,v_2b,v_5,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_md : nopt 8 s_md = false := by decide +kernel
def s_me : List Nat := [v_2,v_3,v_4,v_2b,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_me : nopt 8 s_me = false := by decide +kernel
def s_mf : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mf : nopt 8 s_mf = false := by decide +kernel
def s_mg : List Nat := [v_2,v_3,v_4,v_2b,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mg : nopt 8 s_mg = false := by decide +kernel
def s_mh : List Nat := [v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mh : nopt 8 s_mh = false := by decide +kernel
def s_mi : List Nat := [v_1,v_2,v_3,v_2b,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mi : nopt 8 s_mi = false := by decide +kernel
def s_mj : List Nat := [v_1,v_3,v_4,v_2b,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mj : nopt 8 s_mj = false := by decide +kernel
def s_mk : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mk : nopt 8 s_mk = false := by decide +kernel
def s_ml : List Nat := [v_1,v_3,v_4,v_2b,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ml : nopt 8 s_ml = false := by decide +kernel
def s_mm : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mm : nopt 8 s_mm = false := by decide +kernel
def s_mn : List Nat := [v_1,v_2,v_3,v_2b,v_5,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mn : nopt 8 s_mn = false := by decide +kernel
def s_mo : List Nat := [v_1,v_2,v_3,v_2b,v_5,v_6,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mo : nopt 8 s_mo = false := by decide +kernel
def s_mp : List Nat := [v_e,v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mp : nopt 8 s_mp = false := by decide +kernel
def s_mq : List Nat := [v_1,v_2,v_3,v_2b,v_5,v_6,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mq : nopt 8 s_mq = false := by decide +kernel
def s_mr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_3p,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mr : nopt 8 s_mr = false := by decide +kernel
def s_ms : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_3q,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ms : nopt 8 s_ms = false := by decide +kernel
def s_mt : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3r,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mt : nopt 8 s_mt = false := by decide +kernel
def s_mu : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mu : nopt 8 s_mu = false := by decide +kernel
def s_mv : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mv : nopt 8 s_mv = false := by decide +kernel
def s_mw : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mw : nopt 8 s_mw = false := by decide +kernel
def s_mx : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mx : nopt 8 s_mx = false := by decide +kernel
def s_my : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_my : nopt 8 s_my = false := by decide +kernel
def s_mz : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_mz : nopt 8 s_mz = false := by decide +kernel
def s_n0 : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n0 : nopt 8 s_n0 = false := by decide +kernel
def s_n1 : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n1 : nopt 8 s_n1 = false := by decide +kernel
def s_n2 : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n2 : nopt 8 s_n2 = false := by decide +kernel
def s_n3 : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n3 : nopt 8 s_n3 = false := by decide +kernel
def s_n4 : List Nat := [v_1,v_2,v_3,v_4,v_2b,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n4 : nopt 8 s_n4 = false := by decide +kernel
def s_n5 : List Nat := [v_1,v_3s,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n5 : nopt 8 s_n5 = false := by decide +kernel
def s_n6 : List Nat := [v_1x,v_1,v_3s,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n6 : nopt 8 s_n6 = false := by decide +kernel
def s_n7 : List Nat := [v_1,v_2,v_3s,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n7 : nopt 8 s_n7 = false := by decide +kernel
def s_n8 : List Nat := [v_1,v_2,v_3t,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n8 : nopt 8 s_n8 = false := by decide +kernel
def s_n9 : List Nat := [v_1x,v_1,v_2,v_3t,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_n9 : nopt 8 s_n9 = false := by decide +kernel
def s_na : List Nat := [v_1,v_2,v_3,v_3t,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_na : nopt 8 s_na = false := by decide +kernel
def s_nb : List Nat := [v_1,v_2,v_3,v_3u,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nb : nopt 8 s_nb = false := by decide +kernel
def s_nc : List Nat := [v_1x,v_1,v_2,v_3,v_3u,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nc : nopt 8 s_nc = false := by decide +kernel
def s_nd : List Nat := [v_1,v_2,v_3,v_4,v_3u,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nd : nopt 8 s_nd = false := by decide +kernel
def s_ne : List Nat := [v_1,v_2,v_3,v_4,v_5,v_3v,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ne : nopt 8 s_ne = false := by decide +kernel
def s_nf : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_3v,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nf : nopt 8 s_nf = false := by decide +kernel
def s_ng : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_3v,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ng : nopt 8 s_ng = false := by decide +kernel
def s_nh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_3w,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nh : nopt 8 s_nh = false := by decide +kernel
def s_ni : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_3w,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ni : nopt 8 s_ni = false := by decide +kernel
def s_nj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3w,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nj : nopt 8 s_nj = false := by decide +kernel
def s_nk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3x]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nk : nopt 8 s_nk = false := by decide +kernel
def s_nl : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3x]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nl : nopt 8 s_nl = false := by decide +kernel
def s_nm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_3x]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nm : nopt 8 s_nm = false := by decide +kernel
def s_nn : List Nat := [v_1x,v_2,v_3,v_4,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nn : nopt 8 s_nn = false := by decide +kernel
def s_no : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_no : nopt 8 s_no = false := by decide +kernel
def s_np : List Nat := [v_1x,v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_np : nopt 8 s_np = false := by decide +kernel
def s_nq : List Nat := [v_1x,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nq : nopt 8 s_nq = false := by 
  apply noByIndex 7 47 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_nr : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nr : nopt 8 s_nr = false := by decide +kernel
def s_ns : List Nat := [v_1x,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ns : nopt 8 s_ns = false := by decide +kernel
def s_nt : List Nat := [v_1x,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nt : nopt 8 s_nt = false := by decide +kernel
def s_nu : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nu : nopt 8 s_nu = false := by decide +kernel
def s_nv : List Nat := [v_1x,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nv : nopt 8 s_nv = false := by decide +kernel
def s_nw : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nw : nopt 8 s_nw = false := by decide +kernel
def s_nx : List Nat := [v_e,v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nx : nopt 8 s_nx = false := by decide +kernel
def s_ny : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ny : nopt 8 s_ny = false := by decide +kernel
def s_nz : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_nz : nopt 8 s_nz = false := by decide +kernel
def s_o0 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_6,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o0 : nopt 8 s_o0 = false := by decide +kernel
def s_o1 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o1 : nopt 8 s_o1 = false := by decide +kernel
def s_o2 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o2 : nopt 8 s_o2 = false := by decide +kernel
def s_o3 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o3 : nopt 8 s_o3 = false := by decide +kernel
def s_o4 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o4 : nopt 8 s_o4 = false := by decide +kernel
def s_o5 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o5 : nopt 8 s_o5 = false := by decide +kernel
def s_o6 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o6 : nopt 8 s_o6 = false := by decide +kernel
def s_o7 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o7 : nopt 8 s_o7 = false := by decide +kernel
def s_o8 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o8 : nopt 8 s_o8 = false := by decide +kernel
def s_o9 : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_o9 : nopt 8 s_o9 = false := by decide +kernel
def s_oa : List Nat := [v_1x,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oa : nopt 8 s_oa = false := by decide +kernel
def s_ob : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ob : nopt 8 s_ob = false := by decide +kernel
def s_oc : List Nat := [v_2,v_3,v_4,v_5,v_n,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oc : nopt 8 s_oc = false := by decide +kernel
def s_od : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_od : nopt 8 s_od = false := by decide +kernel
def s_oe : List Nat := [v_2,v_3,v_4,v_5,v_n,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oe : nopt 8 s_oe = false := by decide +kernel
def s_of : List Nat := [v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_of : nopt 8 s_of = false := by decide +kernel
def s_og : List Nat := [v_1,v_2,v_3,v_4,v_n,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_og : nopt 8 s_og = false := by decide +kernel
def s_oh : List Nat := [v_1,v_3,v_4,v_5,v_n,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oh : nopt 8 s_oh = false := by decide +kernel
def s_oi : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oi : nopt 8 s_oi = false := by decide +kernel
def s_oj : List Nat := [v_1,v_3,v_4,v_5,v_n,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oj : nopt 8 s_oj = false := by decide +kernel
def s_ok : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ok : nopt 8 s_ok = false := by decide +kernel
def s_ol : List Nat := [v_1,v_2,v_3,v_4,v_n,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ol : nopt 8 s_ol = false := by decide +kernel
def s_om : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_om : nopt 8 s_om = false := by decide +kernel
def s_on : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_on : nopt 8 s_on = false := by decide +kernel
def s_oo : List Nat := [v_1,v_2,v_3,v_4,v_n,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oo : nopt 8 s_oo = false := by decide +kernel
def s_op : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_op : nopt 8 s_op = false := by decide +kernel
def s_oq : List Nat := [v_1,v_2,v_3,v_4,v_n,v_6,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oq : nopt 8 s_oq = false := by decide +kernel
def s_or : List Nat := [v_1,v_2,v_3,v_4,v_n,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_or : nopt 8 s_or = false := by decide +kernel
def s_os : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_os : nopt 8 s_os = false := by decide +kernel
def s_ot : List Nat := [v_1,v_2,v_3,v_4,v_n,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ot : nopt 8 s_ot = false := by decide +kernel
def s_ou : List Nat := [v_1,v_2,v_3,v_4,v_5,v_3y,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ou : nopt 8 s_ou = false := by decide +kernel
def s_ov : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_3y,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ov : nopt 8 s_ov = false := by decide +kernel
def s_ow : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_3y,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ow : nopt 8 s_ow = false := by decide +kernel
def s_ox : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_3z,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ox : nopt 8 s_ox = false := by decide +kernel
def s_oy : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_3e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oy : nopt 8 s_oy = false := by decide +kernel
def s_oz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_oz : nopt 8 s_oz = false := by decide +kernel
def s_p0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p0 : nopt 8 s_p0 = false := by decide +kernel
def s_p1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p1 : nopt 8 s_p1 = false := by decide +kernel
def s_p2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p2 : nopt 8 s_p2 = false := by decide +kernel
def s_p3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p3 : nopt 8 s_p3 = false := by decide +kernel
def s_p4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_n,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p4 : nopt 8 s_p4 = false := by decide +kernel
def s_p5 : List Nat := [v_1,v_2,v_40,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p5 : nopt 8 s_p5 = false := by decide +kernel
def s_p6 : List Nat := [v_1,v_2,v_3,v_4,v_41,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p6 : nopt 8 s_p6 = false := by decide +kernel
def s_p7 : List Nat := [v_1,v_2,v_3,v_4,v_42,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p7 : nopt 8 s_p7 = false := by decide +kernel
def s_p8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_43,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p8 : nopt 8 s_p8 = false := by decide +kernel
def s_p9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_44,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_p9 : nopt 8 s_p9 = false := by decide +kernel
def s_pa : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_45]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pa : nopt 8 s_pa = false := by decide +kernel
def s_pb : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_45]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pb : nopt 8 s_pb = false := by decide +kernel
def s_pc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_45]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pc : nopt 8 s_pc = false := by decide +kernel
def s_pd : List Nat := [v_1y,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pd : nopt 8 s_pd = false := by decide +kernel
def s_pe : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pe : nopt 8 s_pe = false := by decide +kernel
def s_pf : List Nat := [v_1y,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pf : nopt 8 s_pf = false := by decide +kernel
def s_pg : List Nat := [v_1y,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pg : nopt 8 s_pg = false := by decide +kernel
def s_ph : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ph : nopt 8 s_ph = false := by decide +kernel
def s_pi : List Nat := [v_1y,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pi : nopt 8 s_pi = false := by decide +kernel
def s_pj : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pj : nopt 8 s_pj = false := by decide +kernel
def s_pk : List Nat := [v_e,v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pk : nopt 8 s_pk = false := by decide +kernel
def s_pl : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pl : nopt 8 s_pl = false := by decide +kernel
def s_pm : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pm : nopt 8 s_pm = false := by decide +kernel
def s_pn : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pn : nopt 8 s_pn = false := by decide +kernel
def s_po : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_po : nopt 8 s_po = false := by decide +kernel
def s_pp : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pp : nopt 8 s_pp = false := by decide +kernel
def s_pq : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pq : nopt 8 s_pq = false := by decide +kernel
def s_pr : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pr : nopt 8 s_pr = false := by decide +kernel
def s_ps : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ps : nopt 8 s_ps = false := by decide +kernel
def s_pt : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pt : nopt 8 s_pt = false := by decide +kernel
def s_pu : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pu : nopt 8 s_pu = false := by decide +kernel
def s_pv : List Nat := [v_1y,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pv : nopt 8 s_pv = false := by decide +kernel
def s_pw : List Nat := [v_14,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pw : nopt 8 s_pw = false := by 
  apply noByIndex 7 46 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_px : List Nat := [v_2,v_3,v_4,v_2c,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_px : nopt 8 s_px = false := by 
  apply noByIndex 7 44 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_py : List Nat := [v_20,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_py : nopt 8 s_py = false := by 
  apply noByIndex 7 47 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_pz : List Nat := [v_2,v_3,v_4,v_5,v_15,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_pz : nopt 8 s_pz = false := by 
  apply noByIndex 7 47 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q0 : List Nat := [v_21,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q0 : nopt 8 s_q0 = false := by 
  apply noByIndex 7 43 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q1 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_37,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q1 : nopt 8 s_q1 = false := by 
  apply noByIndex 7 43 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q2 : List Nat := [v_22,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q2 : nopt 8 s_q2 = false := by 
  apply noByIndex 7 34 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q3 : List Nat := [v_3,v_4,v_5,v_9,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q3 : nopt 8 s_q3 = false := by 
  apply noByIndex 7 37 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q4 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q4 : nopt 8 s_q4 = false := by 
  apply noByIndex 7 68 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q5 : List Nat := [v_3,v_4,v_5,v_9,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q5 : nopt 8 s_q5 = false := by 
  apply noByIndex 7 65 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q6 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q6 : nopt 8 s_q6 = false := by 
  apply noByIndex 7 60 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q7 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q7 : nopt 8 s_q7 = false := by 
  apply noByIndex 7 59 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q8 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q8 : nopt 8 s_q8 = false := by 
  apply noByIndex 7 45 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_q9 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_10,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_q9 : nopt 8 s_q9 = false := by 
  apply noByIndex 7 43 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qa : List Nat := [v_2,v_3,v_4,v_5,v_2d,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qa : nopt 8 s_qa = false := by 
  apply noByIndex 7 46 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qb : List Nat := [v_2,v_3,v_4,v_5,v_9,v_3q,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qb : nopt 8 s_qb = false := by 
  apply noByIndex 7 42 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qc : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qc : nopt 8 s_qc = false := by 
  apply noByIndex 7 38 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qd : List Nat := [v_e,v_2,v_3,v_4,v_5,v_9,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qd : nopt 8 s_qd = false := by 
  apply noByIndex 7 65 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qe : List Nat := [v_e,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qe : nopt 8 s_qe = false := by 
  apply noByIndex 7 54 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qf : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qf : nopt 8 s_qf = false := by 
  apply noByIndex 7 35 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qg : List Nat := [v_2,v_3,v_4,v_5,v_9,v_3y,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qg : nopt 8 s_qg = false := by 
  apply noByIndex 7 46 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qh : List Nat := [v_2,v_3,v_4,v_5,v_9,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qh : nopt 8 s_qh = false := by 
  apply noByIndex 7 61 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qi : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qi : nopt 8 s_qi = false := by 
  apply noByIndex 7 51 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qj : List Nat := [v_2,v_3,v_4,v_27,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qj : nopt 8 s_qj = false := by 
  apply noByIndex 7 34 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qk : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qk : nopt 8 s_qk = false := by 
  apply noByIndex 7 63 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_ql : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ql : nopt 8 s_ql = false := by 
  apply noByIndex 7 49 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qm : List Nat := [v_1z,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qm : nopt 8 s_qm = false := by 
  apply noByIndex 7 44 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qn : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_46,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qn : nopt 8 s_qn = false := by 
  apply noByIndex 7 40 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qo : List Nat := [v_2,v_3,v_4,v_5,v_29,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qo : nopt 8 s_qo = false := by 
  apply noByIndex 7 34 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qp : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qp : nopt 8 s_qp = false := by 
  apply noByIndex 7 58 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qq : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qq : nopt 8 s_qq = false := by 
  apply noByIndex 7 44 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qr : List Nat := [v_2,v_3,v_4,v_5,v_9,v_2a,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qr : nopt 8 s_qr = false := by 
  apply noByIndex 7 36 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qs : List Nat := [v_2,v_3,v_4,v_5,v_9,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qs : nopt 8 s_qs = false := by 
  apply noByIndex 7 35 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qt : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qt : nopt 8 s_qt = false := by 
  apply noByIndex 7 65 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qu : List Nat := [v_2,v_3,v_4,v_5,v_9,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qu : nopt 8 s_qu = false := by 
  apply noByIndex 7 61 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qv : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qv : nopt 8 s_qv = false := by 
  apply noByIndex 7 53 _ (by decide +kernel) (by decide +kernel)
  intro j
  fin_cases j <;> decide +kernel
def s_qw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qw : nopt 8 s_qw = false := by decide +kernel
def s_qx : List Nat := [v_1,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qx : nopt 8 s_qx = false := by decide +kernel
def s_qy : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qy : nopt 8 s_qy = false := by decide +kernel
def s_qz : List Nat := [v_2,v_3,v_4,v_5,v_9,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_qz : nopt 8 s_qz = false := by decide +kernel
def s_r0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r0 : nopt 8 s_r0 = false := by decide +kernel
def s_r1 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r1 : nopt 8 s_r1 = false := by decide +kernel
def s_r2 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r2 : nopt 8 s_r2 = false := by decide +kernel
def s_r3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r3 : nopt 8 s_r3 = false := by decide +kernel
def s_r4 : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r4 : nopt 8 s_r4 = false := by decide +kernel
def s_r5 : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r5 : nopt 8 s_r5 = false := by decide +kernel
def s_r6 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r6 : nopt 8 s_r6 = false := by decide +kernel
def s_r7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r7 : nopt 8 s_r7 = false := by decide +kernel
def s_r8 : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r8 : nopt 8 s_r8 = false := by decide +kernel
def s_r9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_37,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_r9 : nopt 8 s_r9 = false := by decide +kernel
def s_ra : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ra : nopt 8 s_ra = false := by decide +kernel
def s_rb : List Nat := [v_1,v_3,v_4,v_5,v_9,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rb : nopt 8 s_rb = false := by decide +kernel
def s_rc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rc : nopt 8 s_rc = false := by decide +kernel
def s_rd : List Nat := [v_1,v_3,v_4,v_5,v_9,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rd : nopt 8 s_rd = false := by decide +kernel
def s_re : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_re : nopt 8 s_re = false := by decide +kernel
def s_rf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rf : nopt 8 s_rf = false := by decide +kernel
def s_rg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rg : nopt 8 s_rg = false := by decide +kernel
def s_rh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_10,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rh : nopt 8 s_rh = false := by decide +kernel
def s_ri : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ri : nopt 8 s_ri = false := by decide +kernel
def s_rj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_3q,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rj : nopt 8 s_rj = false := by decide +kernel
def s_rk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rk : nopt 8 s_rk = false := by decide +kernel
def s_rl : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_9,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rl : nopt 8 s_rl = false := by decide +kernel
def s_rm : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rm : nopt 8 s_rm = false := by decide +kernel
def s_rn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rn : nopt 8 s_rn = false := by decide +kernel
def s_ro : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_3y,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ro : nopt 8 s_ro = false := by decide +kernel
def s_rp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rp : nopt 8 s_rp = false := by decide +kernel
def s_rq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rq : nopt 8 s_rq = false := by decide +kernel
def s_rr : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rr : nopt 8 s_rr = false := by decide +kernel
def s_rs : List Nat := [v_1,v_2,v_3,v_4,v_9,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rs : nopt 8 s_rs = false := by decide +kernel
def s_rt : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rt : nopt 8 s_rt = false := by decide +kernel
def s_ru : List Nat := [v_1,v_2,v_3,v_4,v_9,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ru : nopt 8 s_ru = false := by decide +kernel
def s_rv : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rv : nopt 8 s_rv = false := by decide +kernel
def s_rw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_46,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rw : nopt 8 s_rw = false := by decide +kernel
def s_rx : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rx : nopt 8 s_rx = false := by decide +kernel
def s_ry : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ry : nopt 8 s_ry = false := by decide +kernel
def s_rz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_rz : nopt 8 s_rz = false := by decide +kernel
def s_s0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_2a,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s0 : nopt 8 s_s0 = false := by decide +kernel
def s_s1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s1 : nopt 8 s_s1 = false := by decide +kernel
def s_s2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s2 : nopt 8 s_s2 = false := by decide +kernel
def s_s3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s3 : nopt 8 s_s3 = false := by decide +kernel
def s_s4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s4 : nopt 8 s_s4 = false := by decide +kernel
def s_s5 : List Nat := [v_14,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s5 : nopt 8 s_s5 = false := by decide +kernel
def s_s6 : List Nat := [v_2,v_3,v_4,v_2c,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s6 : nopt 8 s_s6 = false := by decide +kernel
def s_s7 : List Nat := [v_20,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s7 : nopt 8 s_s7 = false := by decide +kernel
def s_s8 : List Nat := [v_2,v_3,v_4,v_5,v_15,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s8 : nopt 8 s_s8 = false := by decide +kernel
def s_s9 : List Nat := [v_21,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_s9 : nopt 8 s_s9 = false := by decide +kernel
def s_sa : List Nat := [v_2,v_3,v_4,v_5,v_9,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sa : nopt 8 s_sa = false := by decide +kernel
def s_sb : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sb : nopt 8 s_sb = false := by decide +kernel
def s_sc : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_37,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sc : nopt 8 s_sc = false := by decide +kernel
def s_sd : List Nat := [v_22,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sd : nopt 8 s_sd = false := by decide +kernel
def s_se : List Nat := [v_3,v_4,v_5,v_6,v_9,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_se : nopt 8 s_se = false := by decide +kernel
def s_sf : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sf : nopt 8 s_sf = false := by decide +kernel
def s_sg : List Nat := [v_3,v_4,v_5,v_6,v_9,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sg : nopt 8 s_sg = false := by decide +kernel
def s_sh : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sh : nopt 8 s_sh = false := by decide +kernel
def s_si : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_si : nopt 8 s_si = false := by decide +kernel
def s_sj : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sj : nopt 8 s_sj = false := by decide +kernel
def s_sk : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_10,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sk : nopt 8 s_sk = false := by decide +kernel
def s_sl : List Nat := [v_2,v_3,v_4,v_5,v_2d,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sl : nopt 8 s_sl = false := by decide +kernel
def s_sm : List Nat := [v_2,v_3,v_4,v_5,v_9,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sm : nopt 8 s_sm = false := by decide +kernel
def s_sn : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sn : nopt 8 s_sn = false := by decide +kernel
def s_so : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_3q,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_so : nopt 8 s_so = false := by decide +kernel
def s_sp : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sp : nopt 8 s_sp = false := by decide +kernel
def s_sq : List Nat := [v_e,v_2,v_3,v_4,v_5,v_6,v_9,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sq : nopt 8 s_sq = false := by decide +kernel
def s_sr : List Nat := [v_e,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sr : nopt 8 s_sr = false := by decide +kernel
def s_ss : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ss : nopt 8 s_ss = false := by decide +kernel
def s_st : List Nat := [v_2,v_3,v_4,v_5,v_9,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_st : nopt 8 s_st = false := by decide +kernel
def s_su : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_su : nopt 8 s_su = false := by decide +kernel
def s_sv : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_3y,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sv : nopt 8 s_sv = false := by decide +kernel
def s_sw : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sw : nopt 8 s_sw = false := by decide +kernel
def s_sx : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sx : nopt 8 s_sx = false := by decide +kernel
def s_sy : List Nat := [v_2,v_3,v_4,v_27,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sy : nopt 8 s_sy = false := by decide +kernel
def s_sz : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_sz : nopt 8 s_sz = false := by decide +kernel
def s_t0 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t0 : nopt 8 s_t0 = false := by decide +kernel
def s_t1 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t1 : nopt 8 s_t1 = false := by decide +kernel
def s_t2 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t2 : nopt 8 s_t2 = false := by decide +kernel
def s_t3 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t3 : nopt 8 s_t3 = false := by decide +kernel
def s_t4 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t4 : nopt 8 s_t4 = false := by decide +kernel
def s_t5 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t5 : nopt 8 s_t5 = false := by decide +kernel
def s_t6 : List Nat := [v_2,v_3,v_4,v_5,v_29,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t6 : nopt 8 s_t6 = false := by decide +kernel
def s_t7 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t7 : nopt 8 s_t7 = false := by decide +kernel
def s_t8 : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t8 : nopt 8 s_t8 = false := by decide +kernel
def s_t9 : List Nat := [v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_t9 : nopt 8 s_t9 = false := by decide +kernel
def s_ta : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ta : nopt 8 s_ta = false := by decide +kernel
def s_tb : List Nat := [v_1z,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tb : nopt 8 s_tb = false := by decide +kernel
def s_tc : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_46,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tc : nopt 8 s_tc = false := by decide +kernel
def s_td : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_td : nopt 8 s_td = false := by decide +kernel
def s_te : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_te : nopt 8 s_te = false := by decide +kernel
def s_tf : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_2a,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tf : nopt 8 s_tf = false := by decide +kernel
def s_tg : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tg : nopt 8 s_tg = false := by decide +kernel
def s_th : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_th : nopt 8 s_th = false := by decide +kernel
def s_ti : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ti : nopt 8 s_ti = false := by decide +kernel
def s_tj : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tj : nopt 8 s_tj = false := by decide +kernel
def s_tk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tk : nopt 8 s_tk = false := by decide +kernel
def s_tl : List Nat := [v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tl : nopt 8 s_tl = false := by decide +kernel
def s_tm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tm : nopt 8 s_tm = false := by decide +kernel
def s_tn : List Nat := [v_1,v_3,v_4,v_5,v_6,v_9,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tn : nopt 8 s_tn = false := by decide +kernel
def s_to : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_to : nopt 8 s_to = false := by decide +kernel
def s_tp : List Nat := [v_1,v_3,v_4,v_5,v_6,v_9,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tp : nopt 8 s_tp = false := by decide +kernel
def s_tq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tq : nopt 8 s_tq = false := by decide +kernel
def s_tr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tr : nopt 8 s_tr = false := by decide +kernel
def s_ts : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ts : nopt 8 s_ts = false := by decide +kernel
def s_tt : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tt : nopt 8 s_tt = false := by decide +kernel
def s_tu : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tu : nopt 8 s_tu = false := by decide +kernel
def s_tv : List Nat := [v_1,v_2,v_3,v_4,v_6,v_9,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tv : nopt 8 s_tv = false := by decide +kernel
def s_tw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tw : nopt 8 s_tw = false := by decide +kernel
def s_tx : List Nat := [v_1,v_2,v_3,v_4,v_6,v_9,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tx : nopt 8 s_tx = false := by decide +kernel
def s_ty : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ty : nopt 8 s_ty = false := by decide +kernel
def s_tz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_tz : nopt 8 s_tz = false := by decide +kernel
def s_u0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u0 : nopt 8 s_u0 = false := by decide +kernel
def s_u1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_9,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u1 : nopt 8 s_u1 = false := by decide +kernel
def s_u2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_46,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u2 : nopt 8 s_u2 = false := by decide +kernel
def s_u3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u3 : nopt 8 s_u3 = false := by decide +kernel
def s_u4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u4 : nopt 8 s_u4 = false := by decide +kernel
def s_u5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u5 : nopt 8 s_u5 = false := by decide +kernel
def s_u6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_9,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u6 : nopt 8 s_u6 = false := by decide +kernel
def s_u7 : List Nat := [v_1,v_47,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u7 : nopt 8 s_u7 = false := by decide +kernel
def s_u8 : List Nat := [v_1z,v_1,v_47,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u8 : nopt 8 s_u8 = false := by decide +kernel
def s_u9 : List Nat := [v_1,v_2,v_47,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_u9 : nopt 8 s_u9 = false := by decide +kernel
def s_ua : List Nat := [v_1,v_2,v_48,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ua : nopt 8 s_ua = false := by decide +kernel
def s_ub : List Nat := [v_1z,v_1,v_2,v_48,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ub : nopt 8 s_ub = false := by decide +kernel
def s_uc : List Nat := [v_1,v_2,v_3,v_48,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uc : nopt 8 s_uc = false := by decide +kernel
def s_ud : List Nat := [v_1,v_2,v_3,v_49,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ud : nopt 8 s_ud = false := by decide +kernel
def s_ue : List Nat := [v_1z,v_1,v_2,v_3,v_49,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ue : nopt 8 s_ue = false := by decide +kernel
def s_uf : List Nat := [v_1,v_2,v_3,v_4,v_49,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uf : nopt 8 s_uf = false := by decide +kernel
def s_ug : List Nat := [v_1,v_2,v_3,v_4,v_4a,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ug : nopt 8 s_ug = false := by decide +kernel
def s_uh : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_4a,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uh : nopt 8 s_uh = false := by decide +kernel
def s_ui : List Nat := [v_1,v_2,v_3,v_4,v_5,v_4a,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ui : nopt 8 s_ui = false := by decide +kernel
def s_uj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_4b,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uj : nopt 8 s_uj = false := by decide +kernel
def s_uk : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_4b,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uk : nopt 8 s_uk = false := by decide +kernel
def s_ul : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4b,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ul : nopt 8 s_ul = false := by decide +kernel
def s_um : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_um : nopt 8 s_um = false := by decide +kernel
def s_un : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_un : nopt 8 s_un = false := by decide +kernel
def s_uo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_4c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uo : nopt 8 s_uo = false := by decide +kernel
def s_up : List Nat := [v_1z,v_2,v_3,v_4,v_5,v_6,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_up : nopt 8 s_up = false := by decide +kernel
def s_uq : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uq : nopt 8 s_uq = false := by decide +kernel
def s_ur : List Nat := [v_1z,v_2,v_3,v_4,v_5,v_6,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ur : nopt 8 s_ur = false := by decide +kernel
def s_us : List Nat := [v_1z,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_us : nopt 8 s_us = false := by decide +kernel
def s_ut : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ut : nopt 8 s_ut = false := by decide +kernel
def s_uu : List Nat := [v_1z,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uu : nopt 8 s_uu = false := by decide +kernel
def s_uv : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uv : nopt 8 s_uv = false := by decide +kernel
def s_uw : List Nat := [v_1z,v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uw : nopt 8 s_uw = false := by decide +kernel
def s_ux : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ux : nopt 8 s_ux = false := by decide +kernel
def s_uy : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uy : nopt 8 s_uy = false := by decide +kernel
def s_uz : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_uz : nopt 8 s_uz = false := by decide +kernel
def s_v0 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v0 : nopt 8 s_v0 = false := by decide +kernel
def s_v1 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v1 : nopt 8 s_v1 = false := by decide +kernel
def s_v2 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v2 : nopt 8 s_v2 = false := by decide +kernel
def s_v3 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v3 : nopt 8 s_v3 = false := by decide +kernel
def s_v4 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v4 : nopt 8 s_v4 = false := by decide +kernel
def s_v5 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v5 : nopt 8 s_v5 = false := by decide +kernel
def s_v6 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v6 : nopt 8 s_v6 = false := by decide +kernel
def s_v7 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v7 : nopt 8 s_v7 = false := by decide +kernel
def s_v8 : List Nat := [v_1z,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v8 : nopt 8 s_v8 = false := by decide +kernel
def s_v9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_v9 : nopt 8 s_v9 = false := by decide +kernel
def s_va : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_va : nopt 8 s_va = false := by decide +kernel
def s_vb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vb : nopt 8 s_vb = false := by decide +kernel
def s_vc : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vc : nopt 8 s_vc = false := by decide +kernel
def s_vd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_o,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vd : nopt 8 s_vd = false := by decide +kernel
def s_ve : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_o,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ve : nopt 8 s_ve = false := by decide +kernel
def s_vf : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_o]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vf : nopt 8 s_vf = false := by decide +kernel
def s_vg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vg : nopt 8 s_vg = false := by decide +kernel
def s_vh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_o,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vh : nopt 8 s_vh = false := by decide +kernel
def s_vi : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_o,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vi : nopt 8 s_vi = false := by decide +kernel
def s_vj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_o,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vj : nopt 8 s_vj = false := by decide +kernel
def s_vk : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_o,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vk : nopt 8 s_vk = false := by decide +kernel
def s_vl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_o,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vl : nopt 8 s_vl = false := by decide +kernel
def s_vm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_o,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vm : nopt 8 s_vm = false := by decide +kernel
def s_vn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_o,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vn : nopt 8 s_vn = false := by decide +kernel
def s_vo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_o,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vo : nopt 8 s_vo = false := by decide +kernel
def s_vp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_o,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vp : nopt 8 s_vp = false := by decide +kernel
def s_vq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_o,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vq : nopt 8 s_vq = false := by decide +kernel
def s_vr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_o,v_3i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vr : nopt 8 s_vr = false := by decide +kernel
def s_vs : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_3a]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vs : nopt 8 s_vs = false := by decide +kernel
def s_vt : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vt : nopt 8 s_vt = false := by decide +kernel
def s_vu : List Nat := [v_1,v_3,v_4,v_2c,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vu : nopt 8 s_vu = false := by decide +kernel
def s_vv : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vv : nopt 8 s_vv = false := by decide +kernel
def s_vw : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vw : nopt 8 s_vw = false := by decide +kernel
def s_vx : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vx : nopt 8 s_vx = false := by decide +kernel
def s_vy : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vy : nopt 8 s_vy = false := by decide +kernel
def s_vz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_vz : nopt 8 s_vz = false := by decide +kernel
def s_w0 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w0 : nopt 8 s_w0 = false := by decide +kernel
def s_w1 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w1 : nopt 8 s_w1 = false := by decide +kernel
def s_w2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w2 : nopt 8 s_w2 = false := by decide +kernel
def s_w3 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w3 : nopt 8 s_w3 = false := by decide +kernel
def s_w4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_b,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w4 : nopt 8 s_w4 = false := by decide +kernel
def s_w5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w5 : nopt 8 s_w5 = false := by decide +kernel
def s_w6 : List Nat := [v_1,v_2,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w6 : nopt 8 s_w6 = false := by decide +kernel
def s_w7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w7 : nopt 8 s_w7 = false := by decide +kernel
def s_w8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_1h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w8 : nopt 8 s_w8 = false := by decide +kernel
def s_w9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_w9 : nopt 8 s_w9 = false := by decide +kernel
def s_wa : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wa : nopt 8 s_wa = false := by decide +kernel
def s_wb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2f,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wb : nopt 8 s_wb = false := by decide +kernel
def s_wc : List Nat := [v_4d,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wc : nopt 8 s_wc = false := by decide +kernel
def s_wd : List Nat := [v_4d,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wd : nopt 8 s_wd = false := by decide +kernel
def s_we : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_4e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_we : nopt 8 s_we = false := by decide +kernel
def s_wf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wf : nopt 8 s_wf = false := by decide +kernel
def s_wg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wg : nopt 8 s_wg = false := by decide +kernel
def s_wh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wh : nopt 8 s_wh = false := by decide +kernel
def s_wi : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_g,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wi : nopt 8 s_wi = false := by decide +kernel
def s_wj : List Nat := [v_1,v_2,v_3,v_4,v_4f,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wj : nopt 8 s_wj = false := by decide +kernel
def s_wk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wk : nopt 8 s_wk = false := by decide +kernel
def s_wl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_4g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wl : nopt 8 s_wl = false := by decide +kernel
def s_wm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_28,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wm : nopt 8 s_wm = false := by decide +kernel
def s_wn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_4h,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wn : nopt 8 s_wn = false := by decide +kernel
def s_wo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wo : nopt 8 s_wo = false := by decide +kernel
def s_wp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_4i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wp : nopt 8 s_wp = false := by decide +kernel
def s_wq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4j,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wq : nopt 8 s_wq = false := by decide +kernel
def s_wr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wr : nopt 8 s_wr = false := by decide +kernel
def s_ws : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ws : nopt 8 s_ws = false := by decide +kernel
def s_wt : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_c,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wt : nopt 8 s_wt = false := by decide +kernel
def s_wu : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wu : nopt 8 s_wu = false := by decide +kernel
def s_wv : List Nat := [v_1,v_3,v_4,v_2c,v_5,v_6,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wv : nopt 8 s_wv = false := by decide +kernel
def s_ww : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ww : nopt 8 s_ww = false := by decide +kernel
def s_wx : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wx : nopt 8 s_wx = false := by decide +kernel
def s_wy : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wy : nopt 8 s_wy = false := by decide +kernel
def s_wz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_wz : nopt 8 s_wz = false := by decide +kernel
def s_x0 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x0 : nopt 8 s_x0 = false := by decide +kernel
def s_x1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_c,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x1 : nopt 8 s_x1 = false := by decide +kernel
def s_x2 : List Nat := [v_4d,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x2 : nopt 8 s_x2 = false := by decide +kernel
def s_x3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_4e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x3 : nopt 8 s_x3 = false := by decide +kernel
def s_x4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x4 : nopt 8 s_x4 = false := by decide +kernel
def s_x5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x5 : nopt 8 s_x5 = false := by decide +kernel
def s_x6 : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x6 : nopt 8 s_x6 = false := by decide +kernel
def s_x7 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x7 : nopt 8 s_x7 = false := by decide +kernel
def s_x8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x8 : nopt 8 s_x8 = false := by decide +kernel
def s_x9 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_x9 : nopt 8 s_x9 = false := by decide +kernel
def s_xa : List Nat := [v_1,v_2,v_3,v_4,v_4f,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xa : nopt 8 s_xa = false := by decide +kernel
def s_xb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_4g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xb : nopt 8 s_xb = false := by decide +kernel
def s_xc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xc : nopt 8 s_xc = false := by decide +kernel
def s_xd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xd : nopt 8 s_xd = false := by decide +kernel
def s_xe : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xe : nopt 8 s_xe = false := by decide +kernel
def s_xf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xf : nopt 8 s_xf = false := by decide +kernel
def s_xg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_4h,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xg : nopt 8 s_xg = false := by decide +kernel
def s_xh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_4i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xh : nopt 8 s_xh = false := by decide +kernel
def s_xi : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_7,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xi : nopt 8 s_xi = false := by decide +kernel
def s_xj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xj : nopt 8 s_xj = false := by decide +kernel
def s_xk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xk : nopt 8 s_xk = false := by decide +kernel
def s_xl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_c]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xl : nopt 8 s_xl = false := by decide +kernel
def s_xm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4j,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xm : nopt 8 s_xm = false := by decide +kernel
def s_xn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xn : nopt 8 s_xn = false := by decide +kernel
def s_xo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xo : nopt 8 s_xo = false := by decide +kernel
def s_xp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_c,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xp : nopt 8 s_xp = false := by decide +kernel
def s_xq : List Nat := [v_4l,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xq : nopt 8 s_xq = false := by decide +kernel
def s_xr : List Nat := [v_14,v_4l,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xr : nopt 8 s_xr = false := by decide +kernel
def s_xs : List Nat := [v_1,v_4l,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xs : nopt 8 s_xs = false := by decide +kernel
def s_xt : List Nat := [v_1,v_2,v_4,v_4m,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xt : nopt 8 s_xt = false := by decide +kernel
def s_xu : List Nat := [v_14,v_1,v_2,v_4,v_4m,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xu : nopt 8 s_xu = false := by decide +kernel
def s_xv : List Nat := [v_1,v_2,v_3,v_4,v_4m,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xv : nopt 8 s_xv = false := by decide +kernel
def s_xw : List Nat := [v_1,v_2,v_3,v_4,v_4n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xw : nopt 8 s_xw = false := by decide +kernel
def s_xx : List Nat := [v_14,v_1,v_2,v_3,v_4,v_4n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xx : nopt 8 s_xx = false := by decide +kernel
def s_xy : List Nat := [v_1,v_2,v_3,v_4,v_5,v_4n,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xy : nopt 8 s_xy = false := by decide +kernel
def s_xz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_4o,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_xz : nopt 8 s_xz = false := by decide +kernel
def s_y0 : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_4o,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y0 : nopt 8 s_y0 = false := by decide +kernel
def s_y1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4o,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y1 : nopt 8 s_y1 = false := by decide +kernel
def s_y2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4p,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y2 : nopt 8 s_y2 = false := by decide +kernel
def s_y3 : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_4p,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y3 : nopt 8 s_y3 = false := by decide +kernel
def s_y4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4p,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y4 : nopt 8 s_y4 = false := by decide +kernel
def s_y5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4q]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y5 : nopt 8 s_y5 = false := by decide +kernel
def s_y6 : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4q]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y6 : nopt 8 s_y6 = false := by decide +kernel
def s_y7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_4q]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y7 : nopt 8 s_y7 = false := by decide +kernel
def s_y8 : List Nat := [v_14,v_1,v_3,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y8 : nopt 8 s_y8 = false := by decide +kernel
def s_y9 : List Nat := [v_14,v_1,v_2,v_3,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_y9 : nopt 8 s_y9 = false := by decide +kernel
def s_ya : List Nat := [v_14,v_1,v_3,v_4,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ya : nopt 8 s_ya = false := by decide +kernel
def s_yb : List Nat := [v_14,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yb : nopt 8 s_yb = false := by decide +kernel
def s_yc : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yc : nopt 8 s_yc = false := by decide +kernel
def s_yd : List Nat := [v_14,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yd : nopt 8 s_yd = false := by decide +kernel
def s_ye : List Nat := [v_e,v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ye : nopt 8 s_ye = false := by decide +kernel
def s_yf : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yf : nopt 8 s_yf = false := by decide +kernel
def s_yg : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yg : nopt 8 s_yg = false := by decide +kernel
def s_yh : List Nat := [v_14,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yh : nopt 8 s_yh = false := by decide +kernel
def s_yi : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yi : nopt 8 s_yi = false := by decide +kernel
def s_yj : List Nat := [v_14,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yj : nopt 8 s_yj = false := by decide +kernel
def s_yk : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yk : nopt 8 s_yk = false := by decide +kernel
def s_yl : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yl : nopt 8 s_yl = false := by decide +kernel
def s_ym : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ym : nopt 8 s_ym = false := by decide +kernel
def s_yn : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yn : nopt 8 s_yn = false := by decide +kernel
def s_yo : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yo : nopt 8 s_yo = false := by decide +kernel
def s_yp : List Nat := [v_14,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yp : nopt 8 s_yp = false := by decide +kernel
def s_yq : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yq : nopt 8 s_yq = false := by decide +kernel
def s_yr : List Nat := [v_1,v_3,v_4,v_2c,v_5,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yr : nopt 8 s_yr = false := by decide +kernel
def s_ys : List Nat := [v_1,v_3,v_4,v_2c,v_5,v_6,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ys : nopt 8 s_ys = false := by decide +kernel
def s_yt : List Nat := [v_1,v_3,v_4,v_2c,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yt : nopt 8 s_yt = false := by decide +kernel
def s_yu : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yu : nopt 8 s_yu = false := by decide +kernel
def s_yv : List Nat := [v_1,v_3,v_4,v_2c,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yv : nopt 8 s_yv = false := by decide +kernel
def s_yw : List Nat := [v_1,v_2,v_3,v_2c,v_5,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yw : nopt 8 s_yw = false := by decide +kernel
def s_yx : List Nat := [v_1,v_2,v_3,v_2c,v_5,v_6,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yx : nopt 8 s_yx = false := by decide +kernel
def s_yy : List Nat := [v_e,v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yy : nopt 8 s_yy = false := by decide +kernel
def s_yz : List Nat := [v_1,v_2,v_3,v_2c,v_5,v_6,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_yz : nopt 8 s_yz = false := by decide +kernel
def s_z0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_4r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z0 : nopt 8 s_z0 = false := by decide +kernel
def s_z1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4s,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z1 : nopt 8 s_z1 = false := by decide +kernel
def s_z2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z2 : nopt 8 s_z2 = false := by decide +kernel
def s_z3 : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z3 : nopt 8 s_z3 = false := by decide +kernel
def s_z4 : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z4 : nopt 8 s_z4 = false := by decide +kernel
def s_z5 : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z5 : nopt 8 s_z5 = false := by decide +kernel
def s_z6 : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z6 : nopt 8 s_z6 = false := by decide +kernel
def s_z7 : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z7 : nopt 8 s_z7 = false := by decide +kernel
def s_z8 : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z8 : nopt 8 s_z8 = false := by decide +kernel
def s_z9 : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_z9 : nopt 8 s_z9 = false := by decide +kernel
def s_za : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_za : nopt 8 s_za = false := by decide +kernel
def s_zb : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zb : nopt 8 s_zb = false := by decide +kernel
def s_zc : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zc : nopt 8 s_zc = false := by decide +kernel
def s_zd : List Nat := [v_1,v_2,v_3,v_4,v_2c,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zd : nopt 8 s_zd = false := by decide +kernel
def s_ze : List Nat := [v_4u,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_ze : nopt 8 s_ze = false := by decide +kernel
def s_zf : List Nat := [v_20,v_4u,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zf : nopt 8 s_zf = false := by decide +kernel
def s_zg : List Nat := [v_1,v_4u,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zg : nopt 8 s_zg = false := by decide +kernel
def s_zh : List Nat := [v_1,v_2,v_4v,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zh : nopt 8 s_zh = false := by decide +kernel
def s_zi : List Nat := [v_20,v_1,v_2,v_4v,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zi : nopt 8 s_zi = false := by decide +kernel
def s_zj : List Nat := [v_1,v_2,v_3,v_4v,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zj : nopt 8 s_zj = false := by decide +kernel
def s_zk : List Nat := [v_1,v_2,v_3,v_4w,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zk : nopt 8 s_zk = false := by decide +kernel
def s_zl : List Nat := [v_20,v_1,v_2,v_3,v_4w,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zl : nopt 8 s_zl = false := by decide +kernel
def s_zm : List Nat := [v_1,v_2,v_3,v_4,v_4w,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zm : nopt 8 s_zm = false := by decide +kernel
def s_zn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_4x,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zn : nopt 8 s_zn = false := by decide +kernel
def s_zo : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_4x,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zo : nopt 8 s_zo = false := by decide +kernel
def s_zp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4x,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zp : nopt 8 s_zp = false := by decide +kernel
def s_zq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_4y,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zq : nopt 8 s_zq = false := by decide +kernel
def s_zr : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_4y,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zr : nopt 8 s_zr = false := by decide +kernel
def s_zs : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4y,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zs : nopt 8 s_zs = false := by decide +kernel
def s_zt : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4z]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zt : nopt 8 s_zt = false := by decide +kernel
def s_zu : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_4z]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zu : nopt 8 s_zu = false := by decide +kernel
def s_zv : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_4z]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zv : nopt 8 s_zv = false := by decide +kernel
def s_zw : List Nat := [v_20,v_1,v_3,v_4,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zw : nopt 8 s_zw = false := by decide +kernel
def s_zx : List Nat := [v_20,v_1,v_2,v_3,v_4,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zx : nopt 8 s_zx = false := by decide +kernel
def s_zy : List Nat := [v_20,v_1,v_3,v_4,v_5,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zy : nopt 8 s_zy = false := by decide +kernel
def s_zz : List Nat := [v_20,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_zz : nopt 8 s_zz = false := by decide +kernel
def s_100 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_100 : nopt 8 s_100 = false := by decide +kernel
def s_101 : List Nat := [v_20,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_101 : nopt 8 s_101 = false := by decide +kernel
def s_102 : List Nat := [v_e,v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_102 : nopt 8 s_102 = false := by decide +kernel
def s_103 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_103 : nopt 8 s_103 = false := by decide +kernel
def s_104 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_104 : nopt 8 s_104 = false := by decide +kernel
def s_105 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_105 : nopt 8 s_105 = false := by decide +kernel
def s_106 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_6,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_106 : nopt 8 s_106 = false := by decide +kernel
def s_107 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_107 : nopt 8 s_107 = false := by decide +kernel
def s_108 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_108 : nopt 8 s_108 = false := by decide +kernel
def s_109 : List Nat := [v_20,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_109 : nopt 8 s_109 = false := by decide +kernel
def s_10a : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10a : nopt 8 s_10a = false := by decide +kernel
def s_10b : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10b : nopt 8 s_10b = false := by decide +kernel
def s_10c : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10c : nopt 8 s_10c = false := by decide +kernel
def s_10d : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10d : nopt 8 s_10d = false := by decide +kernel
def s_10e : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10e : nopt 8 s_10e = false := by decide +kernel
def s_10f : List Nat := [v_20,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10f : nopt 8 s_10f = false := by decide +kernel
def s_10g : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10g : nopt 8 s_10g = false := by decide +kernel
def s_10h : List Nat := [v_1,v_3,v_4,v_5,v_15,v_6,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10h : nopt 8 s_10h = false := by decide +kernel
def s_10i : List Nat := [v_1,v_3,v_4,v_5,v_15,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10i : nopt 8 s_10i = false := by decide +kernel
def s_10j : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10j : nopt 8 s_10j = false := by decide +kernel
def s_10k : List Nat := [v_1,v_3,v_4,v_5,v_15,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10k : nopt 8 s_10k = false := by decide +kernel
def s_10l : List Nat := [v_1,v_2,v_3,v_4,v_15,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10l : nopt 8 s_10l = false := by decide +kernel
def s_10m : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10m : nopt 8 s_10m = false := by decide +kernel
def s_10n : List Nat := [v_1,v_2,v_3,v_4,v_15,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10n : nopt 8 s_10n = false := by decide +kernel
def s_10o : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10o : nopt 8 s_10o = false := by decide +kernel
def s_10p : List Nat := [v_1,v_2,v_3,v_4,v_15,v_6,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10p : nopt 8 s_10p = false := by decide +kernel
def s_10q : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10q : nopt 8 s_10q = false := by decide +kernel
def s_10r : List Nat := [v_1,v_2,v_3,v_4,v_15,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10r : nopt 8 s_10r = false := by decide +kernel
def s_10s : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10s : nopt 8 s_10s = false := by decide +kernel
def s_10t : List Nat := [v_1,v_2,v_3,v_4,v_15,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10t : nopt 8 s_10t = false := by decide +kernel
def s_10u : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_50,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10u : nopt 8 s_10u = false := by decide +kernel
def s_10v : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_51,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10v : nopt 8 s_10v = false := by decide +kernel
def s_10w : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_51,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10w : nopt 8 s_10w = false := by decide +kernel
def s_10x : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_51,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10x : nopt 8 s_10x = false := by decide +kernel
def s_10y : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_7,v_4g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10y : nopt 8 s_10y = false := by decide +kernel
def s_10z : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_10z : nopt 8 s_10z = false := by decide +kernel
def s_110 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_110 : nopt 8 s_110 = false := by decide +kernel
def s_111 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_111 : nopt 8 s_111 = false := by decide +kernel
def s_112 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_112 : nopt 8 s_112 = false := by decide +kernel
def s_113 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_113 : nopt 8 s_113 = false := by decide +kernel
def s_114 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_15,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_114 : nopt 8 s_114 = false := by decide +kernel
def s_115 : List Nat := [v_52,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_115 : nopt 8 s_115 = false := by decide +kernel
def s_116 : List Nat := [v_21,v_52,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_116 : nopt 8 s_116 = false := by decide +kernel
def s_117 : List Nat := [v_1,v_52,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_117 : nopt 8 s_117 = false := by decide +kernel
def s_118 : List Nat := [v_1,v_2,v_53,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_118 : nopt 8 s_118 = false := by decide +kernel
def s_119 : List Nat := [v_21,v_1,v_2,v_53,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_119 : nopt 8 s_119 = false := by decide +kernel
def s_11a : List Nat := [v_1,v_2,v_3,v_53,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11a : nopt 8 s_11a = false := by decide +kernel
def s_11b : List Nat := [v_1,v_2,v_3,v_54,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11b : nopt 8 s_11b = false := by decide +kernel
def s_11c : List Nat := [v_21,v_1,v_2,v_3,v_54,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11c : nopt 8 s_11c = false := by decide +kernel
def s_11d : List Nat := [v_1,v_2,v_3,v_4,v_54,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11d : nopt 8 s_11d = false := by decide +kernel
def s_11e : List Nat := [v_1,v_2,v_3,v_4,v_55,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11e : nopt 8 s_11e = false := by decide +kernel
def s_11f : List Nat := [v_21,v_1,v_2,v_3,v_4,v_55,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11f : nopt 8 s_11f = false := by decide +kernel
def s_11g : List Nat := [v_1,v_2,v_3,v_4,v_5,v_55,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11g : nopt 8 s_11g = false := by decide +kernel
def s_11h : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_56,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11h : nopt 8 s_11h = false := by decide +kernel
def s_11i : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_56,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11i : nopt 8 s_11i = false := by decide +kernel
def s_11j : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_56,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11j : nopt 8 s_11j = false := by decide +kernel
def s_11k : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_57]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11k : nopt 8 s_11k = false := by decide +kernel
def s_11l : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_57]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11l : nopt 8 s_11l = false := by decide +kernel
def s_11m : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_57]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11m : nopt 8 s_11m = false := by decide +kernel
def s_11n : List Nat := [v_21,v_1,v_3,v_4,v_5,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11n : nopt 8 s_11n = false := by decide +kernel
def s_11o : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11o : nopt 8 s_11o = false := by decide +kernel
def s_11p : List Nat := [v_21,v_1,v_3,v_4,v_5,v_6,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11p : nopt 8 s_11p = false := by decide +kernel
def s_11q : List Nat := [v_21,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11q : nopt 8 s_11q = false := by decide +kernel
def s_11r : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11r : nopt 8 s_11r = false := by decide +kernel
def s_11s : List Nat := [v_21,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11s : nopt 8 s_11s = false := by decide +kernel
def s_11t : List Nat := [v_21,v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11t : nopt 8 s_11t = false := by decide +kernel
def s_11u : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11u : nopt 8 s_11u = false := by decide +kernel
def s_11v : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11v : nopt 8 s_11v = false := by decide +kernel
def s_11w : List Nat := [v_21,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11w : nopt 8 s_11w = false := by decide +kernel
def s_11x : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11x : nopt 8 s_11x = false := by decide +kernel
def s_11y : List Nat := [v_21,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11y : nopt 8 s_11y = false := by decide +kernel
def s_11z : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_11z : nopt 8 s_11z = false := by decide +kernel
def s_120 : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_120 : nopt 8 s_120 = false := by decide +kernel
def s_121 : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_121 : nopt 8 s_121 = false := by decide +kernel
def s_122 : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_122 : nopt 8 s_122 = false := by decide +kernel
def s_123 : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_123 : nopt 8 s_123 = false := by decide +kernel
def s_124 : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_124 : nopt 8 s_124 = false := by decide +kernel
def s_125 : List Nat := [v_21,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_125 : nopt 8 s_125 = false := by decide +kernel
def s_126 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_126 : nopt 8 s_126 = false := by decide +kernel
def s_127 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_16,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_127 : nopt 8 s_127 = false := by decide +kernel
def s_128 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_128 : nopt 8 s_128 = false := by decide +kernel
def s_129 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_16,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_129 : nopt 8 s_129 = false := by decide +kernel
def s_12a : List Nat := [v_1,v_2,v_3,v_4,v_5,v_16,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12a : nopt 8 s_12a = false := by decide +kernel
def s_12b : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12b : nopt 8 s_12b = false := by decide +kernel
def s_12c : List Nat := [v_1,v_2,v_3,v_4,v_5,v_16,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12c : nopt 8 s_12c = false := by decide +kernel
def s_12d : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12d : nopt 8 s_12d = false := by decide +kernel
def s_12e : List Nat := [v_1,v_2,v_3,v_4,v_6,v_16,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12e : nopt 8 s_12e = false := by decide +kernel
def s_12f : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12f : nopt 8 s_12f = false := by decide +kernel
def s_12g : List Nat := [v_1,v_2,v_3,v_4,v_6,v_16,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12g : nopt 8 s_12g = false := by decide +kernel
def s_12h : List Nat := [v_1,v_2,v_3,v_4,v_5,v_16,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12h : nopt 8 s_12h = false := by decide +kernel
def s_12i : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12i : nopt 8 s_12i = false := by decide +kernel
def s_12j : List Nat := [v_1,v_2,v_3,v_4,v_5,v_16,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12j : nopt 8 s_12j = false := by decide +kernel
def s_12k : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_58,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12k : nopt 8 s_12k = false := by decide +kernel
def s_12l : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_7,v_4i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12l : nopt 8 s_12l = false := by decide +kernel
def s_12m : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12m : nopt 8 s_12m = false := by decide +kernel
def s_12n : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12n : nopt 8 s_12n = false := by decide +kernel
def s_12o : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_16,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12o : nopt 8 s_12o = false := by decide +kernel
def s_12p : List Nat := [v_1,v_2,v_59,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12p : nopt 8 s_12p = false := by decide +kernel
def s_12q : List Nat := [v_1,v_2,v_3,v_4,v_5a,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12q : nopt 8 s_12q = false := by decide +kernel
def s_12r : List Nat := [v_1,v_2,v_3,v_4,v_5b,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12r : nopt 8 s_12r = false := by decide +kernel
def s_12s : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5c,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12s : nopt 8 s_12s = false := by decide +kernel
def s_12t : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5d,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12t : nopt 8 s_12t = false := by decide +kernel
def s_12u : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_5e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12u : nopt 8 s_12u = false := by decide +kernel
def s_12v : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_7,v_5e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12v : nopt 8 s_12v = false := by decide +kernel
def s_12w : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_5e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12w : nopt 8 s_12w = false := by decide +kernel
def s_12x : List Nat := [v_1,v_22,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12x : nopt 8 s_12x = false := by decide +kernel
def s_12y : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12y : nopt 8 s_12y = false := by decide +kernel
def s_12z : List Nat := [v_1,v_22,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_12z : nopt 8 s_12z = false := by decide +kernel
def s_130 : List Nat := [v_e,v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_130 : nopt 8 s_130 = false := by decide +kernel
def s_131 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_131 : nopt 8 s_131 = false := by decide +kernel
def s_132 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_132 : nopt 8 s_132 = false := by decide +kernel
def s_133 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_133 : nopt 8 s_133 = false := by decide +kernel
def s_134 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_134 : nopt 8 s_134 = false := by decide +kernel
def s_135 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_135 : nopt 8 s_135 = false := by decide +kernel
def s_136 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_136 : nopt 8 s_136 = false := by decide +kernel
def s_137 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_137 : nopt 8 s_137 = false := by decide +kernel
def s_138 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_138 : nopt 8 s_138 = false := by decide +kernel
def s_139 : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_139 : nopt 8 s_139 = false := by decide +kernel
def s_13a : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13a : nopt 8 s_13a = false := by decide +kernel
def s_13b : List Nat := [v_1,v_22,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13b : nopt 8 s_13b = false := by decide +kernel
def s_13c : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_39,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13c : nopt 8 s_13c = false := by decide +kernel
def s_13d : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_1g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13d : nopt 8 s_13d = false := by decide +kernel
def s_13e : List Nat := [v_1,v_3,v_4,v_5,v_2d,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13e : nopt 8 s_13e = false := by decide +kernel
def s_13f : List Nat := [v_1,v_3,v_4,v_5,v_6,v_2e,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13f : nopt 8 s_13f = false := by decide +kernel
def s_13g : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_4t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13g : nopt 8 s_13g = false := by decide +kernel
def s_13h : List Nat := [v_e,v_1,v_3,v_4,v_5,v_6,v_b]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13h : nopt 8 s_13h = false := by decide +kernel
def s_13i : List Nat := [v_e,v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13i : nopt 8 s_13i = false := by decide +kernel
def s_13j : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13j : nopt 8 s_13j = false := by decide +kernel
def s_13k : List Nat := [v_1,v_3,v_4,v_5,v_f,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13k : nopt 8 s_13k = false := by decide +kernel
def s_13l : List Nat := [v_1,v_3,v_4,v_5,v_6,v_f,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13l : nopt 8 s_13l = false := by decide +kernel
def s_13m : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_51,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13m : nopt 8 s_13m = false := by decide +kernel
def s_13n : List Nat := [v_1,v_3,v_4,v_27,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13n : nopt 8 s_13n = false := by decide +kernel
def s_13o : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13o : nopt 8 s_13o = false := by decide +kernel
def s_13p : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13p : nopt 8 s_13p = false := by decide +kernel
def s_13q : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_58,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13q : nopt 8 s_13q = false := by decide +kernel
def s_13r : List Nat := [v_1,v_3,v_4,v_5,v_29,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13r : nopt 8 s_13r = false := by decide +kernel
def s_13s : List Nat := [v_1,v_3,v_4,v_5,v_b,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13s : nopt 8 s_13s = false := by decide +kernel
def s_13t : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13t : nopt 8 s_13t = false := by decide +kernel
def s_13u : List Nat := [v_1,v_3,v_4,v_5,v_b,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13u : nopt 8 s_13u = false := by decide +kernel
def s_13v : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13v : nopt 8 s_13v = false := by decide +kernel
def s_13w : List Nat := [v_1,v_3,v_4,v_5,v_6,v_2a,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13w : nopt 8 s_13w = false := by decide +kernel
def s_13x : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13x : nopt 8 s_13x = false := by decide +kernel
def s_13y : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13y : nopt 8 s_13y = false := by decide +kernel
def s_13z : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_39,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_13z : nopt 8 s_13z = false := by decide +kernel
def s_140 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_140 : nopt 8 s_140 = false := by decide +kernel
def s_141 : List Nat := [v_1,v_2,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_141 : nopt 8 s_141 = false := by decide +kernel
def s_142 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_142 : nopt 8 s_142 = false := by decide +kernel
def s_143 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_143 : nopt 8 s_143 = false := by decide +kernel
def s_144 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_144 : nopt 8 s_144 = false := by decide +kernel
def s_145 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_1g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_145 : nopt 8 s_145 = false := by decide +kernel
def s_146 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_146 : nopt 8 s_146 = false := by decide +kernel
def s_147 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_147 : nopt 8 s_147 = false := by decide +kernel
def s_148 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_4t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_148 : nopt 8 s_148 = false := by decide +kernel
def s_149 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_b]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_149 : nopt 8 s_149 = false := by decide +kernel
def s_14a : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14a : nopt 8 s_14a = false := by decide +kernel
def s_14b : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14b : nopt 8 s_14b = false := by decide +kernel
def s_14c : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14c : nopt 8 s_14c = false := by decide +kernel
def s_14d : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14d : nopt 8 s_14d = false := by decide +kernel
def s_14e : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_51,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14e : nopt 8 s_14e = false := by decide +kernel
def s_14f : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14f : nopt 8 s_14f = false := by decide +kernel
def s_14g : List Nat := [v_1,v_2,v_3,v_4,v_6,v_b,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14g : nopt 8 s_14g = false := by decide +kernel
def s_14h : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14h : nopt 8 s_14h = false := by decide +kernel
def s_14i : List Nat := [v_1,v_2,v_3,v_4,v_6,v_b,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14i : nopt 8 s_14i = false := by decide +kernel
def s_14j : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14j : nopt 8 s_14j = false := by decide +kernel
def s_14k : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_58,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14k : nopt 8 s_14k = false := by decide +kernel
def s_14l : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14l : nopt 8 s_14l = false := by decide +kernel
def s_14m : List Nat := [v_1,v_2,v_3,v_4,v_5,v_b,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14m : nopt 8 s_14m = false := by decide +kernel
def s_14n : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14n : nopt 8 s_14n = false := by decide +kernel
def s_14o : List Nat := [v_1,v_2,v_3,v_4,v_5,v_b,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14o : nopt 8 s_14o = false := by decide +kernel
def s_14p : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14p : nopt 8 s_14p = false := by decide +kernel
def s_14q : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14q : nopt 8 s_14q = false := by decide +kernel
def s_14r : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14r : nopt 8 s_14r = false := by decide +kernel
def s_14s : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14s : nopt 8 s_14s = false := by decide +kernel
def s_14t : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_39,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14t : nopt 8 s_14t = false := by decide +kernel
def s_14u : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_1g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14u : nopt 8 s_14u = false := by decide +kernel
def s_14v : List Nat := [v_1,v_3,v_4,v_5,v_2d,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14v : nopt 8 s_14v = false := by decide +kernel
def s_14w : List Nat := [v_1,v_3,v_4,v_5,v_6,v_2e,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14w : nopt 8 s_14w = false := by decide +kernel
def s_14x : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14x : nopt 8 s_14x = false := by decide +kernel
def s_14y : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14y : nopt 8 s_14y = false := by decide +kernel
def s_14z : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_4t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_14z : nopt 8 s_14z = false := by decide +kernel
def s_150 : List Nat := [v_e,v_1,v_3,v_4,v_5,v_6,v_7,v_b]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_150 : nopt 8 s_150 = false := by decide +kernel
def s_151 : List Nat := [v_e,v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_151 : nopt 8 s_151 = false := by decide +kernel
def s_152 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_152 : nopt 8 s_152 = false := by decide +kernel
def s_153 : List Nat := [v_1,v_3,v_4,v_5,v_f,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_153 : nopt 8 s_153 = false := by decide +kernel
def s_154 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_f,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_154 : nopt 8 s_154 = false := by decide +kernel
def s_155 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_155 : nopt 8 s_155 = false := by decide +kernel
def s_156 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_156 : nopt 8 s_156 = false := by decide +kernel
def s_157 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_51,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_157 : nopt 8 s_157 = false := by decide +kernel
def s_158 : List Nat := [v_1,v_3,v_4,v_27,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_158 : nopt 8 s_158 = false := by decide +kernel
def s_159 : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_159 : nopt 8 s_159 = false := by decide +kernel
def s_15a : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15a : nopt 8 s_15a = false := by decide +kernel
def s_15b : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15b : nopt 8 s_15b = false := by decide +kernel
def s_15c : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15c : nopt 8 s_15c = false := by decide +kernel
def s_15d : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_58,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15d : nopt 8 s_15d = false := by decide +kernel
def s_15e : List Nat := [v_1,v_3,v_4,v_5,v_29,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15e : nopt 8 s_15e = false := by decide +kernel
def s_15f : List Nat := [v_1,v_3,v_4,v_5,v_7,v_b,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15f : nopt 8 s_15f = false := by decide +kernel
def s_15g : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15g : nopt 8 s_15g = false := by decide +kernel
def s_15h : List Nat := [v_1,v_3,v_4,v_5,v_7,v_b,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15h : nopt 8 s_15h = false := by decide +kernel
def s_15i : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15i : nopt 8 s_15i = false := by decide +kernel
def s_15j : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15j : nopt 8 s_15j = false := by decide +kernel
def s_15k : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15k : nopt 8 s_15k = false := by decide +kernel
def s_15l : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15l : nopt 8 s_15l = false := by decide +kernel
def s_15m : List Nat := [v_1,v_3,v_4,v_5,v_6,v_2a,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15m : nopt 8 s_15m = false := by decide +kernel
def s_15n : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15n : nopt 8 s_15n = false := by decide +kernel
def s_15o : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15o : nopt 8 s_15o = false := by decide +kernel
def s_15p : List Nat := [v_1,v_3,v_4,v_5,v_6,v_b,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15p : nopt 8 s_15p = false := by decide +kernel
def s_15q : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15q : nopt 8 s_15q = false := by decide +kernel
def s_15r : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15r : nopt 8 s_15r = false := by decide +kernel
def s_15s : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_b,v_8,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15s : nopt 8 s_15s = false := by decide +kernel
def s_15t : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15t : nopt 8 s_15t = false := by decide +kernel
def s_15u : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15u : nopt 8 s_15u = false := by decide +kernel
def s_15v : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_b]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15v : nopt 8 s_15v = false := by decide +kernel
def s_15w : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_b,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15w : nopt 8 s_15w = false := by decide +kernel
def s_15x : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15x : nopt 8 s_15x = false := by decide +kernel
def s_15y : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_b,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15y : nopt 8 s_15y = false := by decide +kernel
def s_15z : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_b,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_15z : nopt 8 s_15z = false := by decide +kernel
def s_160 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_b,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_160 : nopt 8 s_160 = false := by decide +kernel
def s_161 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_161 : nopt 8 s_161 = false := by decide +kernel
def s_162 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_b,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_162 : nopt 8 s_162 = false := by decide +kernel
def s_163 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_b,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_163 : nopt 8 s_163 = false := by decide +kernel
def s_164 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_b,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_164 : nopt 8 s_164 = false := by decide +kernel
def s_165 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_165 : nopt 8 s_165 = false := by decide +kernel
def s_166 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_b,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_166 : nopt 8 s_166 = false := by decide +kernel
def s_167 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_b,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_167 : nopt 8 s_167 = false := by decide +kernel
def s_168 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_b,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_168 : nopt 8 s_168 = false := by decide +kernel
def s_169 : List Nat := [v_5f,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_169 : nopt 8 s_169 = false := by decide +kernel
def s_16a : List Nat := [v_e,v_5f,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16a : nopt 8 s_16a = false := by decide +kernel
def s_16b : List Nat := [v_1,v_5f,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16b : nopt 8 s_16b = false := by decide +kernel
def s_16c : List Nat := [v_e,v_1,v_5f,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16c : nopt 8 s_16c = false := by decide +kernel
def s_16d : List Nat := [v_1,v_5g,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16d : nopt 8 s_16d = false := by decide +kernel
def s_16e : List Nat := [v_e,v_1,v_5g,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16e : nopt 8 s_16e = false := by decide +kernel
def s_16f : List Nat := [v_1,v_2,v_5g,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16f : nopt 8 s_16f = false := by decide +kernel
def s_16g : List Nat := [v_e,v_1,v_2,v_5g,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16g : nopt 8 s_16g = false := by decide +kernel
def s_16h : List Nat := [v_e,v_1,v_2,v_5h,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16h : nopt 8 s_16h = false := by decide +kernel
def s_16i : List Nat := [v_e,v_1,v_2,v_3,v_5h,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16i : nopt 8 s_16i = false := by decide +kernel
def s_16j : List Nat := [v_e,v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16j : nopt 8 s_16j = false := by decide +kernel
def s_16k : List Nat := [v_e,v_1,v_2,v_3,v_4,v_4,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16k : nopt 8 s_16k = false := by decide +kernel
def s_16l : List Nat := [v_1,v_2,v_3,v_4,v_5i,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16l : nopt 8 s_16l = false := by decide +kernel
def s_16m : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5i,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16m : nopt 8 s_16m = false := by decide +kernel
def s_16n : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5i,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16n : nopt 8 s_16n = false := by decide +kernel
def s_16o : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_5i,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16o : nopt 8 s_16o = false := by decide +kernel
def s_16p : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5j,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16p : nopt 8 s_16p = false := by decide +kernel
def s_16q : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_5j,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16q : nopt 8 s_16q = false := by decide +kernel
def s_16r : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5j,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16r : nopt 8 s_16r = false := by decide +kernel
def s_16s : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_5j,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16s : nopt 8 s_16s = false := by decide +kernel
def s_16t : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16t : nopt 8 s_16t = false := by decide +kernel
def s_16u : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_5k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16u : nopt 8 s_16u = false := by decide +kernel
def s_16v : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_5k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16v : nopt 8 s_16v = false := by decide +kernel
def s_16w : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_5k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16w : nopt 8 s_16w = false := by decide +kernel
def s_16x : List Nat := [v_e,v_1,v_2,v_3,v_5,v_2d,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16x : nopt 8 s_16x = false := by decide +kernel
def s_16y : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16y : nopt 8 s_16y = false := by decide +kernel
def s_16z : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_16z : nopt 8 s_16z = false := by decide +kernel
def s_170 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2f]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_170 : nopt 8 s_170 = false := by decide +kernel
def s_171 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_f,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_171 : nopt 8 s_171 = false := by decide +kernel
def s_172 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_172 : nopt 8 s_172 = false := by decide +kernel
def s_173 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_173 : nopt 8 s_173 = false := by decide +kernel
def s_174 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_174 : nopt 8 s_174 = false := by decide +kernel
def s_175 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_28]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_175 : nopt 8 s_175 = false := by decide +kernel
def s_176 : List Nat := [v_5f,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_176 : nopt 8 s_176 = false := by decide +kernel
def s_177 : List Nat := [v_e,v_5f,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_177 : nopt 8 s_177 = false := by decide +kernel
def s_178 : List Nat := [v_1,v_5f,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_178 : nopt 8 s_178 = false := by decide +kernel
def s_179 : List Nat := [v_1,v_5g,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_179 : nopt 8 s_179 = false := by decide +kernel
def s_17a : List Nat := [v_e,v_1,v_5g,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17a : nopt 8 s_17a = false := by decide +kernel
def s_17b : List Nat := [v_1,v_2,v_5g,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17b : nopt 8 s_17b = false := by decide +kernel
def s_17c : List Nat := [v_1,v_2,v_5h,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17c : nopt 8 s_17c = false := by decide +kernel
def s_17d : List Nat := [v_e,v_1,v_2,v_5h,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17d : nopt 8 s_17d = false := by decide +kernel
def s_17e : List Nat := [v_1,v_2,v_3,v_5h,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17e : nopt 8 s_17e = false := by decide +kernel
def s_17f : List Nat := [v_1,v_2,v_3,v_4,v_5i,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17f : nopt 8 s_17f = false := by decide +kernel
def s_17g : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5i,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17g : nopt 8 s_17g = false := by decide +kernel
def s_17h : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5i,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17h : nopt 8 s_17h = false := by decide +kernel
def s_17i : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5j,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17i : nopt 8 s_17i = false := by decide +kernel
def s_17j : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_5j,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17j : nopt 8 s_17j = false := by decide +kernel
def s_17k : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5j,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17k : nopt 8 s_17k = false := by decide +kernel
def s_17l : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5k,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17l : nopt 8 s_17l = false := by decide +kernel
def s_17m : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_5k,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17m : nopt 8 s_17m = false := by decide +kernel
def s_17n : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_5k,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17n : nopt 8 s_17n = false := by decide +kernel
def s_17o : List Nat := [v_e,v_1,v_2,v_3,v_5,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17o : nopt 8 s_17o = false := by decide +kernel
def s_17p : List Nat := [v_e,v_1,v_2,v_3,v_5,v_6,v_7,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17p : nopt 8 s_17p = false := by decide +kernel
def s_17q : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17q : nopt 8 s_17q = false := by decide +kernel
def s_17r : List Nat := [v_e,v_1,v_2,v_3,v_5,v_6,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17r : nopt 8 s_17r = false := by decide +kernel
def s_17s : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17s : nopt 8 s_17s = false := by decide +kernel
def s_17t : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17t : nopt 8 s_17t = false := by decide +kernel
def s_17u : List Nat := [v_e,v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17u : nopt 8 s_17u = false := by decide +kernel
def s_17v : List Nat := [v_e,v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17v : nopt 8 s_17v = false := by decide +kernel
def s_17w : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17w : nopt 8 s_17w = false := by decide +kernel
def s_17x : List Nat := [v_e,v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17x : nopt 8 s_17x = false := by decide +kernel
def s_17y : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17y : nopt 8 s_17y = false := by decide +kernel
def s_17z : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_17z : nopt 8 s_17z = false := by decide +kernel
def s_180 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_180 : nopt 8 s_180 = false := by decide +kernel
def s_181 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_181 : nopt 8 s_181 = false := by decide +kernel
def s_182 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_182 : nopt 8 s_182 = false := by decide +kernel
def s_183 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_183 : nopt 8 s_183 = false := by decide +kernel
def s_184 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_184 : nopt 8 s_184 = false := by decide +kernel
def s_185 : List Nat := [v_e,v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_185 : nopt 8 s_185 = false := by decide +kernel
def s_186 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_186 : nopt 8 s_186 = false := by decide +kernel
def s_187 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_187 : nopt 8 s_187 = false := by decide +kernel
def s_188 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_188 : nopt 8 s_188 = false := by decide +kernel
def s_189 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_189 : nopt 8 s_189 = false := by decide +kernel
def s_18a : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18a : nopt 8 s_18a = false := by decide +kernel
def s_18b : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18b : nopt 8 s_18b = false := by decide +kernel
def s_18c : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_5l]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18c : nopt 8 s_18c = false := by decide +kernel
def s_18d : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18d : nopt 8 s_18d = false := by decide +kernel
def s_18e : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18e : nopt 8 s_18e = false := by decide +kernel
def s_18f : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18f : nopt 8 s_18f = false := by decide +kernel
def s_18g : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_5m]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18g : nopt 8 s_18g = false := by decide +kernel
def s_18h : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18h : nopt 8 s_18h = false := by decide +kernel
def s_18i : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18i : nopt 8 s_18i = false := by decide +kernel
def s_18j : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_2g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18j : nopt 8 s_18j = false := by decide +kernel
def s_18k : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_5n]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18k : nopt 8 s_18k = false := by decide +kernel
def s_18l : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5o,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18l : nopt 8 s_18l = false := by decide +kernel
def s_18m : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5p,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18m : nopt 8 s_18m = false := by decide +kernel
def s_18n : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5q,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18n : nopt 8 s_18n = false := by decide +kernel
def s_18o : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5r,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18o : nopt 8 s_18o = false := by decide +kernel
def s_18p : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5s,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18p : nopt 8 s_18p = false := by decide +kernel
def s_18q : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_5s,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18q : nopt 8 s_18q = false := by decide +kernel
def s_18r : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5s,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18r : nopt 8 s_18r = false := by decide +kernel
def s_18s : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18s : nopt 8 s_18s = false := by decide +kernel
def s_18t : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_5t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18t : nopt 8 s_18t = false := by decide +kernel
def s_18u : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_5t,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18u : nopt 8 s_18u = false := by decide +kernel
def s_18v : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18v : nopt 8 s_18v = false := by decide +kernel
def s_18w : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18w : nopt 8 s_18w = false := by decide +kernel
def s_18x : List Nat := [v_1,v_2,v_3,v_4,v_27,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18x : nopt 8 s_18x = false := by decide +kernel
def s_18y : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18y : nopt 8 s_18y = false := by decide +kernel
def s_18z : List Nat := [v_1,v_2,v_3,v_4,v_27,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_18z : nopt 8 s_18z = false := by decide +kernel
def s_190 : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_190 : nopt 8 s_190 = false := by decide +kernel
def s_191 : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_191 : nopt 8 s_191 = false := by decide +kernel
def s_192 : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_192 : nopt 8 s_192 = false := by decide +kernel
def s_193 : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_193 : nopt 8 s_193 = false := by decide +kernel
def s_194 : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_194 : nopt 8 s_194 = false := by decide +kernel
def s_195 : List Nat := [v_1,v_2,v_3,v_4,v_27,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_195 : nopt 8 s_195 = false := by decide +kernel
def s_196 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_3e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_196 : nopt 8 s_196 = false := by decide +kernel
def s_197 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_4g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_197 : nopt 8 s_197 = false := by decide +kernel
def s_198 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_1l]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_198 : nopt 8 s_198 = false := by decide +kernel
def s_199 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_2e,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_199 : nopt 8 s_199 = false := by decide +kernel
def s_19a : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_2f,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19a : nopt 8 s_19a = false := by decide +kernel
def s_19b : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_5l]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19b : nopt 8 s_19b = false := by decide +kernel
def s_19c : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_28,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19c : nopt 8 s_19c = false := by decide +kernel
def s_19d : List Nat := [v_1,v_2,v_3,v_4,v_29,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19d : nopt 8 s_19d = false := by decide +kernel
def s_19e : List Nat := [v_1,v_2,v_3,v_4,v_7,v_h,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19e : nopt 8 s_19e = false := by decide +kernel
def s_19f : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19f : nopt 8 s_19f = false := by decide +kernel
def s_19g : List Nat := [v_1,v_2,v_3,v_4,v_6,v_2a,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19g : nopt 8 s_19g = false := by decide +kernel
def s_19h : List Nat := [v_1,v_2,v_3,v_4,v_6,v_h,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19h : nopt 8 s_19h = false := by decide +kernel
def s_19i : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19i : nopt 8 s_19i = false := by decide +kernel
def s_19j : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_3e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19j : nopt 8 s_19j = false := by decide +kernel
def s_19k : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_4g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19k : nopt 8 s_19k = false := by decide +kernel
def s_19l : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_1l]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19l : nopt 8 s_19l = false := by decide +kernel
def s_19m : List Nat := [v_1,v_2,v_3,v_4,v_6,v_2e,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19m : nopt 8 s_19m = false := by decide +kernel
def s_19n : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_2f,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19n : nopt 8 s_19n = false := by decide +kernel
def s_19o : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_5l]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19o : nopt 8 s_19o = false := by decide +kernel
def s_19p : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_28,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19p : nopt 8 s_19p = false := by decide +kernel
def s_19q : List Nat := [v_1,v_2,v_3,v_4,v_29,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19q : nopt 8 s_19q = false := by decide +kernel
def s_19r : List Nat := [v_1,v_2,v_3,v_4,v_7,v_h,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19r : nopt 8 s_19r = false := by decide +kernel
def s_19s : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19s : nopt 8 s_19s = false := by decide +kernel
def s_19t : List Nat := [v_1,v_2,v_3,v_4,v_7,v_8,v_h,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19t : nopt 8 s_19t = false := by decide +kernel
def s_19u : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19u : nopt 8 s_19u = false := by decide +kernel
def s_19v : List Nat := [v_1,v_2,v_3,v_4,v_7,v_8,v_h,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19v : nopt 8 s_19v = false := by decide +kernel
def s_19w : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19w : nopt 8 s_19w = false := by decide +kernel
def s_19x : List Nat := [v_1,v_2,v_3,v_4,v_6,v_2a,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19x : nopt 8 s_19x = false := by decide +kernel
def s_19y : List Nat := [v_1,v_2,v_3,v_4,v_6,v_h,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19y : nopt 8 s_19y = false := by decide +kernel
def s_19z : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_19z : nopt 8 s_19z = false := by decide +kernel
def s_1a0 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_8,v_h,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a0 : nopt 8 s_1a0 = false := by decide +kernel
def s_1a1 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a1 : nopt 8 s_1a1 = false := by decide +kernel
def s_1a2 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_8,v_h,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a2 : nopt 8 s_1a2 = false := by decide +kernel
def s_1a3 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a3 : nopt 8 s_1a3 = false := by decide +kernel
def s_1a4 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a4 : nopt 8 s_1a4 = false := by decide +kernel
def s_1a5 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a5 : nopt 8 s_1a5 = false := by decide +kernel
def s_1a6 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a6 : nopt 8 s_1a6 = false := by decide +kernel
def s_1a7 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_h,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a7 : nopt 8 s_1a7 = false := by decide +kernel
def s_1a8 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_8,v_h,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a8 : nopt 8 s_1a8 = false := by decide +kernel
def s_1a9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_3e]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1a9 : nopt 8 s_1a9 = false := by decide +kernel
def s_1aa : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_4g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1aa : nopt 8 s_1aa = false := by decide +kernel
def s_1ab : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_1l]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ab : nopt 8 s_1ab = false := by decide +kernel
def s_1ac : List Nat := [v_1,v_2,v_3,v_4,v_2d,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ac : nopt 8 s_1ac = false := by decide +kernel
def s_1ad : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ad : nopt 8 s_1ad = false := by decide +kernel
def s_1ae : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ae : nopt 8 s_1ae = false := by decide +kernel
def s_1af : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2f,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1af : nopt 8 s_1af = false := by decide +kernel
def s_1ag : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_5l]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ag : nopt 8 s_1ag = false := by decide +kernel
def s_1ah : List Nat := [v_1,v_2,v_3,v_4,v_f,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ah : nopt 8 s_1ah = false := by decide +kernel
def s_1ai : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ai : nopt 8 s_1ai = false := by decide +kernel
def s_1aj : List Nat := [v_1,v_2,v_3,v_4,v_6,v_f,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1aj : nopt 8 s_1aj = false := by decide +kernel
def s_1ak : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ak : nopt 8 s_1ak = false := by decide +kernel
def s_1al : List Nat := [v_1,v_2,v_3,v_4,v_6,v_g,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1al : nopt 8 s_1al = false := by decide +kernel
def s_1am : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1am : nopt 8 s_1am = false := by decide +kernel
def s_1an : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_g,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1an : nopt 8 s_1an = false := by decide +kernel
def s_1ao : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_g,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ao : nopt 8 s_1ao = false := by decide +kernel
def s_1ap : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ap : nopt 8 s_1ap = false := by decide +kernel
def s_1aq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1aq : nopt 8 s_1aq = false := by decide +kernel
def s_1ar : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ar : nopt 8 s_1ar = false := by decide +kernel
def s_1as : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_28,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1as : nopt 8 s_1as = false := by decide +kernel
def s_1at : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1at : nopt 8 s_1at = false := by decide +kernel
def s_1au : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1au : nopt 8 s_1au = false := by decide +kernel
def s_1av : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1av : nopt 8 s_1av = false := by decide +kernel
def s_1aw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_h,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1aw : nopt 8 s_1aw = false := by decide +kernel
def s_1ax : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ax : nopt 8 s_1ax = false := by decide +kernel
def s_1ay : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_7,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ay : nopt 8 s_1ay = false := by decide +kernel
def s_1az : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1az : nopt 8 s_1az = false := by decide +kernel
def s_1b0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b0 : nopt 8 s_1b0 = false := by decide +kernel
def s_1b1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_h,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b1 : nopt 8 s_1b1 = false := by decide +kernel
def s_1b2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b2 : nopt 8 s_1b2 = false := by decide +kernel
def s_1b3 : List Nat := [v_1,v_2,v_3,v_4,v_2d,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b3 : nopt 8 s_1b3 = false := by decide +kernel
def s_1b4 : List Nat := [v_1,v_2,v_3,v_4,v_f,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b4 : nopt 8 s_1b4 = false := by decide +kernel
def s_1b5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b5 : nopt 8 s_1b5 = false := by decide +kernel
def s_1b6 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_f,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b6 : nopt 8 s_1b6 = false := by decide +kernel
def s_1b7 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_g,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b7 : nopt 8 s_1b7 = false := by decide +kernel
def s_1b8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b8 : nopt 8 s_1b8 = false := by decide +kernel
def s_1b9 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_g,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1b9 : nopt 8 s_1b9 = false := by decide +kernel
def s_1ba : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_h]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ba : nopt 8 s_1ba = false := by decide +kernel
def s_1bb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_h,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bb : nopt 8 s_1bb = false := by decide +kernel
def s_1bc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bc : nopt 8 s_1bc = false := by decide +kernel
def s_1bd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_h,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bd : nopt 8 s_1bd = false := by decide +kernel
def s_1be : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1be : nopt 8 s_1be = false := by decide +kernel
def s_1bf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bf : nopt 8 s_1bf = false := by decide +kernel
def s_1bg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_h,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bg : nopt 8 s_1bg = false := by decide +kernel
def s_1bh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_h,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bh : nopt 8 s_1bh = false := by decide +kernel
def s_1bi : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_h,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bi : nopt 8 s_1bi = false := by decide +kernel
def s_1bj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_h,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bj : nopt 8 s_1bj = false := by decide +kernel
def s_1bk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bk : nopt 8 s_1bk = false := by decide +kernel
def s_1bl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bl : nopt 8 s_1bl = false := by decide +kernel
def s_1bm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_h,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bm : nopt 8 s_1bm = false := by decide +kernel
def s_1bn : List Nat := [v_2,v_3,v_4,v_5,v_6,v_5w,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bn : nopt 8 s_1bn = false := by decide +kernel
def s_1bo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5w,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bo : nopt 8 s_1bo = false := by decide +kernel
def s_1bp : List Nat := [v_2,v_3,v_4,v_5,v_29,v_6,v_5w,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bp : nopt 8 s_1bp = false := by decide +kernel
def s_1bq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5x,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bq : nopt 8 s_1bq = false := by decide +kernel
def s_1br : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5y,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1br : nopt 8 s_1br = false := by decide +kernel
def s_1bs : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_5z,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bs : nopt 8 s_1bs = false := by decide +kernel
def s_1bt : List Nat := [v_1,v_2,v_3,v_4,v_6,v_60,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bt : nopt 8 s_1bt = false := by decide +kernel
def s_1bu : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_60,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bu : nopt 8 s_1bu = false := by decide +kernel
def s_1bv : List Nat := [v_1,v_2,v_3,v_4,v_29,v_6,v_60,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bv : nopt 8 s_1bv = false := by decide +kernel
def s_1bw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bw : nopt 8 s_1bw = false := by decide +kernel
def s_1bx : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bx : nopt 8 s_1bx = false := by decide +kernel
def s_1by : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_61,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1by : nopt 8 s_1by = false := by decide +kernel
def s_1bz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_61,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1bz : nopt 8 s_1bz = false := by decide +kernel
def s_1c0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_61,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c0 : nopt 8 s_1c0 = false := by decide +kernel
def s_1c1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c1 : nopt 8 s_1c1 = false := by decide +kernel
def s_1c2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c2 : nopt 8 s_1c2 = false := by decide +kernel
def s_1c3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c3 : nopt 8 s_1c3 = false := by decide +kernel
def s_1c4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c4 : nopt 8 s_1c4 = false := by decide +kernel
def s_1c5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c5 : nopt 8 s_1c5 = false := by decide +kernel
def s_1c6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_29,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c6 : nopt 8 s_1c6 = false := by decide +kernel
def s_1c7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c7 : nopt 8 s_1c7 = false := by decide +kernel
def s_1c8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_4i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c8 : nopt 8 s_1c8 = false := by decide +kernel
def s_1c9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_1n]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1c9 : nopt 8 s_1c9 = false := by decide +kernel
def s_1ca : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ca : nopt 8 s_1ca = false := by decide +kernel
def s_1cb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_2f,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cb : nopt 8 s_1cb = false := by decide +kernel
def s_1cc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_5m]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cc : nopt 8 s_1cc = false := by decide +kernel
def s_1cd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_g,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cd : nopt 8 s_1cd = false := by decide +kernel
def s_1ce : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_g,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ce : nopt 8 s_1ce = false := by decide +kernel
def s_1cf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cf : nopt 8 s_1cf = false := by decide +kernel
def s_1cg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2a,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cg : nopt 8 s_1cg = false := by decide +kernel
def s_1ch : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ch : nopt 8 s_1ch = false := by decide +kernel
def s_1ci : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ci : nopt 8 s_1ci = false := by decide +kernel
def s_1cj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_4i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cj : nopt 8 s_1cj = false := by decide +kernel
def s_1ck : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_1n]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ck : nopt 8 s_1ck = false := by decide +kernel
def s_1cl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cl : nopt 8 s_1cl = false := by decide +kernel
def s_1cm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_2f,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cm : nopt 8 s_1cm = false := by decide +kernel
def s_1cn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_5m]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cn : nopt 8 s_1cn = false := by decide +kernel
def s_1co : List Nat := [v_1,v_2,v_3,v_4,v_5,v_g,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1co : nopt 8 s_1co = false := by decide +kernel
def s_1cp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_g,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cp : nopt 8 s_1cp = false := by decide +kernel
def s_1cq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cq : nopt 8 s_1cq = false := by decide +kernel
def s_1cr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2a,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cr : nopt 8 s_1cr = false := by decide +kernel
def s_1cs : List Nat := [v_1,v_2,v_3,v_4,v_5,v_i,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cs : nopt 8 s_1cs = false := by decide +kernel
def s_1ct : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ct : nopt 8 s_1ct = false := by decide +kernel
def s_1cu : List Nat := [v_1,v_2,v_3,v_4,v_5,v_8,v_i,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cu : nopt 8 s_1cu = false := by decide +kernel
def s_1cv : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cv : nopt 8 s_1cv = false := by decide +kernel
def s_1cw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cw : nopt 8 s_1cw = false := by decide +kernel
def s_1cx : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cx : nopt 8 s_1cx = false := by decide +kernel
def s_1cy : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cy : nopt 8 s_1cy = false := by decide +kernel
def s_1cz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1cz : nopt 8 s_1cz = false := by decide +kernel
def s_1d0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_i,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d0 : nopt 8 s_1d0 = false := by decide +kernel
def s_1d1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_8,v_i,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d1 : nopt 8 s_1d1 = false := by decide +kernel
def s_1d2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_3g]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d2 : nopt 8 s_1d2 = false := by decide +kernel
def s_1d3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_4i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d3 : nopt 8 s_1d3 = false := by decide +kernel
def s_1d4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_1n]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d4 : nopt 8 s_1d4 = false := by decide +kernel
def s_1d5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d5 : nopt 8 s_1d5 = false := by decide +kernel
def s_1d6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2e,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d6 : nopt 8 s_1d6 = false := by decide +kernel
def s_1d7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d7 : nopt 8 s_1d7 = false := by decide +kernel
def s_1d8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2f,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d8 : nopt 8 s_1d8 = false := by decide +kernel
def s_1d9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_5m]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1d9 : nopt 8 s_1d9 = false := by decide +kernel
def s_1da : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1da : nopt 8 s_1da = false := by decide +kernel
def s_1db : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1db : nopt 8 s_1db = false := by decide +kernel
def s_1dc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dc : nopt 8 s_1dc = false := by decide +kernel
def s_1dd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_g,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dd : nopt 8 s_1dd = false := by decide +kernel
def s_1de : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1de : nopt 8 s_1de = false := by decide +kernel
def s_1df : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_28,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1df : nopt 8 s_1df = false := by decide +kernel
def s_1dg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_28,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dg : nopt 8 s_1dg = false := by decide +kernel
def s_1dh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dh : nopt 8 s_1dh = false := by decide +kernel
def s_1di : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_6,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1di : nopt 8 s_1di = false := by decide +kernel
def s_1dj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dj : nopt 8 s_1dj = false := by decide +kernel
def s_1dk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_7,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dk : nopt 8 s_1dk = false := by decide +kernel
def s_1dl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dl : nopt 8 s_1dl = false := by decide +kernel
def s_1dm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dm : nopt 8 s_1dm = false := by decide +kernel
def s_1dn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2e,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dn : nopt 8 s_1dn = false := by decide +kernel
def s_1do : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1do : nopt 8 s_1do = false := by decide +kernel
def s_1dp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dp : nopt 8 s_1dp = false := by decide +kernel
def s_1dq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_28,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dq : nopt 8 s_1dq = false := by decide +kernel
def s_1dr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dr : nopt 8 s_1dr = false := by decide +kernel
def s_1ds : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_i,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ds : nopt 8 s_1ds = false := by decide +kernel
def s_1dt : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_i,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dt : nopt 8 s_1dt = false := by decide +kernel
def s_1du : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_i,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1du : nopt 8 s_1du = false := by decide +kernel
def s_1dv : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dv : nopt 8 s_1dv = false := by decide +kernel
def s_1dw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_63,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dw : nopt 8 s_1dw = false := by decide +kernel
def s_1dx : List Nat := [v_1,v_3,v_4,v_5,v_6,v_7,v_64,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dx : nopt 8 s_1dx = false := by decide +kernel
def s_1dy : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_64,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dy : nopt 8 s_1dy = false := by decide +kernel
def s_1dz : List Nat := [v_1,v_3,v_4,v_5,v_6,v_2a,v_7,v_64,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1dz : nopt 8 s_1dz = false := by decide +kernel
def s_1e0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_65,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e0 : nopt 8 s_1e0 = false := by decide +kernel
def s_1e1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_66,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e1 : nopt 8 s_1e1 = false := by decide +kernel
def s_1e2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_2a,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e2 : nopt 8 s_1e2 = false := by decide +kernel
def s_1e3 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_7,v_67,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e3 : nopt 8 s_1e3 = false := by decide +kernel
def s_1e4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_67,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e4 : nopt 8 s_1e4 = false := by decide +kernel
def s_1e5 : List Nat := [v_1,v_2,v_3,v_4,v_6,v_2a,v_7,v_67,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e5 : nopt 8 s_1e5 = false := by decide +kernel
def s_1e6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e6 : nopt 8 s_1e6 = false := by decide +kernel
def s_1e7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_7,v_68,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e7 : nopt 8 s_1e7 = false := by decide +kernel
def s_1e8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_68,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e8 : nopt 8 s_1e8 = false := by decide +kernel
def s_1e9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2a,v_7,v_68,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1e9 : nopt 8 s_1e9 = false := by decide +kernel
def s_1ea : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ea : nopt 8 s_1ea = false := by decide +kernel
def s_1eb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1eb : nopt 8 s_1eb = false := by decide +kernel
def s_1ec : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2a,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ec : nopt 8 s_1ec = false := by decide +kernel
def s_1ed : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_3i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ed : nopt 8 s_1ed = false := by decide +kernel
def s_1ee : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ee : nopt 8 s_1ee = false := by decide +kernel
def s_1ef : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_1p]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ef : nopt 8 s_1ef = false := by decide +kernel
def s_1eg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1eg : nopt 8 s_1eg = false := by decide +kernel
def s_1eh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1eh : nopt 8 s_1eh = false := by decide +kernel
def s_1ei : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_5n]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ei : nopt 8 s_1ei = false := by decide +kernel
def s_1ej : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ej : nopt 8 s_1ej = false := by decide +kernel
def s_1ek : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ek : nopt 8 s_1ek = false := by decide +kernel
def s_1el : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1el : nopt 8 s_1el = false := by decide +kernel
def s_1em : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1em : nopt 8 s_1em = false := by decide +kernel
def s_1en : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_3i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1en : nopt 8 s_1en = false := by decide +kernel
def s_1eo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1eo : nopt 8 s_1eo = false := by decide +kernel
def s_1ep : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_1p]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ep : nopt 8 s_1ep = false := by decide +kernel
def s_1eq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1eq : nopt 8 s_1eq = false := by decide +kernel
def s_1er : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1er : nopt 8 s_1er = false := by decide +kernel
def s_1es : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_5n]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1es : nopt 8 s_1es = false := by decide +kernel
def s_1et : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1et : nopt 8 s_1et = false := by decide +kernel
def s_1eu : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1eu : nopt 8 s_1eu = false := by decide +kernel
def s_1ev : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ev : nopt 8 s_1ev = false := by decide +kernel
def s_1ew : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ew : nopt 8 s_1ew = false := by decide +kernel
def s_1ex : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ex : nopt 8 s_1ex = false := by decide +kernel
def s_1ey : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ey : nopt 8 s_1ey = false := by decide +kernel
def s_1ez : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ez : nopt 8 s_1ez = false := by decide +kernel
def s_1f0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_j,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f0 : nopt 8 s_1f0 = false := by decide +kernel
def s_1f1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_8,v_j,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f1 : nopt 8 s_1f1 = false := by decide +kernel
def s_1f2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_3i]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f2 : nopt 8 s_1f2 = false := by decide +kernel
def s_1f3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_4k]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f3 : nopt 8 s_1f3 = false := by decide +kernel
def s_1f4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_1p]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f4 : nopt 8 s_1f4 = false := by decide +kernel
def s_1f5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f5 : nopt 8 s_1f5 = false := by decide +kernel
def s_1f6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f6 : nopt 8 s_1f6 = false := by decide +kernel
def s_1f7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2f,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f7 : nopt 8 s_1f7 = false := by decide +kernel
def s_1f8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2f,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f8 : nopt 8 s_1f8 = false := by decide +kernel
def s_1f9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_5n]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1f9 : nopt 8 s_1f9 = false := by decide +kernel
def s_1fa : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fa : nopt 8 s_1fa = false := by decide +kernel
def s_1fb : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fb : nopt 8 s_1fb = false := by decide +kernel
def s_1fc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fc : nopt 8 s_1fc = false := by decide +kernel
def s_1fd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_g,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fd : nopt 8 s_1fd = false := by decide +kernel
def s_1fe : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fe : nopt 8 s_1fe = false := by decide +kernel
def s_1ff : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_28,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ff : nopt 8 s_1ff = false := by decide +kernel
def s_1fg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_28,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fg : nopt 8 s_1fg = false := by decide +kernel
def s_1fh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fh : nopt 8 s_1fh = false := by decide +kernel
def s_1fi : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fi : nopt 8 s_1fi = false := by decide +kernel
def s_1fj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_7,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fj : nopt 8 s_1fj = false := by decide +kernel
def s_1fk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_j,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fk : nopt 8 s_1fk = false := by decide +kernel
def s_1fl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2f,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fl : nopt 8 s_1fl = false := by decide +kernel
def s_1fm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fm : nopt 8 s_1fm = false := by decide +kernel
def s_1fn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fn : nopt 8 s_1fn = false := by decide +kernel
def s_1fo : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_28,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fo : nopt 8 s_1fo = false := by decide +kernel
def s_1fp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_j]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fp : nopt 8 s_1fp = false := by decide +kernel
def s_1fq : List Nat := [v_69,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fq : nopt 8 s_1fq = false := by decide +kernel
def s_1fr : List Nat := [v_6a,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fr : nopt 8 s_1fr = false := by decide +kernel
def s_1fs : List Nat := [v_1,v_2,v_6b,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fs : nopt 8 s_1fs = false := by decide +kernel
def s_1ft : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ft : nopt 8 s_1ft = false := by decide +kernel
def s_1fu : List Nat := [v_1,v_2,v_3,v_5,v_2d,v_6,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fu : nopt 8 s_1fu = false := by decide +kernel
def s_1fv : List Nat := [v_1,v_2,v_3,v_5,v_2d,v_6,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fv : nopt 8 s_1fv = false := by decide +kernel
def s_1fw : List Nat := [v_1,v_2,v_3,v_4,v_2d,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fw : nopt 8 s_1fw = false := by decide +kernel
def s_1fx : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fx : nopt 8 s_1fx = false := by decide +kernel
def s_1fy : List Nat := [v_1,v_2,v_3,v_4,v_2d,v_6,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fy : nopt 8 s_1fy = false := by decide +kernel
def s_1fz : List Nat := [v_1,v_2,v_3,v_4,v_2d,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1fz : nopt 8 s_1fz = false := by decide +kernel
def s_1g0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2d,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g0 : nopt 8 s_1g0 = false := by decide +kernel
def s_1g1 : List Nat := [v_1,v_2,v_3,v_4,v_2d,v_6,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g1 : nopt 8 s_1g1 = false := by decide +kernel
def s_1g2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_6c,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g2 : nopt 8 s_1g2 = false := by decide +kernel
def s_1g3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_6d,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g3 : nopt 8 s_1g3 = false := by decide +kernel
def s_1g4 : List Nat := [v_1,v_2,v_3,v_4,v_6e,v_5,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g4 : nopt 8 s_1g4 = false := by decide +kernel
def s_1g5 : List Nat := [v_1,v_2,v_3,v_4,v_6e,v_5,v_2d,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g5 : nopt 8 s_1g5 = false := by decide +kernel
def s_1g6 : List Nat := [v_1,v_2,v_3,v_4,v_6e,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g6 : nopt 8 s_1g6 = false := by decide +kernel
def s_1g7 : List Nat := [v_6f,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g7 : nopt 8 s_1g7 = false := by decide +kernel
def s_1g8 : List Nat := [v_6g,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g8 : nopt 8 s_1g8 = false := by decide +kernel
def s_1g9 : List Nat := [v_1,v_2,v_6h,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1g9 : nopt 8 s_1g9 = false := by decide +kernel
def s_1ga : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ga : nopt 8 s_1ga = false := by decide +kernel
def s_1gb : List Nat := [v_1,v_2,v_3,v_5,v_6,v_2e,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gb : nopt 8 s_1gb = false := by decide +kernel
def s_1gc : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2e,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gc : nopt 8 s_1gc = false := by decide +kernel
def s_1gd : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2e,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gd : nopt 8 s_1gd = false := by decide +kernel
def s_1ge : List Nat := [v_1,v_2,v_3,v_4,v_5,v_2e,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ge : nopt 8 s_1ge = false := by decide +kernel
def s_1gf : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_6i,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gf : nopt 8 s_1gf = false := by decide +kernel
def s_1gg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6j,v_6,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gg : nopt 8 s_1gg = false := by decide +kernel
def s_1gh : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6j,v_6,v_2e,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gh : nopt 8 s_1gh = false := by decide +kernel
def s_1gi : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6j,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gi : nopt 8 s_1gi = false := by decide +kernel
def s_1gj : List Nat := [v_6k,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gj : nopt 8 s_1gj = false := by decide +kernel
def s_1gk : List Nat := [v_1,v_6l,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gk : nopt 8 s_1gk = false := by decide +kernel
def s_1gl : List Nat := [v_1,v_2,v_6m,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gl : nopt 8 s_1gl = false := by decide +kernel
def s_1gm : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gm : nopt 8 s_1gm = false := by decide +kernel
def s_1gn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_2f,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gn : nopt 8 s_1gn = false := by decide +kernel
def s_1go : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2f,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1go : nopt 8 s_1go = false := by decide +kernel
def s_1gp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_2f,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gp : nopt 8 s_1gp = false := by decide +kernel
def s_1gq : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_6n,v_7]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gq : nopt 8 s_1gq = false := by decide +kernel
def s_1gr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_6n,v_7,v_2f]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gr : nopt 8 s_1gr = false := by decide +kernel
def s_1gs : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_6n,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gs : nopt 8 s_1gs = false := by decide +kernel
def s_1gt : List Nat := [v_6o,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gt : nopt 8 s_1gt = false := by decide +kernel
def s_1gu : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_3y,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gu : nopt 8 s_1gu = false := by decide +kernel
def s_1gv : List Nat := [v_6p,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gv : nopt 8 s_1gv = false := by decide +kernel
def s_1gw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_50,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gw : nopt 8 s_1gw = false := by decide +kernel
def s_1gx : List Nat := [v_6q,v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gx : nopt 8 s_1gx = false := by decide +kernel
def s_1gy : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_2n,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gy : nopt 8 s_1gy = false := by decide +kernel
def s_1gz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_6c,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1gz : nopt 8 s_1gz = false := by decide +kernel
def s_1h0 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h0 : nopt 8 s_1h0 = false := by decide +kernel
def s_1h1 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h1 : nopt 8 s_1h1 = false := by decide +kernel
def s_1h2 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h2 : nopt 8 s_1h2 = false := by decide +kernel
def s_1h3 : List Nat := [v_1,v_2,v_3,v_4,v_f,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h3 : nopt 8 s_1h3 = false := by decide +kernel
def s_1h4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h4 : nopt 8 s_1h4 = false := by decide +kernel
def s_1h5 : List Nat := [v_1,v_2,v_3,v_4,v_f,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h5 : nopt 8 s_1h5 = false := by decide +kernel
def s_1h6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h6 : nopt 8 s_1h6 = false := by decide +kernel
def s_1h7 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_6r]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h7 : nopt 8 s_1h7 = false := by decide +kernel
def s_1h8 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6s,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h8 : nopt 8 s_1h8 = false := by decide +kernel
def s_1h9 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1h9 : nopt 8 s_1h9 = false := by decide +kernel
def s_1ha : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_8,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ha : nopt 8 s_1ha = false := by decide +kernel
def s_1hb : List Nat := [v_6o,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hb : nopt 8 s_1hb = false := by decide +kernel
def s_1hc : List Nat := [v_6p,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hc : nopt 8 s_1hc = false := by decide +kernel
def s_1hd : List Nat := [v_6q,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hd : nopt 8 s_1hd = false := by decide +kernel
def s_1he : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1he : nopt 8 s_1he = false := by decide +kernel
def s_1hf : List Nat := [v_1,v_2,v_3,v_4,v_6,v_f,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hf : nopt 8 s_1hf = false := by decide +kernel
def s_1hg : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hg : nopt 8 s_1hg = false := by decide +kernel
def s_1hh : List Nat := [v_1,v_2,v_3,v_4,v_6,v_f,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hh : nopt 8 s_1hh = false := by decide +kernel
def s_1hi : List Nat := [v_1,v_2,v_3,v_4,v_5,v_f,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hi : nopt 8 s_1hi = false := by decide +kernel
def s_1hj : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8,v_6r]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hj : nopt 8 s_1hj = false := by decide +kernel
def s_1hk : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_6s,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hk : nopt 8 s_1hk = false := by decide +kernel
def s_1hl : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_f,v_7,v_5u]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hl : nopt 8 s_1hl = false := by decide +kernel
def s_1hm : List Nat := [v_6t,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hm : nopt 8 s_1hm = false := by decide +kernel
def s_1hn : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_3z,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hn : nopt 8 s_1hn = false := by decide +kernel
def s_1ho : List Nat := [v_1,v_6u,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ho : nopt 8 s_1ho = false := by decide +kernel
def s_1hp : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_51,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hp : nopt 8 s_1hp = false := by decide +kernel
def s_1hq : List Nat := [v_6v,v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hq : nopt 8 s_1hq = false := by decide +kernel
def s_1hr : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_2o,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hr : nopt 8 s_1hr = false := by decide +kernel
def s_1hs : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_6d,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hs : nopt 8 s_1hs = false := by decide +kernel
def s_1ht : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ht : nopt 8 s_1ht = false := by decide +kernel
def s_1hu : List Nat := [v_1,v_2,v_3,v_4,v_5,v_5,v_6,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hu : nopt 8 s_1hu = false := by decide +kernel
def s_1hv : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hv : nopt 8 s_1hv = false := by decide +kernel
def s_1hw : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_6r]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hw : nopt 8 s_1hw = false := by decide +kernel
def s_1hx : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_6w,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hx : nopt 8 s_1hx = false := by decide +kernel
def s_1hy : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hy : nopt 8 s_1hy = false := by decide +kernel
def s_1hz : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_8,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1hz : nopt 8 s_1hz = false := by decide +kernel
def s_1i0 : List Nat := [v_6t,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i0 : nopt 8 s_1i0 = false := by decide +kernel
def s_1i1 : List Nat := [v_1,v_6u,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i1 : nopt 8 s_1i1 = false := by decide +kernel
def s_1i2 : List Nat := [v_6v,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i2 : nopt 8 s_1i2 = false := by decide +kernel
def s_1i3 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_g,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i3 : nopt 8 s_1i3 = false := by decide +kernel
def s_1i4 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_g,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i4 : nopt 8 s_1i4 = false := by decide +kernel
def s_1i5 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_6w,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i5 : nopt 8 s_1i5 = false := by decide +kernel
def s_1i6 : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_g,v_5v]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i6 : nopt 8 s_1i6 = false := by decide +kernel
def s_1i7 : List Nat := [v_6x,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i7 : nopt 8 s_1i7 = false := by decide +kernel
def s_1i8 : List Nat := [v_1,v_6y,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i8 : nopt 8 s_1i8 = false := by decide +kernel
def s_1i9 : List Nat := [v_6z,v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1i9 : nopt 8 s_1i9 = false := by decide +kernel
def s_1ia : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_28,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ia : nopt 8 s_1ia = false := by decide +kernel
def s_1ib : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_70,v_8]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ib : nopt 8 s_1ib = false := by decide +kernel
def s_1ic : List Nat := [v_1,v_2,v_3,v_4,v_5,v_6,v_7,v_28,v_62]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem c_1ic : nopt 8 s_1ic = false := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed0 : dead 9 child0 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed1 : dead 9 child1 = true := by
  apply closeShared _ [s_x,s_y,s_1,s_2,s_z,s_z,s_10,s_11,s_12,s_13,s_14,s_15,s_16,s_17,s_18,s_0,s_19,s_1a,s_1b,s_1c,s_1d,s_1e,s_1f,s_1g,s_1,s_4,s_z,s_z,s_1h,s_1i,s_1j,s_1k,s_1l,s_1m,s_1n,s_1o,s_1p,s_1q,s_1r,s_1s,s_1t,s_1u,s_1v,s_0,s_1w,s_1x,s_1y,s_1z,s_20,s_21,s_22,s_23,s_24,s_25,s_26,s_27] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_x,c_y,c_1,c_2,c_z,c_10,c_11,c_12,c_13,c_14,c_15,c_16,c_17,c_18,c_0,c_19,c_1a,c_1b,c_1c,c_1d,c_1e,c_1f,c_1g,c_4,c_1h,c_1i,c_1j,c_1k,c_1l,c_1m,c_1n,c_1o,c_1p,c_1q,c_1r,c_1s,c_1t,c_1u,c_1v,c_1w,c_1x,c_1y,c_1z,c_20,c_21,c_22,c_23,c_24,c_25,c_26,c_27,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed2 : dead 9 child2 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed3 : dead 9 child3 = true := by
  apply closeShared _ [s_28,s_18,s_0,s_19,s_29,s_2a,s_2b,s_2c,s_2d,s_1,s_3,s_2e,s_2e,s_2f,s_2g,s_2h,s_2i,s_2j,s_2k,s_2l,s_2m,s_2n,s_2o,s_2p,s_1,s_4,s_2e,s_2e,s_2q,s_2r,s_2s,s_2t,s_2u,s_2v,s_2w,s_2x,s_2y,s_2z,s_30,s_31,s_32,s_33,s_34,s_0,s_35,s_36,s_37,s_38,s_39,s_3a,s_3b,s_3c,s_3d,s_3e,s_3f,s_3g] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_28,c_18,c_0,c_19,c_29,c_2a,c_2b,c_2c,c_2d,c_1,c_3,c_2e,c_2f,c_2g,c_2h,c_2i,c_2j,c_2k,c_2l,c_2m,c_2n,c_2o,c_2p,c_4,c_2q,c_2r,c_2s,c_2t,c_2u,c_2v,c_2w,c_2x,c_2y,c_2z,c_30,c_31,c_32,c_33,c_34,c_35,c_36,c_37,c_38,c_39,c_3a,c_3b,c_3c,c_3d,c_3e,c_3f,c_3g,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed4 : dead 9 child4 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed5 : dead 9 child5 = true := by
  apply closeShared _ [s_1k,s_3h,s_3i,s_3j,s_3k,s_0,s_1w,s_2t,s_3l,s_3m,s_3n,s_3o,s_0,s_35,s_3p,s_3q,s_3r,s_1,s_4,s_3s,s_3s,s_3t,s_3u,s_3v,s_3w,s_3x,s_3y,s_3z,s_40,s_41,s_42,s_43,s_44,s_45,s_46,s_47,s_48,s_49,s_4a,s_4b,s_4c,s_1,s_9,s_3s,s_3s] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_1k,c_3h,c_3i,c_3j,c_3k,c_0,c_1w,c_2t,c_3l,c_3m,c_3n,c_3o,c_35,c_3p,c_3q,c_3r,c_1,c_4,c_3s,c_3t,c_3u,c_3v,c_3w,c_3x,c_3y,c_3z,c_40,c_41,c_42,c_43,c_44,c_45,c_46,c_47,c_48,c_49,c_4a,c_4b,c_4c,c_9,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed6 : dead 9 child6 = true := by
  apply closeShared _ [s_0,s_4d,s_4e,s_4f,s_4g,s_4h,s_0,s_4i,s_4j,s_4k,s_4l,s_4m,s_4n,s_1,s_4n,s_4,s_4n,s_1,s_4n,s_5,s_0,s_4o,s_0,s_4p,s_0,s_4q,s_0,s_4r,s_4s,s_4t,s_4u,s_4v,s_4w,s_4x,s_4y,s_4z,s_50,s_51,s_52,s_53,s_54,s_55,s_56] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_4d,c_4e,c_4f,c_4g,c_4h,c_4i,c_4j,c_4k,c_4l,c_4m,c_4n,c_1,c_4,c_5,c_4o,c_4p,c_4q,c_4r,c_4s,c_4t,c_4u,c_4v,c_4w,c_4x,c_4y,c_4z,c_50,c_51,c_52,c_53,c_54,c_55,c_56,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed7 : dead 9 child7 = true := by
  apply closeShared _ [s_i,s_57,s_58,s_59,s_5a,s_5b,s_5c,s_5d,s_5e,s_5f,s_5g,s_5h,s_5i,s_i,s_5j,s_5k,s_5l,s_5m,s_5n,s_5o,s_5p,s_5q,s_5r,s_5s,s_5t,s_5u,s_5v,s_i,s_5w,s_5x,s_5y,s_5z,s_60,s_61,s_62,s_63,s_64,s_65,s_66,s_i,s_67,s_68,s_i,s_69,s_6a,s_6b,s_6c,s_6d,s_6e,s_6f,s_i,s_6g,s_6h,s_6i,s_6j,s_6k,s_6l,s_6m,s_6n,s_6o,s_6p,s_6q] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_i,c_57,c_58,c_59,c_5a,c_5b,c_5c,c_5d,c_5e,c_5f,c_5g,c_5h,c_5i,c_5j,c_5k,c_5l,c_5m,c_5n,c_5o,c_5p,c_5q,c_5r,c_5s,c_5t,c_5u,c_5v,c_5w,c_5x,c_5y,c_5z,c_60,c_61,c_62,c_63,c_64,c_65,c_66,c_67,c_68,c_69,c_6a,c_6b,c_6c,c_6d,c_6e,c_6f,c_6g,c_6h,c_6i,c_6j,c_6k,c_6l,c_6m,c_6n,c_6o,c_6p,c_6q,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed8 : dead 9 child8 = true := by
  apply closeShared _ [s_j,s_6r,s_i,s_j,s_1e,s_1f,s_6s,s_6t,s_6u,s_6v,s_6w,s_6x,s_6y,s_6z,s_70,s_71,s_72,s_j,s_73,s_74,s_i,s_j,s_2n,s_2o,s_75,s_76,s_77,s_78,s_79,s_7a,s_7b,s_7c,s_7d,s_7e,s_7f,s_j,s_7g,s_7h,s_7i,s_7j,s_7k,s_7i,s_7l,s_7m,s_5y,s_7n,s_7o,s_7p,s_60,s_7q,s_7r,s_7s,s_62,s_7t,s_7u,s_7v,s_i,s_j,s_3p,s_3q,s_7n,s_7w,s_7q,s_7x,s_7t,s_7y,s_7z,s_80,s_81,s_j,s_82,s_83,s_j,s_84,s_85,s_86,s_87,s_88,s_89,s_8a,s_j,s_8b,s_8c,s_8d,s_8e,s_8f,s_8g,s_8h,s_8i,s_8j,s_8k,s_8l] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_j,c_6r,c_i,c_1e,c_1f,c_6s,c_6t,c_6u,c_6v,c_6w,c_6x,c_6y,c_6z,c_70,c_71,c_72,c_73,c_74,c_2n,c_2o,c_75,c_76,c_77,c_78,c_79,c_7a,c_7b,c_7c,c_7d,c_7e,c_7f,c_7g,c_7h,c_7i,c_7j,c_7k,c_7l,c_7m,c_5y,c_7n,c_7o,c_7p,c_60,c_7q,c_7r,c_7s,c_62,c_7t,c_7u,c_7v,c_3p,c_3q,c_7w,c_7x,c_7y,c_7z,c_80,c_81,c_82,c_83,c_84,c_85,c_86,c_87,c_88,c_89,c_8a,c_8b,c_8c,c_8d,c_8e,c_8f,c_8g,c_8h,c_8i,c_8j,c_8k,c_8l,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed9 : dead 9 child9 = true := by
  apply closeShared _ [s_k,s_8m,s_58,s_8n,s_8o,s_8p,s_8n,s_8q,s_8r,s_8s,s_8t,s_8u,s_8v,s_8w,s_8x,s_8y,s_8z,s_k,s_90,s_91,s_5l,s_92,s_93,s_94,s_92,s_95,s_96,s_97,s_98,s_99,s_9a,s_9b,s_9c,s_9d,s_9e,s_k,s_9f,s_9g,s_9h,s_9i,s_7k,s_9h,s_7l,s_9j,s_i,s_k,s_9k,s_9l,s_i,s_k,s_9m,s_9n,s_i,s_k,s_9o,s_9p,s_64,s_9q,s_65,s_9r,s_9s,s_9t,s_9u,s_9v,s_9w,s_9x,s_9y,s_9z,s_9q,s_9r,s_a0,s_k,s_a1,s_a2,s_k,s_a3,s_a4,s_a5,s_a6,s_a7,s_a8,s_a9,s_k,s_aa,s_ab,s_ac,s_ad,s_ae,s_af,s_ag,s_ah,s_ai,s_aj,s_ak] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_k,c_8m,c_58,c_8n,c_8o,c_8p,c_8q,c_8r,c_8s,c_8t,c_8u,c_8v,c_8w,c_8x,c_8y,c_8z,c_90,c_91,c_5l,c_92,c_93,c_94,c_95,c_96,c_97,c_98,c_99,c_9a,c_9b,c_9c,c_9d,c_9e,c_9f,c_9g,c_9h,c_9i,c_7k,c_7l,c_9j,c_i,c_9k,c_9l,c_9m,c_9n,c_9o,c_9p,c_64,c_9q,c_65,c_9r,c_9s,c_9t,c_9u,c_9v,c_9w,c_9x,c_9y,c_9z,c_a0,c_a1,c_a2,c_a3,c_a4,c_a5,c_a6,c_a7,c_a8,c_a9,c_aa,c_ab,c_ac,c_ad,c_ae,c_af,c_ag,c_ah,c_ai,c_aj,c_ak,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed10 : dead 9 child10 = true := by
  apply closeShared _ [s_k,s_1g,s_6s,s_al,s_am,s_1m,s_an,s_ao,s_ap,s_aq,s_k,s_2p,s_75,s_ar,s_as,s_2v,s_at,s_au,s_av,s_aw,s_4s,s_4t,s_4u,s_7l,s_7m,s_9j,s_1,s_4,s_ax,s_9h,s_ax,s_9j,s_9u,s_ay,s_9w,s_az,s_9y,s_b0,s_k,s_3r,s_1,s_5,s_ax,s_7i,s_ax,s_7m,s_j,s_b1,s_j,s_b2,s_j,s_b3,s_7z,s_b4,s_80,s_b5,s_b6,s_b7,s_b8,s_b9,s_ba,s_bb,s_bc,s_b4,s_bd,s_3v,s_be,s_bf,s_bg,s_bh,s_bi,s_bj,s_bk,s_bl,s_bm,s_bn,s_bo] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_k,c_1g,c_6s,c_al,c_am,c_1m,c_an,c_ao,c_ap,c_aq,c_2p,c_75,c_ar,c_as,c_2v,c_at,c_au,c_av,c_aw,c_4s,c_4t,c_4u,c_7l,c_7m,c_9j,c_1,c_4,c_ax,c_9h,c_9u,c_ay,c_9w,c_az,c_9y,c_b0,c_3r,c_5,c_7i,c_j,c_b1,c_b2,c_b3,c_7z,c_b4,c_80,c_b5,c_b6,c_b7,c_b8,c_b9,c_ba,c_bb,c_bc,c_bd,c_3v,c_be,c_bf,c_bg,c_bh,c_bi,c_bj,c_bk,c_bl,c_bm,c_bn,c_bo,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed11 : dead 9 child11 = true := by
  apply closeShared _ [s_0,s_bp,s_bq,s_br,s_0,s_bs,s_bt,s_bu,s_b6,s_1,s_b6,s_4,s_0,s_bv,s_bw,s_bx,s_b6,s_1,s_b6,s_6,s_0,s_by,s_bz,s_c0,s_0,s_c1,s_c2,s_c3,s_0,s_c4,s_c5,s_c6,s_c7,s_c8,s_c9,s_ca,s_cb,s_cc,s_cd,s_ce,s_5y,s_7n,s_9u,s_cf,s_cg,s_ch,s_ci,s_cj,s_ck,s_cl,s_cm,s_cn,s_co,s_cp,s_cq,s_cr,s_cs,s_ct,s_cu] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_bp,c_bq,c_br,c_bs,c_bt,c_bu,c_b6,c_1,c_4,c_bv,c_bw,c_bx,c_6,c_by,c_bz,c_c0,c_c1,c_c2,c_c3,c_c4,c_c5,c_c6,c_c7,c_c8,c_c9,c_ca,c_cb,c_cc,c_cd,c_ce,c_5y,c_7n,c_9u,c_cf,c_cg,c_ch,c_ci,c_cj,c_ck,c_cl,c_cm,c_cn,c_co,c_cp,c_cq,c_cr,c_cs,c_ct,c_cu,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed12 : dead 9 child12 = true := by
  apply closeShared _ [s_1h,s_cv,s_cw,s_1p,s_cx,s_cy,s_cz,s_d0,s_2q,s_d1,s_d2,s_2y,s_d3,s_d4,s_d5,s_d6,s_7o,s_7p,s_ay,s_cf,s_cg,s_ch,s_1,s_4,s_d7,s_d7,s_d8,s_d9,s_4n,s_b7,s_da,s_1,s_6,s_d7,s_d7,s_db,s_dc,s_dd,s_de,s_df,s_dg,s_dh,s_di,s_dj,s_b8,s_dk,s_ba,s_dl,s_dm,s_42,s_dn,s_do,s_dp,s_dq,s_dr,s_ds] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_1h,c_cv,c_cw,c_1p,c_cx,c_cy,c_cz,c_d0,c_2q,c_d1,c_d2,c_2y,c_d3,c_d4,c_d5,c_d6,c_7o,c_7p,c_ay,c_cf,c_cg,c_ch,c_1,c_4,c_d7,c_d8,c_d9,c_4n,c_b7,c_da,c_6,c_db,c_dc,c_dd,c_de,c_df,c_dg,c_dh,c_di,c_dj,c_b8,c_dk,c_ba,c_dl,c_dm,c_42,c_dn,c_do,c_dp,c_dq,c_dr,c_ds,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed13 : dead 9 child13 = true := by
  apply closeShared _ [s_0,s_dt,s_du,s_dv,s_0,s_dw,s_dx,s_dy,s_b8,s_1,s_b8,s_4,s_0,s_dz,s_e0,s_e1,s_0,s_e2,s_e3,s_e4,s_b8,s_1,s_b8,s_7,s_0,s_e5,s_e6,s_e7,s_0,s_e8,s_e9,s_ea,s_1i,s_eb,s_ec,s_ed,s_ee,s_ef,s_eg,s_eh,s_ei,s_ej,s_60,s_7q,s_9w,s_ek,s_el,s_em,s_en,s_eo,s_ep,s_eq,s_er,s_es,s_et,s_eu,s_ev,s_ew,s_ex,s_ey,s_ez] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_dt,c_du,c_dv,c_dw,c_dx,c_dy,c_b8,c_1,c_4,c_dz,c_e0,c_e1,c_e2,c_e3,c_e4,c_7,c_e5,c_e6,c_e7,c_e8,c_e9,c_ea,c_1i,c_eb,c_ec,c_ed,c_ee,c_ef,c_eg,c_eh,c_ei,c_ej,c_60,c_7q,c_9w,c_ek,c_el,c_em,c_en,c_eo,c_ep,c_eq,c_er,c_es,c_et,c_eu,c_ev,c_ew,c_ex,c_ey,c_ez,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed14 : dead 9 child14 = true := by
  apply closeShared _ [s_f0,s_f1,s_f2,s_f3,s_1r,s_f4,s_2r,s_f5,s_f6,s_32,s_f7,s_f8,s_f9,s_fa,s_7r,s_7s,s_az,s_d8,s_ek,s_el,s_em,s_1,s_4,s_fb,s_fb,s_fc,s_4n,s_b9,s_fd,s_fe,s_b6,s_dk,s_ff,s_fg,s_fh,s_fi,s_1,s_7,s_fb,s_fb,s_fj,s_fk,s_fl,s_fm,s_ba,s_fn,s_fo,s_47,s_fp,s_fq,s_fr] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_f0,c_f1,c_f2,c_f3,c_1r,c_f4,c_2r,c_f5,c_f6,c_32,c_f7,c_f8,c_f9,c_fa,c_7r,c_7s,c_az,c_d8,c_ek,c_el,c_em,c_1,c_4,c_fb,c_fc,c_4n,c_b9,c_fd,c_fe,c_b6,c_dk,c_ff,c_fg,c_fh,c_fi,c_7,c_fj,c_fk,c_fl,c_fm,c_ba,c_fn,c_fo,c_47,c_fp,c_fq,c_fr,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed15 : dead 9 child15 = true := by
  apply closeShared _ [s_0,s_fs,s_ft,s_fu,s_0,s_fv,s_fw,s_fx,s_ba,s_1,s_ba,s_4,s_0,s_fy,s_fz,s_g0,s_0,s_g1,s_g2,s_g3,s_0,s_g4,s_g5,s_g6,s_ba,s_1,s_ba,s_8,s_0,s_g7,s_g8,s_g9,s_ga,s_gb,s_gc,s_gd,s_ge,s_2s,s_gf,s_gg,s_gh,s_gi,s_62,s_7t,s_9y,s_gj,s_gk,s_gl,s_gm,s_gn,s_go,s_gp,s_gq,s_gr,s_gs,s_gt,s_gu,s_gv,s_gw,s_gx,s_gy] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_fs,c_ft,c_fu,c_fv,c_fw,c_fx,c_ba,c_1,c_4,c_fy,c_fz,c_g0,c_g1,c_g2,c_g3,c_g4,c_g5,c_g6,c_8,c_g7,c_g8,c_g9,c_ga,c_gb,c_gc,c_gd,c_ge,c_2s,c_gf,c_gg,c_gh,c_gi,c_62,c_7t,c_9y,c_gj,c_gk,c_gl,c_gm,c_gn,c_go,c_gp,c_gq,c_gr,c_gs,c_gt,c_gu,c_gv,c_gw,c_gx,c_gy,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed16 : dead 9 child16 = true := by
  apply closeShared _ [s_1j,s_gz,s_h0,s_h1,s_h2,s_h3,s_1v,s_h4,s_h5,s_h6,s_h7,s_h8,s_34,s_h9,s_7u,s_7v,s_b0,s_d9,s_fc,s_gj,s_gk,s_gl,s_1,s_4,s_ha,s_ha,s_4n,s_bb,s_hb,s_hc,s_hd,s_b6,s_dl,s_he,s_hf,s_hg,s_hh,s_b8,s_fn,s_hi,s_hj,s_hk,s_1,s_8,s_ha,s_ha,s_hl,s_hm,s_hn,s_ho,s_4c] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_1j,c_gz,c_h0,c_h1,c_h2,c_h3,c_1v,c_h4,c_h5,c_h6,c_h7,c_h8,c_34,c_h9,c_7u,c_7v,c_b0,c_d9,c_fc,c_gj,c_gk,c_gl,c_1,c_4,c_ha,c_4n,c_bb,c_hb,c_hc,c_hd,c_b6,c_dl,c_he,c_hf,c_hg,c_hh,c_b8,c_fn,c_hi,c_hj,c_hk,c_8,c_hl,c_hm,c_hn,c_ho,c_4c,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed17 : dead 9 child17 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed18 : dead 9 child18 = true := by
  apply closeShared _ [s_1,s_2,s_hp,s_hp,s_x,s_hq,s_hr,s_hs,s_ht,s_hu,s_hv,s_hw,s_hx,s_hy,s_1,s_3,s_hp,s_hp,s_28,s_hz,s_i0,s_i1,s_i2,s_i3,s_i4,s_i5,s_i6,s_i7,s_0,s_19,s_i8,s_i9,s_ia,s_ib,s_ic,s_id,s_ie,s_if,s_0,s_ig,s_ih,s_ii,s_57,s_6r,s_8m,s_ij,s_ik,s_il,s_im,s_in,s_io,s_ip,s_iq,s_ir,s_is,s_it,s_iu] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_1,c_2,c_hp,c_x,c_hq,c_hr,c_hs,c_ht,c_hu,c_hv,c_hw,c_hx,c_hy,c_3,c_28,c_hz,c_i0,c_i1,c_i2,c_i3,c_i4,c_i5,c_i6,c_i7,c_0,c_19,c_i8,c_i9,c_ia,c_ib,c_ic,c_id,c_ie,c_if,c_ig,c_ih,c_ii,c_57,c_6r,c_8m,c_ij,c_ik,c_il,c_im,c_in,c_io,c_ip,c_iq,c_ir,c_is,c_it,c_iu,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed19 : dead 9 child19 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed20 : dead 9 child20 = true := by
  apply closeShared _ [s_d,s_hw,s_hx,s_d,s_15,s_16,s_iv,s_iw,s_ix,s_iy,s_iz,s_j0,s_j1,s_j2,s_j3,s_j4,s_j5,s_j6,s_j7,s_j8,s_j7,s_j9,s_d,s_2c,s_ja,s_jb,s_jc,s_jd,s_je,s_jf,s_jg,s_jh,s_ji,s_jj,s_jk,s_d,s_ig,s_jl,s_4h,s_5j,s_73,s_90,s_aq,s_ca,s_d0,s_ee,s_f4,s_ge,s_h4,s_d,s_jm,s_d,s_jn,s_d,s_jo,s_d,s_jp,s_jq,s_jr,s_js,s_d,s_jt,s_ju,s_d,s_jv,s_jw,s_jx,s_jy,s_jz,s_d,s_k0,s_k1,s_k2,s_k3,s_k4,s_k5,s_k6,s_k7,s_k8] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_d,c_hw,c_hx,c_15,c_16,c_iv,c_iw,c_ix,c_iy,c_iz,c_j0,c_j1,c_j2,c_j3,c_j4,c_j5,c_j6,c_j7,c_j8,c_j9,c_2c,c_ja,c_jb,c_jc,c_jd,c_je,c_jf,c_jg,c_jh,c_ji,c_jj,c_jk,c_ig,c_jl,c_4h,c_5j,c_73,c_90,c_aq,c_ca,c_d0,c_ee,c_f4,c_ge,c_h4,c_jm,c_jn,c_jo,c_jp,c_jq,c_jr,c_js,c_jt,c_ju,c_jv,c_jw,c_jx,c_jy,c_jz,c_k0,c_k1,c_k2,c_k3,c_k4,c_k5,c_k6,c_k7,c_k8,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed21 : dead 9 child21 = true := by
  apply closeShared _ [s_hy,s_17,s_k9,s_ka,s_kb,s_kc,s_d,s_j9,s_1,s_2,s_kd,s_kd,s_ke,s_kf,s_kg,s_d,s_kh,s_0,s_ii,s_5k,s_74,s_91,s_d,s_3k,s_0,s_1w,s_ki,s_kj,s_kk,s_kl,s_km,s_kn,s_ko,s_kp,s_kq,s_kr,s_ks,s_kt,s_ku,s_kv,s_kw,s_kx,s_ky,s_kz,s_l0,s_l1,s_l2,s_l3,s_l4,s_l5,s_l6,s_l7,s_1,s_9,s_kd,s_j7,s_kd,s_j9] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_hy,c_17,c_k9,c_ka,c_kb,c_kc,c_d,c_j9,c_1,c_2,c_kd,c_ke,c_kf,c_kg,c_kh,c_0,c_ii,c_5k,c_74,c_91,c_3k,c_1w,c_ki,c_kj,c_kk,c_kl,c_km,c_kn,c_ko,c_kp,c_kq,c_kr,c_ks,c_kt,c_ku,c_kv,c_kw,c_kx,c_ky,c_kz,c_l0,c_l1,c_l2,c_l3,c_l4,c_l5,c_l6,c_l7,c_9,c_j7,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed22 : dead 9 child22 = true := by
  apply closeShared _ [s_am,s_1,s_am,s_2,s_0,s_l8,s_l9,s_la,s_0,s_lb,s_lc,s_ld,s_am,s_1,s_am,s_5,s_0,s_le,s_lf,s_lg,s_0,s_lh,s_li,s_lj,s_0,s_lk,s_ll,s_lm,s_0,s_ln,s_lo,s_lp,s_y,s_lq,s_lr,s_ls,s_lt,s_lu,s_lv,s_iv,s_lw,s_lx,s_ly,s_lz,s_58,s_6s,s_8n,s_m0,s_m1,s_m2,s_m3,s_m4,s_m5,s_m6,s_m7,s_m8,s_m9,s_ma,s_mb] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_am,c_1,c_2,c_0,c_l8,c_l9,c_la,c_lb,c_lc,c_ld,c_5,c_le,c_lf,c_lg,c_lh,c_li,c_lj,c_lk,c_ll,c_lm,c_ln,c_lo,c_lp,c_y,c_lq,c_lr,c_ls,c_lt,c_lu,c_lv,c_iv,c_lw,c_lx,c_ly,c_lz,c_58,c_6s,c_8n,c_m0,c_m1,c_m2,c_m3,c_m4,c_m5,c_m6,c_m7,c_m8,c_m9,c_ma,c_mb,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed23 : dead 9 child23 = true := by
  apply closeShared _ [s_hq,s_lq,s_lr,s_ls,s_1,s_2,s_mc,s_mc,s_md,s_me,s_mf,s_mg,s_mh,s_iw,s_ix,s_k9,s_mi,s_as,s_i9,s_mj,s_mk,s_ml,s_mm,s_8o,s_al,s_8p,s_4n,s_1m,s_1,s_5,s_mc,s_mc,s_mn,s_mo,s_mp,s_mq,s_cw,s_mr,s_f3,s_ms,s_h3,s_mt,s_bc,s_mp,s_bd,s_kl,s_mu,s_mv,s_mw,s_mx,s_my,s_mz,s_n0,s_n1,s_n2,s_n3,s_n4] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_hq,c_lq,c_lr,c_ls,c_1,c_2,c_mc,c_md,c_me,c_mf,c_mg,c_mh,c_iw,c_ix,c_k9,c_mi,c_as,c_i9,c_mj,c_mk,c_ml,c_mm,c_8o,c_al,c_8p,c_4n,c_1m,c_5,c_mn,c_mo,c_mp,c_mq,c_cw,c_mr,c_f3,c_ms,c_h3,c_mt,c_bc,c_bd,c_kl,c_mu,c_mv,c_mw,c_mx,c_my,c_mz,c_n0,c_n1,c_n2,c_n3,c_n4,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed24 : dead 9 child24 = true := by
  apply closeShared _ [s_cw,s_1,s_cw,s_2,s_0,s_n5,s_n6,s_n7,s_0,s_n8,s_n9,s_na,s_0,s_nb,s_nc,s_nd,s_cw,s_1,s_cw,s_6,s_0,s_ne,s_nf,s_ng,s_0,s_nh,s_ni,s_nj,s_0,s_nk,s_nl,s_nm,s_nn,s_no,s_np,s_nq,s_nr,s_ns,s_iy,s_nt,s_nu,s_nv,s_nw,s_5a,s_6u,s_8r,s_nx,s_ny,s_nz,s_o0,s_o1,s_o2,s_o3,s_o4,s_o5,s_o6,s_o7,s_o8,s_o9,s_oa] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_cw,c_1,c_2,c_0,c_n5,c_n6,c_n7,c_n8,c_n9,c_na,c_nb,c_nc,c_nd,c_6,c_ne,c_nf,c_ng,c_nh,c_ni,c_nj,c_nk,c_nl,c_nm,c_nn,c_no,c_np,c_nq,c_nr,c_ns,c_iy,c_nt,c_nu,c_nv,c_nw,c_5a,c_6u,c_8r,c_nx,c_ny,c_nz,c_o0,c_o1,c_o2,c_o3,c_o4,c_o5,c_o6,c_o7,c_o8,c_o9,c_oa,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed25 : dead 9 child25 = true := by
  apply closeShared _ [s_hr,s_10,s_md,s_nn,s_no,s_np,s_1,s_2,s_ob,s_ob,s_oc,s_od,s_oe,s_of,s_iz,s_og,s_d2,s_ib,s_oh,s_oi,s_oj,s_ok,s_5b,s_6v,s_8s,s_cv,s_b6,s_1p,s_ol,s_am,s_mr,s_om,s_1,s_6,s_ob,s_ob,s_on,s_oo,s_op,s_oq,s_or,s_os,s_ot,s_f3,s_ou,s_ov,s_ow,s_h3,s_ox,s_dm,s_jy,s_oy,s_kt,s_oz,s_p0,s_p1,s_p2,s_p3,s_p4] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_hr,c_10,c_md,c_nn,c_no,c_np,c_1,c_2,c_ob,c_oc,c_od,c_oe,c_of,c_iz,c_og,c_d2,c_ib,c_oh,c_oi,c_oj,c_ok,c_5b,c_6v,c_8s,c_cv,c_b6,c_1p,c_ol,c_am,c_mr,c_om,c_6,c_on,c_oo,c_op,c_oq,c_or,c_os,c_ot,c_f3,c_ou,c_ov,c_ow,c_h3,c_ox,c_dm,c_jy,c_oy,c_kt,c_oz,c_p0,c_p1,c_p2,c_p3,c_p4,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed26 : dead 9 child26 = true := by
  apply closeShared _ [s_f3,s_1,s_f3,s_2,s_0,s_p5,s_0,s_p6,s_0,s_p7,s_0,s_p8,s_f3,s_1,s_f3,s_7,s_0,s_p9,s_0,s_pa,s_pb,s_pc,s_pd,s_pe,s_pf,s_j0,s_pg,s_ph,s_pi,s_pj,s_5c,s_6w,s_8t,s_pk,s_pl,s_pm,s_pn,s_po,s_pp,s_pq,s_pr,s_ps,s_pt,s_pu,s_pv] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_f3,c_1,c_2,c_0,c_p5,c_p6,c_p7,c_p8,c_7,c_p9,c_pa,c_pb,c_pc,c_pd,c_pe,c_pf,c_j0,c_pg,c_ph,c_pi,c_pj,c_5c,c_6w,c_8t,c_pk,c_pl,c_pm,c_pn,c_po,c_pp,c_pq,c_pr,c_ps,c_pt,c_pu,c_pv,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed27 : dead 9 child27 = true := by
  apply closeShared _ [s_a,s_29,s_pw,s_px,s_py,s_pz,s_q0,s_q1,s_q2,s_q3,s_q4,s_q5,s_q6,s_a,s_q7,s_q8,s_4e,s_5d,s_6x,s_8u,s_an,s_c7,s_cx,s_eb,s_q9,s_ga,s_gz,s_a,s_3h,s_a,s_qa,s_lt,s_qb,s_a,s_qc,s_qd,s_qe,s_qf,s_nq,s_qg,s_a,s_qh,s_qi,s_qj,s_qk,s_ql,s_qm,s_qn,s_qo,s_qp,s_qq,s_qr,s_qs,s_qt,s_qu,s_qv] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_a,c_29,c_pw,c_px,c_py,c_pz,c_q0,c_q1,c_q2,c_q3,c_q4,c_q5,c_q6,c_q7,c_q8,c_4e,c_5d,c_6x,c_8u,c_an,c_c7,c_cx,c_eb,c_q9,c_ga,c_gz,c_3h,c_qa,c_lt,c_qb,c_qc,c_qd,c_qe,c_qf,c_nq,c_qg,c_qh,c_qi,c_qj,c_qk,c_ql,c_qm,c_qn,c_qo,c_qp,c_qq,c_qr,c_qs,c_qt,c_qu,c_qv,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed28 : dead 9 child28 = true := by
  apply closeShared _ [s_a,s_b,s_hs,s_ht,s_a,s_b,s_11,s_12,s_lt,s_lu,s_me,s_mf,s_nq,s_nr,s_oc,s_od,s_qw,s_qx,s_qy,s_qw,s_qz,s_r0,s_qm,s_r1,s_r2,s_r3,s_a,s_b,s_j1,s_j2,s_ka,s_kb,s_b,s_2a,s_r4,s_r5,s_r6,s_r7,s_r8,s_r9,s_ra,s_rb,s_rc,s_rd,s_re,s_b,s_rf,s_rg,s_4f,s_5e,s_6y,s_8v,s_ao,s_c8,s_cy,s_ec,s_rh,s_gb,s_h0,s_b,s_3i,s_b,s_ri,s_lu,s_rj,s_b,s_rk,s_rl,s_rm,s_rn,s_nr,s_ou,s_ro,s_b,s_rp,s_rq,s_rr,s_rs,s_rt,s_ru,s_rv,s_r1,s_rw,s_rx,s_k2,s_ry,s_kz,s_rz,s_s0,s_s1,s_s2,s_s3,s_s4] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_a,c_b,c_hs,c_ht,c_11,c_12,c_lt,c_lu,c_me,c_mf,c_nq,c_nr,c_oc,c_od,c_qw,c_qx,c_qy,c_qz,c_r0,c_qm,c_r1,c_r2,c_r3,c_j1,c_j2,c_ka,c_kb,c_2a,c_r4,c_r5,c_r6,c_r7,c_r8,c_r9,c_ra,c_rb,c_rc,c_rd,c_re,c_rf,c_rg,c_4f,c_5e,c_6y,c_8v,c_ao,c_c8,c_cy,c_ec,c_rh,c_gb,c_h0,c_3i,c_ri,c_rj,c_rk,c_rl,c_rm,c_rn,c_ou,c_ro,c_rp,c_rq,c_rr,c_rs,c_rt,c_ru,c_rv,c_rw,c_rx,c_k2,c_ry,c_kz,c_rz,c_s0,c_s1,c_s2,c_s3,c_s4,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed29 : dead 9 child29 = true := by
  apply closeShared _ [s_c,s_2b,s_s5,s_s6,s_s7,s_s8,s_q0,s_s9,s_sa,s_sb,s_s9,s_sc,s_sd,s_se,s_sf,s_sg,s_sh,s_c,s_si,s_sj,s_4g,s_5f,s_6z,s_8w,s_ap,s_c9,s_cz,s_eb,s_ed,s_f0,s_f2,s_ed,s_sk,s_gc,s_h1,s_c,s_3j,s_c,s_sl,s_a,s_c,s_sm,s_sn,s_lv,s_so,s_c,s_sp,s_sq,s_sr,s_ss,s_a,s_c,s_st,s_su,s_ns,s_sv,s_c,s_sw,s_sx,s_sy,s_sz,s_t0,s_t1,s_t2,s_qy,s_t1,s_qz,s_t3,s_a,s_c,s_t4,s_t5,s_qo,s_t6,s_t7,s_t8,s_t9,s_ta,s_tb,s_tc,s_t6,s_td,s_te,s_tf,s_tg,s_th,s_ti,s_tj] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_c,c_2b,c_s5,c_s6,c_s7,c_s8,c_q0,c_s9,c_sa,c_sb,c_sc,c_sd,c_se,c_sf,c_sg,c_sh,c_si,c_sj,c_4g,c_5f,c_6z,c_8w,c_ap,c_c9,c_cz,c_eb,c_ed,c_f0,c_f2,c_sk,c_gc,c_h1,c_3j,c_sl,c_a,c_sm,c_sn,c_lv,c_so,c_sp,c_sq,c_sr,c_ss,c_st,c_su,c_ns,c_sv,c_sw,c_sx,c_sy,c_sz,c_t0,c_t1,c_t2,c_qy,c_qz,c_t3,c_t4,c_t5,c_qo,c_t6,c_t7,c_t8,c_t9,c_ta,c_tb,c_tc,c_td,c_te,c_tf,c_tg,c_th,c_ti,c_tj,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed30 : dead 9 child30 = true := by
  apply closeShared _ [s_c,s_hu,s_c,s_13,s_lv,s_mg,s_ns,s_oe,s_pd,s_pe,s_pf,s_qz,s_r0,s_t3,s_1,s_2,s_tk,s_t1,s_tk,s_t3,s_tb,s_tl,s_c,s_j3,s_j4,s_kc,s_r8,s_tm,s_f6,s_id,s_tn,s_to,s_tp,s_tq,s_5g,s_70,s_8x,s_ec,s_f1,s_b8,s_1r,s_b,s_tr,s_am,s_ms,s_ts,s_b,s_tt,s_cw,s_ow,s_tu,s_tv,s_tw,s_tx,s_1,s_7,s_tk,s_qw,s_tk,s_r0,s_b,s_ty,s_rx,s_tz,s_u0,s_u1,s_h3,s_u2,s_fo,s_k3,s_u3,s_l0,s_u4,s_u5,s_u6] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_c,c_hu,c_13,c_lv,c_mg,c_ns,c_oe,c_pd,c_pe,c_pf,c_qz,c_r0,c_t3,c_1,c_2,c_tk,c_t1,c_tb,c_tl,c_j3,c_j4,c_kc,c_r8,c_tm,c_f6,c_id,c_tn,c_to,c_tp,c_tq,c_5g,c_70,c_8x,c_ec,c_f1,c_b8,c_1r,c_b,c_tr,c_am,c_ms,c_ts,c_tt,c_cw,c_ow,c_tu,c_tv,c_tw,c_tx,c_7,c_qw,c_ty,c_rx,c_tz,c_u0,c_u1,c_h3,c_u2,c_fo,c_k3,c_u3,c_l0,c_u4,c_u5,c_u6,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed31 : dead 9 child31 = true := by
  apply closeShared _ [s_h3,s_1,s_h3,s_2,s_0,s_u7,s_u8,s_u9,s_0,s_ua,s_ub,s_uc,s_0,s_ud,s_ue,s_uf,s_0,s_ug,s_uh,s_ui,s_0,s_uj,s_uk,s_ul,s_h3,s_1,s_h3,s_8,s_0,s_um,s_un,s_uo,s_hv,s_qm,s_r1,s_tb,s_up,s_uq,s_ur,s_j5,s_us,s_ut,s_uu,s_uv,s_5h,s_71,s_8y,s_gd,s_uw,s_ux,s_uy,s_uz,s_v0,s_v1,s_v2,s_v3,s_v4,s_v5,s_v6,s_v7,s_v8] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_h3,c_1,c_2,c_0,c_u7,c_u8,c_u9,c_ua,c_ub,c_uc,c_ud,c_ue,c_uf,c_ug,c_uh,c_ui,c_uj,c_uk,c_ul,c_8,c_um,c_un,c_uo,c_hv,c_qm,c_r1,c_tb,c_up,c_uq,c_ur,c_j5,c_us,c_ut,c_uu,c_uv,c_5h,c_71,c_8y,c_gd,c_uw,c_ux,c_uy,c_uz,c_v0,c_v1,c_v2,c_v3,c_v4,c_v5,c_v6,c_v7,c_v8,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed32 : dead 9 child32 = true := by
  apply closeShared _ [s_14,s_mh,s_of,s_r2,s_r3,s_tl,s_up,s_uq,s_ur,s_1,s_2,s_v9,s_v9,s_j6,s_va,s_vb,s_vc,s_h8,s_if,s_vd,s_5i,s_72,s_8z,s_h2,s_ba,s_1v,s_ve,s_am,s_mt,s_vf,s_vg,s_vh,s_cw,s_ox,s_vi,s_vj,s_vk,s_f3,s_u2,s_vl,s_vm,s_vn,s_1,s_8,s_v9,s_v9,s_vo,s_vp,s_vq,s_ho,s_k7,s_vr,s_l7] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_14,c_mh,c_of,c_r2,c_r3,c_tl,c_up,c_uq,c_ur,c_1,c_2,c_v9,c_j6,c_va,c_vb,c_vc,c_h8,c_if,c_vd,c_5i,c_72,c_8z,c_h2,c_ba,c_1v,c_ve,c_am,c_mt,c_vf,c_vg,c_vh,c_cw,c_ox,c_vi,c_vj,c_vk,c_f3,c_u2,c_vl,c_vm,c_vn,c_8,c_vo,c_vp,c_vq,c_ho,c_k7,c_vr,c_l7,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed33 : dead 9 child33 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed34 : dead 9 child34 = true := by
  apply closeShared _ [s_h,s_i5,s_i6,s_h,s_1d,s_lz,s_mm,s_nw,s_ok,s_pj,s_q7,s_rf,s_si,s_tq,s_uv,s_vd,s_h,s_ig,s_vs,s_h,s_2k,s_2l,s_vt,s_vu,s_vv,s_vw,s_vx,s_vy,s_vz,s_w0,s_w1,s_w2,s_w3,s_w4,s_w5,s_w6,s_w5,s_w7,s_4m,s_5w,s_7g,s_9f,s_aw,s_ce,s_d6,s_ej,s_fa,s_gi,s_h9,s_h,s_w8,s_h,s_w9,s_h,s_wa,s_h,s_wb,s_wc,s_wd,s_we,s_h,s_wf,s_wg,s_h,s_wh,s_wi,s_wj,s_wk,s_wl,s_h,s_wm,s_wn,s_wo,s_wp,s_wq,s_wr,s_ws,s_wt,s_wu] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_h,c_i5,c_i6,c_1d,c_lz,c_mm,c_nw,c_ok,c_pj,c_q7,c_rf,c_si,c_tq,c_uv,c_vd,c_ig,c_vs,c_2k,c_2l,c_vt,c_vu,c_vv,c_vw,c_vx,c_vy,c_vz,c_w0,c_w1,c_w2,c_w3,c_w4,c_w5,c_w6,c_w7,c_4m,c_5w,c_7g,c_9f,c_aw,c_ce,c_d6,c_ej,c_fa,c_gi,c_h9,c_w8,c_w9,c_wa,c_wb,c_wc,c_wd,c_we,c_wf,c_wg,c_wh,c_wi,c_wj,c_wk,c_wl,c_wm,c_wn,c_wo,c_wp,c_wq,c_wr,c_ws,c_wt,c_wu,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed35 : dead 9 child35 = true := by
  apply closeShared _ [s_i7,s_q8,s_rg,s_sj,s_h,s_kh,s_0,s_ii,s_2m,s_wv,s_ww,s_wx,s_wy,s_h,s_w7,s_1,s_3,s_wz,s_wz,s_5x,s_7h,s_9g,s_h,s_3o,s_0,s_35,s_x0,s_x1,s_x2,s_x3,s_x4,s_x5,s_x6,s_x7,s_x8,s_x9,s_xa,s_xb,s_xc,s_xd,s_xe,s_xf,s_xg,s_xh,s_xi,s_xj,s_xk,s_xl,s_xm,s_xn,s_xo,s_xp,s_1,s_9,s_wz,s_w5,s_wz,s_w7] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_i7,c_q8,c_rg,c_sj,c_h,c_kh,c_0,c_ii,c_2m,c_wv,c_ww,c_wx,c_wy,c_w7,c_1,c_3,c_wz,c_5x,c_7h,c_9g,c_3o,c_35,c_x0,c_x1,c_x2,c_x3,c_x4,c_x5,c_x6,c_x7,c_x8,c_x9,c_xa,c_xb,c_xc,c_xd,c_xe,c_xf,c_xg,c_xh,c_xi,c_xj,c_xk,c_xl,c_xm,c_xn,c_xo,c_xp,c_9,c_w5,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed36 : dead 9 child36 = true := by
  apply closeShared _ [s_0,s_xq,s_xr,s_xs,s_as,s_1,s_as,s_3,s_0,s_xt,s_xu,s_xv,s_as,s_1,s_as,s_5,s_0,s_xw,s_xx,s_xy,s_0,s_xz,s_y0,s_y1,s_0,s_y2,s_y3,s_y4,s_0,s_y5,s_y6,s_y7,s_pw,s_r4,s_s5,s_ja,s_2d,s_y8,s_y9,s_ya,s_yb,s_yc,s_yd,s_vt,s_5l,s_75,s_92,s_ye,s_yf,s_yg,s_yh,s_yi,s_yj,s_yk,s_yl,s_ym,s_yn,s_yo,s_yp] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_xq,c_xr,c_xs,c_as,c_1,c_3,c_xt,c_xu,c_xv,c_5,c_xw,c_xx,c_xy,c_xz,c_y0,c_y1,c_y2,c_y3,c_y4,c_y5,c_y6,c_y7,c_pw,c_r4,c_s5,c_ja,c_2d,c_y8,c_y9,c_ya,c_yb,c_yc,c_yd,c_vt,c_5l,c_75,c_92,c_ye,c_yf,c_yg,c_yh,c_yi,c_yj,c_yk,c_yl,c_ym,c_yn,c_yo,c_yp,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed37 : dead 9 child37 = true := by
  apply closeShared _ [s_hz,s_mi,s_am,s_i9,s_px,s_r5,s_s6,s_jb,s_y8,s_y9,s_ya,s_1,s_3,s_yq,s_yq,s_yr,s_ys,s_yt,s_yu,s_yv,s_vu,s_vv,s_wv,s_93,s_ar,s_94,s_4n,s_2v,s_1,s_5,s_yq,s_yq,s_yw,s_yx,s_yy,s_yz,s_d2,s_z0,s_f6,s_z1,s_h8,s_z2,s_bc,s_yy,s_bd,s_x3,s_z3,s_z4,s_z5,s_z6,s_z7,s_z8,s_z9,s_za,s_zb,s_zc,s_zd] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_hz,c_mi,c_am,c_i9,c_px,c_r5,c_s6,c_jb,c_y8,c_y9,c_ya,c_1,c_3,c_yq,c_yr,c_ys,c_yt,c_yu,c_yv,c_vu,c_vv,c_wv,c_93,c_ar,c_94,c_4n,c_2v,c_5,c_yw,c_yx,c_yy,c_yz,c_d2,c_z0,c_f6,c_z1,c_h8,c_z2,c_bc,c_bd,c_x3,c_z3,c_z4,c_z5,c_z6,c_z7,c_z8,c_z9,c_za,c_zb,c_zc,c_zd,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed38 : dead 9 child38 = true := by
  apply closeShared _ [s_0,s_ze,s_zf,s_zg,s_d2,s_1,s_d2,s_3,s_0,s_zh,s_zi,s_zj,s_0,s_zk,s_zl,s_zm,s_d2,s_1,s_d2,s_6,s_0,s_zn,s_zo,s_zp,s_0,s_zq,s_zr,s_zs,s_0,s_zt,s_zu,s_zv,s_py,s_r6,s_s7,s_jc,s_zw,s_zx,s_zy,s_zz,s_100,s_101,s_vw,s_5n,s_77,s_96,s_102,s_103,s_104,s_105,s_106,s_107,s_108,s_109,s_10a,s_10b,s_10c,s_10d,s_10e,s_10f] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_ze,c_zf,c_zg,c_d2,c_1,c_3,c_zh,c_zi,c_zj,c_zk,c_zl,c_zm,c_6,c_zn,c_zo,c_zp,c_zq,c_zr,c_zs,c_zt,c_zu,c_zv,c_py,c_r6,c_s7,c_jc,c_zw,c_zx,c_zy,c_zz,c_100,c_101,c_vw,c_5n,c_77,c_96,c_102,c_103,c_104,c_105,c_106,c_107,c_108,c_109,c_10a,c_10b,c_10c,c_10d,c_10e,c_10f,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed39 : dead 9 child39 = true := by
  apply closeShared _ [s_i0,s_og,s_cw,s_ib,s_pz,s_r7,s_s8,s_jd,s_2f,s_yr,s_zw,s_zx,s_zy,s_1,s_3,s_10g,s_10g,s_10h,s_10i,s_10j,s_10k,s_vx,s_5o,s_78,s_97,s_d1,s_b6,s_2y,s_10l,s_as,s_z0,s_10m,s_1,s_6,s_10g,s_10g,s_10n,s_10o,s_10p,s_10q,s_10r,s_10s,s_10t,s_f6,s_10u,s_h8,s_10v,s_10w,s_10x,s_dm,s_wk,s_10y,s_xb,s_10z,s_110,s_111,s_112,s_113,s_114] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_i0,c_og,c_cw,c_ib,c_pz,c_r7,c_s8,c_jd,c_2f,c_yr,c_zw,c_zx,c_zy,c_1,c_3,c_10g,c_10h,c_10i,c_10j,c_10k,c_vx,c_5o,c_78,c_97,c_d1,c_b6,c_2y,c_10l,c_as,c_z0,c_10m,c_6,c_10n,c_10o,c_10p,c_10q,c_10r,c_10s,c_10t,c_f6,c_10u,c_h8,c_10v,c_10w,c_10x,c_dm,c_wk,c_10y,c_xb,c_10z,c_110,c_111,c_112,c_113,c_114,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed40 : dead 9 child40 = true := by
  apply closeShared _ [s_0,s_115,s_116,s_117,s_f6,s_1,s_f6,s_3,s_0,s_118,s_119,s_11a,s_0,s_11b,s_11c,s_11d,s_0,s_11e,s_11f,s_11g,s_f6,s_1,s_f6,s_7,s_0,s_11h,s_11i,s_11j,s_0,s_11k,s_11l,s_11m,s_i1,s_q0,s_r8,s_s9,s_je,s_11n,s_11o,s_11p,s_11q,s_11r,s_11s,s_vy,s_5p,s_79,s_98,s_ef,s_11t,s_11u,s_11v,s_11w,s_11x,s_11y,s_11z,s_120,s_121,s_122,s_123,s_124,s_125] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_115,c_116,c_117,c_f6,c_1,c_3,c_118,c_119,c_11a,c_11b,c_11c,c_11d,c_11e,c_11f,c_11g,c_7,c_11h,c_11i,c_11j,c_11k,c_11l,c_11m,c_i1,c_q0,c_r8,c_s9,c_je,c_11n,c_11o,c_11p,c_11q,c_11r,c_11s,c_vy,c_5p,c_79,c_98,c_ef,c_11t,c_11u,c_11v,c_11w,c_11x,c_11y,c_11z,c_120,c_121,c_122,c_123,c_124,c_125,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed41 : dead 9 child41 = true := by
  apply closeShared _ [s_sa,s_tm,s_sb,s_f3,s_id,s_jf,s_2g,s_ys,s_10h,s_11n,s_11o,s_11p,s_1,s_3,s_126,s_126,s_127,s_128,s_129,s_vz,s_5q,s_7a,s_99,s_f5,s_b8,s_32,s_12a,s_as,s_z1,s_12b,s_12c,s_d2,s_10u,s_12d,s_12e,s_12f,s_12g,s_1,s_7,s_126,s_126,s_12h,s_12i,s_12j,s_h8,s_12k,s_fo,s_wo,s_12l,s_xh,s_12m,s_12n,s_12o] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_sa,c_tm,c_sb,c_f3,c_id,c_jf,c_2g,c_ys,c_10h,c_11n,c_11o,c_11p,c_1,c_3,c_126,c_127,c_128,c_129,c_vz,c_5q,c_7a,c_99,c_f5,c_b8,c_32,c_12a,c_as,c_z1,c_12b,c_12c,c_d2,c_10u,c_12d,c_12e,c_12f,c_12g,c_7,c_12h,c_12i,c_12j,c_h8,c_12k,c_fo,c_wo,c_12l,c_xh,c_12m,c_12n,c_12o,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed42 : dead 9 child42 = true := by
  apply closeShared _ [s_0,s_12p,s_q2,s_ra,s_sd,s_jg,s_h8,s_1,s_h8,s_3,s_0,s_12q,s_0,s_12r,s_0,s_12s,s_0,s_12t,s_h8,s_1,s_h8,s_8,s_0,s_12u,s_12v,s_12w,s_12x,s_12y,s_12z,s_w0,s_5r,s_7b,s_9a,s_130,s_131,s_132,s_133,s_134,s_135,s_136,s_137,s_138,s_139,s_13a,s_13b] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_12p,c_q2,c_ra,c_sd,c_jg,c_h8,c_1,c_3,c_12q,c_12r,c_12s,c_12t,c_8,c_12u,c_12v,c_12w,c_12x,c_12y,c_12z,c_w0,c_5r,c_7b,c_9a,c_130,c_131,c_132,c_133,c_134,c_135,c_136,c_137,c_138,c_139,c_13a,c_13b,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed43 : dead 9 child43 = true := by
  apply closeShared _ [s_e,s_1a,s_lw,s_mj,s_nt,s_oh,s_pg,s_q3,s_rb,s_se,s_tn,s_us,s_13c,s_e,s_jh,s_ke,s_4j,s_5s,s_7c,s_9b,s_at,s_cb,s_d3,s_eg,s_f7,s_gf,s_13d,s_e,s_3l,s_e,s_13e,s_e,s_13f,s_yb,s_13g,s_13h,s_13i,s_13j,s_e,s_13k,s_13l,s_zz,s_13m,s_13n,s_13o,s_13p,s_11q,s_13q,s_13r,s_13s,s_13t,s_13u,s_13v,s_13w,s_13x,s_13y] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_e,c_1a,c_lw,c_mj,c_nt,c_oh,c_pg,c_q3,c_rb,c_se,c_tn,c_us,c_13c,c_jh,c_ke,c_4j,c_5s,c_7c,c_9b,c_at,c_cb,c_d3,c_eg,c_f7,c_gf,c_13d,c_3l,c_13e,c_13f,c_yb,c_13g,c_13h,c_13i,c_13j,c_13k,c_13l,c_zz,c_13m,c_13n,c_13o,c_13p,c_11q,c_13q,c_13r,c_13s,c_13t,c_13u,c_13v,c_13w,c_13x,c_13y,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed44 : dead 9 child44 = true := by
  apply closeShared _ [s_e,s_f,s_i2,s_i3,s_f,s_1b,s_lx,s_mk,s_nu,s_oi,s_ph,s_q4,s_rc,s_sf,s_to,s_ut,s_13z,s_f,s_ji,s_kf,s_e,s_f,s_2h,s_2i,s_yb,s_yc,s_yt,s_yu,s_zz,s_100,s_10i,s_10j,s_11q,s_11r,s_127,s_128,s_140,s_141,s_142,s_140,s_143,s_144,s_e,s_f,s_w1,s_w2,s_ww,s_wx,s_4k,s_5t,s_7d,s_9c,s_au,s_cc,s_d4,s_eh,s_f8,s_gg,s_145,s_f,s_3m,s_f,s_146,s_f,s_147,s_yc,s_148,s_149,s_14a,s_14b,s_f,s_14c,s_14d,s_100,s_10v,s_14e,s_14f,s_14g,s_14h,s_14i,s_14j,s_11r,s_14k,s_14l,s_14m,s_14n,s_14o,s_14p,s_14q,s_wr,s_14r,s_xn,s_14s] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_e,c_f,c_i2,c_i3,c_1b,c_lx,c_mk,c_nu,c_oi,c_ph,c_q4,c_rc,c_sf,c_to,c_ut,c_13z,c_ji,c_kf,c_2h,c_2i,c_yb,c_yc,c_yt,c_yu,c_zz,c_100,c_10i,c_10j,c_11q,c_11r,c_127,c_128,c_140,c_141,c_142,c_143,c_144,c_w1,c_w2,c_ww,c_wx,c_4k,c_5t,c_7d,c_9c,c_au,c_cc,c_d4,c_eh,c_f8,c_gg,c_145,c_3m,c_146,c_147,c_148,c_149,c_14a,c_14b,c_14c,c_14d,c_10v,c_14e,c_14f,c_14g,c_14h,c_14i,c_14j,c_14k,c_14l,c_14m,c_14n,c_14o,c_14p,c_14q,c_wr,c_14r,c_xn,c_14s,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed45 : dead 9 child45 = true := by
  apply closeShared _ [s_g,s_1c,s_ly,s_ml,s_nv,s_oj,s_pi,s_q5,s_rd,s_sg,s_tp,s_us,s_uu,s_va,s_vc,s_uu,s_14t,s_g,s_jj,s_kg,s_4l,s_5u,s_7e,s_9d,s_av,s_cd,s_d5,s_ei,s_f9,s_gf,s_gh,s_h5,s_h7,s_gh,s_14u,s_g,s_3n,s_g,s_14v,s_g,s_14w,s_e,s_g,s_14x,s_14y,s_yd,s_14z,s_150,s_151,s_152,s_g,s_153,s_154,s_e,s_g,s_155,s_156,s_101,s_157,s_158,s_159,s_15a,s_e,s_g,s_15b,s_15c,s_11s,s_15d,s_15e,s_15f,s_15g,s_15h,s_15i,s_15j,s_15k,s_142,s_15j,s_143,s_15l,s_13w,s_15m,s_15n,s_15o,s_15p,s_15q,s_15m,s_15r,s_15s] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_g,c_1c,c_ly,c_ml,c_nv,c_oj,c_pi,c_q5,c_rd,c_sg,c_tp,c_us,c_uu,c_va,c_vc,c_14t,c_jj,c_kg,c_4l,c_5u,c_7e,c_9d,c_av,c_cd,c_d5,c_ei,c_f9,c_gf,c_gh,c_h5,c_h7,c_14u,c_3n,c_14v,c_14w,c_e,c_14x,c_14y,c_yd,c_14z,c_150,c_151,c_152,c_153,c_154,c_155,c_156,c_101,c_157,c_158,c_159,c_15a,c_15b,c_15c,c_11s,c_15d,c_15e,c_15f,c_15g,c_15h,c_15i,c_15j,c_15k,c_142,c_143,c_15l,c_13w,c_15m,c_15n,c_15o,c_15p,c_15q,c_15r,c_15s,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed46 : dead 9 child46 = true := by
  apply closeShared _ [s_g,s_i4,s_q6,s_re,s_sh,s_ut,s_vb,s_h3,s_if,s_jk,s_g,s_2j,s_yd,s_yv,s_101,s_10k,s_11s,s_129,s_12x,s_12y,s_12z,s_143,s_144,s_15l,s_1,s_3,s_15t,s_15j,s_15t,s_15l,s_g,s_w3,s_w4,s_wy,s_5v,s_7f,s_9e,s_gg,s_h6,s_ba,s_34,s_f,s_15u,s_as,s_z2,s_15v,s_15w,s_f,s_15x,s_d2,s_10x,s_15y,s_15z,s_160,s_f,s_161,s_f6,s_12k,s_162,s_163,s_164,s_1,s_8,s_15t,s_140,s_15t,s_144,s_14q,s_165,s_166,s_167,s_ho,s_ws,s_168,s_xo] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_g,c_i4,c_q6,c_re,c_sh,c_ut,c_vb,c_h3,c_if,c_jk,c_2j,c_yd,c_yv,c_101,c_10k,c_11s,c_129,c_12x,c_12y,c_12z,c_143,c_144,c_15l,c_1,c_3,c_15t,c_15j,c_w3,c_w4,c_wy,c_5v,c_7f,c_9e,c_gg,c_h6,c_ba,c_34,c_f,c_15u,c_as,c_z2,c_15v,c_15w,c_15x,c_d2,c_10x,c_15y,c_15z,c_160,c_161,c_f6,c_12k,c_162,c_163,c_164,c_8,c_140,c_14q,c_165,c_166,c_167,c_ho,c_ws,c_168,c_xo,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed47 : dead 9 child47 = true := by
  apply closeShared _ [s_l,s_169,s_16a,s_16b,s_16c,s_l,s_16d,s_16e,s_16f,s_16g,s_l,s_16h,s_16i,s_bc,s_16j,s_bc,s_16k,s_l,s_16l,s_16m,s_16n,s_16o,s_l,s_16p,s_16q,s_16r,s_16s,s_l,s_16t,s_16u,s_16v,s_16w,s_l,s_ij,s_l,s_1n,s_m0,s_mp,s_nx,s_om,s_pk,s_qd,s_rl,s_sq,s_ts,s_uw,s_vf,s_l,s_2w,s_ye,s_yy,s_102,s_10m,s_11t,s_12b,s_130,s_13h,s_149,s_150,s_15v,s_4v,s_64,s_7z,s_9q,s_b4,s_cj,s_da,s_eo,s_fd,s_gn,s_hb,s_l,s_16x,s_16y,s_l,s_16z,s_l,s_170,s_l,s_171,s_172,s_l,s_173,s_174,s_l,s_175] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_l,c_169,c_16a,c_16b,c_16c,c_16d,c_16e,c_16f,c_16g,c_16h,c_16i,c_bc,c_16j,c_16k,c_16l,c_16m,c_16n,c_16o,c_16p,c_16q,c_16r,c_16s,c_16t,c_16u,c_16v,c_16w,c_ij,c_1n,c_m0,c_mp,c_nx,c_om,c_pk,c_qd,c_rl,c_sq,c_ts,c_uw,c_vf,c_2w,c_ye,c_yy,c_102,c_10m,c_11t,c_12b,c_130,c_13h,c_149,c_150,c_15v,c_4v,c_64,c_7z,c_9q,c_b4,c_cj,c_da,c_eo,c_fd,c_gn,c_hb,c_16x,c_16y,c_16z,c_170,c_171,c_172,c_173,c_174,c_175,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed48 : dead 9 child48 = true := by
  apply closeShared _ [s_0,s_176,s_177,s_178,s_0,s_179,s_17a,s_17b,s_0,s_17c,s_17d,s_17e,s_bd,s_1,s_bd,s_5,s_0,s_17f,s_17g,s_17h,s_0,s_17i,s_17j,s_17k,s_0,s_17l,s_17m,s_17n,s_bc,s_16j,s_bd,s_1,s_bd,s_9,s_qe,s_rm,s_sr,s_l,s_ki,s_13i,s_14a,s_151,s_l,s_x0,s_65,s_80,s_9r,s_l,s_3t,s_17o,s_16j,s_17p,s_17q,s_17r,s_17s,s_17t,s_17u,s_17v,s_17w,s_17x,s_17y,s_17z,s_180,s_181,s_182,s_183,s_184,s_185] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_176,c_177,c_178,c_179,c_17a,c_17b,c_17c,c_17d,c_17e,c_bd,c_1,c_5,c_17f,c_17g,c_17h,c_17i,c_17j,c_17k,c_17l,c_17m,c_17n,c_bc,c_16j,c_9,c_qe,c_rm,c_sr,c_l,c_ki,c_13i,c_14a,c_151,c_x0,c_65,c_80,c_9r,c_3t,c_17o,c_17p,c_17q,c_17r,c_17s,c_17t,c_17u,c_17v,c_17w,c_17x,c_17y,c_17z,c_180,c_181,c_182,c_183,c_184,c_185,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed49 : dead 9 child49 = true := by
  apply closeShared _ [s_mq,s_qf,s_rn,s_ss,s_kj,s_am,s_kl,s_yz,s_13j,s_14b,s_152,s_x1,s_as,s_x3,s_9s,s_b5,s_9t,s_4n,s_3v,s_17p,s_17q,s_17r,s_1,s_5,s_186,s_186,s_187,s_188,s_189,s_18a,s_18b,s_dm,s_18c,s_18d,s_18e,s_18f,s_fo,s_18g,s_18h,s_18i,s_18j,s_ho,s_18k,s_1,s_9,s_186,s_186] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_mq,c_qf,c_rn,c_ss,c_kj,c_am,c_kl,c_yz,c_13j,c_14b,c_152,c_x1,c_as,c_x3,c_9s,c_b5,c_9t,c_4n,c_3v,c_17p,c_17q,c_17r,c_1,c_5,c_186,c_187,c_188,c_189,c_18a,c_18b,c_dm,c_18c,c_18d,c_18e,c_18f,c_fo,c_18g,c_18h,c_18i,c_18j,c_ho,c_18k,c_9,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed50 : dead 9 child50 = true := by
  apply closeShared _ [s_0,s_18l,s_qj,s_rr,s_sy,s_ko,s_0,s_18m,s_13n,s_14f,s_158,s_x6,s_6b,s_86,s_a5,s_0,s_18n,s_0,s_18o,s_17u,s_dm,s_1,s_dm,s_6,s_0,s_18p,s_18q,s_18r,s_0,s_18s,s_18t,s_18u,s_dm,s_1,s_dm,s_9,s_18v,s_18w,s_18x,s_18y,s_18z,s_190,s_191,s_192,s_193,s_194,s_195] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_18l,c_qj,c_rr,c_sy,c_ko,c_18m,c_13n,c_14f,c_158,c_x6,c_6b,c_86,c_a5,c_18n,c_18o,c_17u,c_dm,c_1,c_6,c_18p,c_18q,c_18r,c_18s,c_18t,c_18u,c_9,c_18v,c_18w,c_18x,c_18y,c_18z,c_190,c_191,c_192,c_193,c_194,c_195,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed51 : dead 9 child51 = true := by
  apply closeShared _ [s_o,s_im,s_o,s_1z,s_m3,s_mw,s_pn,s_rs,s_tv,s_uz,s_vi,s_o2,s_196,s_o,s_38,s_yh,s_z5,s_11w,s_12e,s_133,s_14g,s_15y,s_107,s_197,s_4y,s_6c,s_87,s_a6,s_bg,s_er,s_fg,s_gq,s_he,s_cm,s_198,s_o,s_199,s_o,s_19a,s_17v,s_19b,s_o,s_19c,s_19d,s_19e,s_19f,s_19g,s_19h,s_19i] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_o,c_im,c_1z,c_m3,c_mw,c_pn,c_rs,c_tv,c_uz,c_vi,c_o2,c_196,c_38,c_yh,c_z5,c_11w,c_12e,c_133,c_14g,c_15y,c_107,c_197,c_4y,c_6c,c_87,c_a6,c_bg,c_er,c_fg,c_gq,c_he,c_cm,c_198,c_199,c_19a,c_17v,c_19b,c_19c,c_19d,c_19e,c_19f,c_19g,c_19h,c_19i,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed52 : dead 9 child52 = true := by
  apply closeShared _ [s_q,s_io,s_q,s_21,s_m5,s_my,s_pp,s_ru,s_tx,s_v1,s_vk,s_o,s_q,s_kp,s_kr,s_o4,s_19j,s_q,s_3a,s_yj,s_z7,s_11y,s_12g,s_135,s_14i,s_160,s_o,s_q,s_x7,s_x9,s_109,s_19k,s_50,s_6e,s_89,s_a8,s_bi,s_et,s_fi,s_gs,s_hg,s_o,s_q,s_3y,s_40,s_co,s_19l,s_q,s_19m,s_q,s_19n,s_17v,s_17x,s_189,s_18b,s_17x,s_19o,s_q,s_19p,s_19d,s_19q,s_19r,s_19s,s_19t,s_19u,s_19q,s_19v,s_19w,s_19g,s_19x,s_19y,s_19z,s_1a0,s_1a1,s_19x,s_1a2,s_1a3,s_1a4,s_1a5,s_1a6,s_1a4,s_1a7,s_1a8] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_q,c_io,c_21,c_m5,c_my,c_pp,c_ru,c_tx,c_v1,c_vk,c_o,c_kp,c_kr,c_o4,c_19j,c_3a,c_yj,c_z7,c_11y,c_12g,c_135,c_14i,c_160,c_x7,c_x9,c_109,c_19k,c_50,c_6e,c_89,c_a8,c_bi,c_et,c_fi,c_gs,c_hg,c_3y,c_40,c_co,c_19l,c_19m,c_19n,c_17v,c_17x,c_189,c_18b,c_19o,c_19p,c_19d,c_19q,c_19r,c_19s,c_19t,c_19u,c_19v,c_19w,c_19g,c_19x,c_19y,c_19z,c_1a0,c_1a1,c_1a2,c_1a3,c_1a4,c_1a5,c_1a6,c_1a7,c_1a8,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed53 : dead 9 child53 = true := by
  apply closeShared _ [s_p,s_in,s_p,s_20,s_m4,s_mx,s_o2,s_o3,s_or,s_os,s_po,s_qk,s_rt,s_sz,s_tw,s_v0,s_vj,s_o3,s_jy,s_1a9,s_p,s_39,s_yi,s_z6,s_107,s_108,s_10r,s_10s,s_11x,s_12f,s_134,s_13o,s_14h,s_159,s_15z,s_108,s_wk,s_1aa,s_4z,s_6d,s_88,s_a7,s_bh,s_cm,s_cn,s_dh,s_di,s_es,s_fh,s_gr,s_hf,s_cn,s_1ab,s_o,s_p,s_1ac,s_1ad,s_p,s_1ae,s_p,s_1af,s_bc,s_17w,s_1ag,s_o,s_p,s_1ah,s_1ai,s_1aj,s_1ak,s_o,s_p,s_1al,s_1am,s_1an,s_1ao,s_1ap,s_1aq,s_1a6,s_1ap,s_1a7,s_1ar,s_p,s_1as,s_1at,s_1au,s_1av,s_1aw,s_1ax,s_1ay,s_1az,s_1b0,s_1b1,s_1b2] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_p,c_in,c_20,c_m4,c_mx,c_o2,c_o3,c_or,c_os,c_po,c_qk,c_rt,c_sz,c_tw,c_v0,c_vj,c_jy,c_1a9,c_39,c_yi,c_z6,c_107,c_108,c_10r,c_10s,c_11x,c_12f,c_134,c_13o,c_14h,c_159,c_15z,c_wk,c_1aa,c_4z,c_6d,c_88,c_a7,c_bh,c_cm,c_cn,c_dh,c_di,c_es,c_fh,c_gr,c_hf,c_1ab,c_o,c_1ac,c_1ad,c_1ae,c_1af,c_bc,c_17w,c_1ag,c_1ah,c_1ai,c_1aj,c_1ak,c_1al,c_1am,c_1an,c_1ao,c_1ap,c_1aq,c_1a6,c_1a7,c_1ar,c_1as,c_1at,c_1au,c_1av,c_1aw,c_1ax,c_1ay,c_1az,c_1b0,c_1b1,c_1b2,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed54 : dead 9 child54 = true := by
  apply closeShared _ [s_o4,s_ot,s_ql,s_rv,s_t0,s_p,s_kq,s_cw,s_kt,s_109,s_10t,s_13p,s_14j,s_15a,s_p,s_x8,s_d2,s_xb,s_6f,s_8a,s_a9,s_co,s_dj,s_p,s_3z,s_b6,s_42,s_q,s_1b3,s_17w,s_18a,s_bd,s_18c,s_q,s_1b4,s_1b5,s_1b6,s_q,s_1b7,s_1b8,s_1b9,s_18x,s_18y,s_18z,s_1a7,s_1ar,s_1a8,s_1,s_6,s_1ba,s_1a4,s_1ba,s_1a8,s_1at,s_1bb,s_1bc,s_1bd,s_fo,s_1be,s_1bf,s_1bg,s_1ay,s_1bh,s_1bi,s_1bj,s_ho,s_1bk,s_1bl,s_1bm,s_1,s_9,s_1ba,s_1ap,s_1ba,s_1ar] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_o4,c_ot,c_ql,c_rv,c_t0,c_p,c_kq,c_cw,c_kt,c_109,c_10t,c_13p,c_14j,c_15a,c_x8,c_d2,c_xb,c_6f,c_8a,c_a9,c_co,c_dj,c_3z,c_b6,c_42,c_q,c_1b3,c_17w,c_18a,c_bd,c_18c,c_1b4,c_1b5,c_1b6,c_1b7,c_1b8,c_1b9,c_18x,c_18y,c_18z,c_1a7,c_1ar,c_1a8,c_1,c_6,c_1ba,c_1a4,c_1at,c_1bb,c_1bc,c_1bd,c_fo,c_1be,c_1bf,c_1bg,c_1ay,c_1bh,c_1bi,c_1bj,c_ho,c_1bk,c_1bl,c_1bm,c_9,c_1ap,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed55 : dead 9 child55 = true := by
  apply closeShared _ [s_0,s_1bn,s_1bo,s_1bp,s_qo,s_rx,s_t6,s_ku,s_0,s_1bq,s_13r,s_14l,s_15e,s_xc,s_6h,s_8c,s_ab,s_0,s_1br,s_0,s_1bs,s_17y,s_0,s_1bt,s_1bu,s_1bv,s_1bw,s_1bx,s_19d,s_1at,s_19q,s_fo,s_1,s_fo,s_7,s_0,s_1by,s_1bz,s_1c0,s_fo,s_1,s_fo,s_9,s_1c1,s_1c2,s_1c3,s_1c4,s_1c5,s_1c6] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1bn,c_1bo,c_1bp,c_qo,c_rx,c_t6,c_ku,c_1bq,c_13r,c_14l,c_15e,c_xc,c_6h,c_8c,c_ab,c_1br,c_1bs,c_17y,c_1bt,c_1bu,c_1bv,c_1bw,c_1bx,c_19d,c_1at,c_19q,c_fo,c_1,c_7,c_1by,c_1bz,c_1c0,c_9,c_1c1,c_1c2,c_1c3,c_1c4,c_1c5,c_1c6,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed56 : dead 9 child56 = true := by
  apply closeShared _ [s_r,s_ip,s_r,s_22,s_m6,s_mz,s_o5,s_oz,s_v3,s_vl,s_pq,s_k2,s_1c7,s_r,s_3b,s_yk,s_z8,s_10a,s_10z,s_136,s_13s,s_14m,s_15f,s_162,s_120,s_1c8,s_51,s_6i,s_8d,s_ac,s_bj,s_cp,s_dn,s_gt,s_hi,s_eu,s_1c9,s_r,s_1ca,s_r,s_1cb,s_17z,s_1cc,s_r,s_1cd,s_1ce,s_190,s_1au,s_1cf,s_1cg,s_1ch] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_r,c_ip,c_22,c_m6,c_mz,c_o5,c_oz,c_v3,c_vl,c_pq,c_k2,c_1c7,c_3b,c_yk,c_z8,c_10a,c_10z,c_136,c_13s,c_14m,c_15f,c_162,c_120,c_1c8,c_51,c_6i,c_8d,c_ac,c_bj,c_cp,c_dn,c_gt,c_hi,c_eu,c_1c9,c_1ca,c_1cb,c_17z,c_1cc,c_1cd,c_1ce,c_190,c_1au,c_1cf,c_1cg,c_1ch,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed57 : dead 9 child57 = true := by
  apply closeShared _ [s_t,s_ir,s_t,s_24,s_m8,s_n1,s_o7,s_p1,s_v5,s_vn,s_r,s_t,s_kv,s_kx,s_ps,s_kz,s_1ci,s_t,s_3d,s_ym,s_za,s_10c,s_111,s_138,s_13u,s_14o,s_15h,s_164,s_r,s_t,s_xd,s_xf,s_122,s_1cj,s_53,s_6k,s_8f,s_ae,s_bl,s_cr,s_dp,s_gv,s_hk,s_r,s_t,s_43,s_45,s_ew,s_1ck,s_t,s_1cl,s_t,s_1cm,s_17z,s_181,s_18d,s_18f,s_181,s_1cn,s_t,s_1co,s_1cp,s_190,s_192,s_19r,s_1bb,s_19t,s_1bd,s_192,s_1be,s_1cq,s_1cg,s_1cr,s_1cs,s_1ct,s_1cu,s_1cv,s_1cr,s_1cw,s_1cx,s_1cy,s_1cz,s_1cx,s_1d0,s_1d1] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_t,c_ir,c_24,c_m8,c_n1,c_o7,c_p1,c_v5,c_vn,c_r,c_kv,c_kx,c_ps,c_kz,c_1ci,c_3d,c_ym,c_za,c_10c,c_111,c_138,c_13u,c_14o,c_15h,c_164,c_xd,c_xf,c_122,c_1cj,c_53,c_6k,c_8f,c_ae,c_bl,c_cr,c_dp,c_gv,c_hk,c_43,c_45,c_ew,c_1ck,c_1cl,c_1cm,c_17z,c_181,c_18d,c_18f,c_1cn,c_1co,c_1cp,c_190,c_192,c_19r,c_1bb,c_19t,c_1bd,c_1be,c_1cq,c_1cg,c_1cr,c_1cs,c_1ct,c_1cu,c_1cv,c_1cw,c_1cx,c_1cy,c_1cz,c_1d0,c_1d1,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed58 : dead 9 child58 = true := by
  apply closeShared _ [s_s,s_iq,s_s,s_23,s_m7,s_n0,s_o6,s_p0,s_pq,s_pr,s_t7,s_tz,s_t8,s_u0,s_v4,s_vm,s_pr,s_k3,s_1d2,s_s,s_3c,s_yl,s_z9,s_10b,s_110,s_120,s_121,s_12h,s_12i,s_137,s_13t,s_14n,s_15g,s_163,s_121,s_wo,s_1d3,s_52,s_6j,s_8e,s_ad,s_bk,s_cq,s_do,s_eu,s_ev,s_fk,s_fl,s_gu,s_hj,s_ev,s_1d4,s_s,s_1d5,s_r,s_s,s_1d6,s_1d7,s_s,s_1d8,s_bc,s_180,s_1d9,s_r,s_s,s_1da,s_1db,s_s,s_1dc,s_1dd,s_191,s_1av,s_1de,s_r,s_s,s_1df,s_1dg,s_1dh,s_1di,s_1cz,s_1dh,s_1d0,s_1dj,s_1dk,s_1dl,s_1dm] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_s,c_iq,c_23,c_m7,c_n0,c_o6,c_p0,c_pq,c_pr,c_t7,c_tz,c_t8,c_u0,c_v4,c_vm,c_k3,c_1d2,c_3c,c_yl,c_z9,c_10b,c_110,c_120,c_121,c_12h,c_12i,c_137,c_13t,c_14n,c_15g,c_163,c_wo,c_1d3,c_52,c_6j,c_8e,c_ad,c_bk,c_cq,c_do,c_eu,c_ev,c_fk,c_fl,c_gu,c_hj,c_1d4,c_1d5,c_r,c_1d6,c_1d7,c_1d8,c_bc,c_180,c_1d9,c_1da,c_1db,c_1dc,c_1dd,c_191,c_1av,c_1de,c_1df,c_1dg,c_1dh,c_1di,c_1cz,c_1d0,c_1dj,c_1dk,c_1dl,c_1dm,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed59 : dead 9 child59 = true := by
  apply closeShared _ [s_ps,s_t9,s_u1,s_ta,s_s,s_kw,s_f3,s_l0,s_122,s_12j,s_13v,s_14p,s_15i,s_s,s_xe,s_f6,s_xh,s_6l,s_8g,s_af,s_ew,s_fm,s_s,s_44,s_b8,s_47,s_t,s_1dn,s_180,s_18e,s_bd,s_18g,s_t,s_1do,s_1dp,s_191,s_19s,s_1bc,s_19u,s_dm,s_1bf,s_t,s_1dq,s_1c1,s_1c2,s_1c3,s_1d0,s_1dj,s_1d1,s_1,s_7,s_1dr,s_1cx,s_1dr,s_1d1,s_1dk,s_1ds,s_1dt,s_1du,s_ho,s_1dv,s_1,s_9,s_1dr,s_1dh,s_1dr,s_1dj] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_ps,c_t9,c_u1,c_ta,c_s,c_kw,c_f3,c_l0,c_122,c_12j,c_13v,c_14p,c_15i,c_xe,c_f6,c_xh,c_6l,c_8g,c_af,c_ew,c_fm,c_44,c_b8,c_47,c_t,c_1dn,c_180,c_18e,c_bd,c_18g,c_1do,c_1dp,c_191,c_19s,c_1bc,c_19u,c_dm,c_1bf,c_1dq,c_1c1,c_1c2,c_1c3,c_1d0,c_1dj,c_1d1,c_1,c_7,c_1dr,c_1cx,c_1dk,c_1ds,c_1dt,c_1du,c_ho,c_1dv,c_9,c_1dh,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed60 : dead 9 child60 = true := by
  apply closeShared _ [s_qr,s_s0,s_tf,s_0,s_1dw,s_l2,s_0,s_1dx,s_1dy,s_1dz,s_13w,s_14q,s_15m,s_xi,s_6m,s_8h,s_ag,s_0,s_1e0,s_0,s_1e1,s_182,s_1e2,s_0,s_1e3,s_1e4,s_1e5,s_1e6,s_19g,s_1ay,s_19x,s_0,s_1e7,s_1e8,s_1e9,s_1cg,s_1dk,s_1cr,s_ho,s_1,s_ho,s_8,s_ho,s_1,s_ho,s_9,s_1ea,s_1eb,s_1ec] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_qr,c_s0,c_tf,c_0,c_1dw,c_l2,c_1dx,c_1dy,c_1dz,c_13w,c_14q,c_15m,c_xi,c_6m,c_8h,c_ag,c_1e0,c_1e1,c_182,c_1e2,c_1e3,c_1e4,c_1e5,c_1e6,c_19g,c_1ay,c_19x,c_1e7,c_1e8,c_1e9,c_1cg,c_1dk,c_1cr,c_ho,c_1,c_8,c_9,c_1ea,c_1eb,c_1ec,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed61 : dead 9 child61 = true := by
  apply closeShared _ [s_u,s_is,s_u,s_25,s_m9,s_n2,s_o8,s_p2,s_pt,s_qs,s_s1,s_tg,s_u4,s_v6,s_1ed,s_u,s_3e,s_yn,s_zb,s_10d,s_112,s_123,s_12m,s_139,s_wr,s_1ee,s_54,s_6n,s_8i,s_ah,s_bm,s_cs,s_dq,s_ex,s_fp,s_gw,s_1ef,s_u,s_1eg,s_u,s_1eh,s_183,s_1ei,s_u,s_1ej,s_1ek,s_193,s_1az,s_1el,s_1c4,s_1em] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_u,c_is,c_25,c_m9,c_n2,c_o8,c_p2,c_pt,c_qs,c_s1,c_tg,c_u4,c_v6,c_1ed,c_3e,c_yn,c_zb,c_10d,c_112,c_123,c_12m,c_139,c_wr,c_1ee,c_54,c_6n,c_8i,c_ah,c_bm,c_cs,c_dq,c_ex,c_fp,c_gw,c_1ef,c_1eg,c_1eh,c_183,c_1ei,c_1ej,c_1ek,c_193,c_1az,c_1el,c_1c4,c_1em,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed62 : dead 9 child62 = true := by
  apply closeShared _ [s_w,s_iu,s_w,s_27,s_mb,s_n4,s_oa,s_p4,s_pv,s_qu,s_s3,s_ti,s_u6,s_u,s_w,s_l3,s_l5,s_v8,s_1en,s_w,s_3g,s_yp,s_zd,s_10f,s_114,s_125,s_12o,s_u,s_w,s_xj,s_xl,s_13b,s_xn,s_1eo,s_56,s_6p,s_8k,s_aj,s_bo,s_cu,s_ds,s_ez,s_fr,s_u,s_w,s_48,s_4a,s_gy,s_1ep,s_w,s_1eq,s_w,s_1er,s_183,s_185,s_18h,s_18j,s_185,s_1es,s_w,s_1et,s_1eu,s_193,s_195,s_19y,s_1bh,s_1a0,s_1bj,s_195,s_1bk,s_1ev,s_1c4,s_1c6,s_1cs,s_1ds,s_1cu,s_1du,s_1c6,s_1ew,s_1ex,s_1ey,s_1ez,s_1ex,s_1f0,s_1f1] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_w,c_iu,c_27,c_mb,c_n4,c_oa,c_p4,c_pv,c_qu,c_s3,c_ti,c_u6,c_u,c_l3,c_l5,c_v8,c_1en,c_3g,c_yp,c_zd,c_10f,c_114,c_125,c_12o,c_xj,c_xl,c_13b,c_xn,c_1eo,c_56,c_6p,c_8k,c_aj,c_bo,c_cu,c_ds,c_ez,c_fr,c_48,c_4a,c_gy,c_1ep,c_1eq,c_1er,c_183,c_185,c_18h,c_18j,c_1es,c_1et,c_1eu,c_193,c_195,c_19y,c_1bh,c_1a0,c_1bj,c_1bk,c_1ev,c_1c4,c_1c6,c_1cs,c_1ds,c_1cu,c_1du,c_1ew,c_1ex,c_1ey,c_1ez,c_1f0,c_1f1,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed63 : dead 9 child63 = true := by
  apply closeShared _ [s_v,s_it,s_v,s_26,s_ma,s_n3,s_o9,s_p3,s_pu,s_qt,s_s2,s_th,s_u5,s_v6,s_v7,s_vo,s_vp,s_v7,s_k7,s_1f2,s_v,s_3f,s_yo,s_zc,s_10e,s_113,s_124,s_12n,s_139,s_13a,s_15n,s_165,s_15o,s_166,s_13a,s_ws,s_1f3,s_55,s_6o,s_8j,s_ai,s_bn,s_ct,s_dr,s_ey,s_fq,s_gw,s_gx,s_hl,s_hm,s_gx,s_1f4,s_v,s_1f5,s_v,s_1f6,s_u,s_v,s_1f7,s_1f8,s_bc,s_184,s_1f9,s_v,s_1fa,s_1fb,s_u,s_v,s_1fc,s_1fd,s_194,s_1b0,s_1fe,s_u,s_v,s_1ff,s_1fg,s_1c5,s_1dl,s_1fh,s_1fi,s_1fj,s_1ez,s_1fi,s_1f0,s_1fk] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_v,c_it,c_26,c_ma,c_n3,c_o9,c_p3,c_pu,c_qt,c_s2,c_th,c_u5,c_v6,c_v7,c_vo,c_vp,c_k7,c_1f2,c_3f,c_yo,c_zc,c_10e,c_113,c_124,c_12n,c_139,c_13a,c_15n,c_165,c_15o,c_166,c_ws,c_1f3,c_55,c_6o,c_8j,c_ai,c_bn,c_ct,c_dr,c_ey,c_fq,c_gw,c_gx,c_hl,c_hm,c_1f4,c_1f5,c_1f6,c_u,c_1f7,c_1f8,c_bc,c_184,c_1f9,c_1fa,c_1fb,c_1fc,c_1fd,c_194,c_1b0,c_1fe,c_1ff,c_1fg,c_1c5,c_1dl,c_1fh,c_1fi,c_1fj,c_1ez,c_1f0,c_1fk,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed64 : dead 9 child64 = true := by
  apply closeShared _ [s_qv,s_s4,s_tj,s_v8,s_vq,s_v,s_l4,s_h3,s_l7,s_13b,s_15p,s_167,s_15q,s_v,s_xk,s_h8,s_xo,s_6q,s_8l,s_ak,s_gy,s_hn,s_v,s_49,s_ba,s_4c,s_w,s_1fl,s_184,s_18i,s_bd,s_18k,s_1fm,s_w,s_1fn,s_194,s_19z,s_1bi,s_1a1,s_dm,s_1bl,s_w,s_1fo,s_1c5,s_1ct,s_1dt,s_1cv,s_fo,s_1dv,s_1ea,s_1eb,s_1ec,s_1f0,s_1fk,s_1f1,s_1,s_8,s_1fp,s_1ex,s_1fp,s_1f1,s_1,s_9,s_1fp,s_1fi,s_1fp,s_1fk] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_qv,c_s4,c_tj,c_v8,c_vq,c_v,c_l4,c_h3,c_l7,c_13b,c_15p,c_167,c_15q,c_xk,c_h8,c_xo,c_6q,c_8l,c_ak,c_gy,c_hn,c_49,c_ba,c_4c,c_w,c_1fl,c_184,c_18i,c_bd,c_18k,c_1fm,c_1fn,c_194,c_19z,c_1bi,c_1a1,c_dm,c_1bl,c_1fo,c_1c5,c_1ct,c_1dt,c_1cv,c_fo,c_1dv,c_1ea,c_1eb,c_1ec,c_1f0,c_1fk,c_1f1,c_1,c_8,c_1fp,c_1ex,c_9,c_1fi,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed65 : dead 9 child65 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed66 : dead 9 child66 = true := by
  apply closeShared _ [s_mn,s_ol,s_1fq,s_mr,s_qa,s_ri,s_sl,s_jn,s_yw,s_10l,s_1fr,s_z0,s_13e,s_146,s_14v,s_w9,s_9k,s_b1,s_9l,s_ci,s_1fs,s_b7,s_1,s_5,s_1ft,s_1ft,s_1fu,s_1fv,s_16x,s_16y,s_17o,s_1,s_6,s_1ft,s_1ft,s_1fw,s_1fx,s_1fy,s_1fz,s_1g0,s_1g1,s_1ac,s_1ad,s_1b3,s_0,s_1g2,s_0,s_1g3,s_1g4,s_1g5,s_1g6,s_18c,s_1ca,s_1d5,s_1cl,s_1eg,s_1f5,s_1eq] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_mn,c_ol,c_1fq,c_mr,c_qa,c_ri,c_sl,c_jn,c_yw,c_10l,c_1fr,c_z0,c_13e,c_146,c_14v,c_w9,c_9k,c_b1,c_9l,c_ci,c_1fs,c_b7,c_1,c_5,c_1ft,c_1fu,c_1fv,c_16x,c_16y,c_17o,c_6,c_1fw,c_1fx,c_1fy,c_1fz,c_1g0,c_1g1,c_1ac,c_1ad,c_1b3,c_0,c_1g2,c_1g3,c_1g4,c_1g5,c_1g6,c_18c,c_1ca,c_1d5,c_1cl,c_1eg,c_1f5,c_1eq,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed67 : dead 9 child67 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed68 : dead 9 child68 = true := by
  apply closeShared _ [s_sm,s_tr,s_sn,s_1g7,s_ms,s_jo,s_yx,s_12a,s_1g8,s_z1,s_13f,s_147,s_14w,s_wa,s_9m,s_b2,s_9n,s_en,s_1g9,s_b9,s_1fu,s_1,s_5,s_1ga,s_1ga,s_1gb,s_16z,s_1gc,s_0,s_1g2,s_1gd,s_199,s_1ae,s_19m,s_1,s_7,s_1ga,s_1ga,s_1ge,s_1d6,s_1d7,s_1dn,s_0,s_1gf,s_1gg,s_1gh,s_1gi,s_18g,s_1eh,s_1f6,s_1er] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_sm,c_tr,c_sn,c_1g7,c_ms,c_jo,c_yx,c_12a,c_1g8,c_z1,c_13f,c_147,c_14w,c_wa,c_9m,c_b2,c_9n,c_en,c_1g9,c_b9,c_1fu,c_1,c_5,c_1ga,c_1gb,c_16z,c_1gc,c_0,c_1g2,c_1gd,c_199,c_1ae,c_19m,c_7,c_1ge,c_1d6,c_1d7,c_1dn,c_1gf,c_1gg,c_1gh,c_1gi,c_18g,c_1eh,c_1f6,c_1er,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed69 : dead 9 child69 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed70 : dead 9 child70 = true := by
  apply closeShared _ [s_mo,s_qc,s_rk,s_sp,s_ve,s_1gj,s_mt,s_jp,s_14x,s_15u,s_14y,s_1gk,s_z2,s_wb,s_9o,s_b3,s_9p,s_gm,s_1gl,s_bb,s_1fv,s_1gb,s_1,s_5,s_1gm,s_1gm,s_170,s_1gn,s_1go,s_0,s_1g3,s_19a,s_1af,s_19n,s_1gp,s_0,s_1gf,s_1cb,s_1d8,s_1cm,s_1,s_8,s_1gm,s_1gm,s_1f7,s_1f8,s_1fl,s_1gq,s_1gr,s_1gs,s_18k] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_mo,c_qc,c_rk,c_sp,c_ve,c_1gj,c_mt,c_jp,c_14x,c_15u,c_14y,c_1gk,c_z2,c_wb,c_9o,c_b3,c_9p,c_gm,c_1gl,c_bb,c_1fv,c_1gb,c_1,c_5,c_1gm,c_170,c_1gn,c_1go,c_0,c_1g3,c_19a,c_1af,c_19n,c_1gp,c_1gf,c_1cb,c_1d8,c_1cm,c_8,c_1f7,c_1f8,c_1fl,c_1gq,c_1gr,c_1gs,c_18k,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed71 : dead 9 child71 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed72 : dead 9 child72 = true := by
  apply closeShared _ [s_m,s_ik,s_m,s_1x,s_m1,s_mu,s_ny,s_nz,s_on,s_1gt,s_ou,s_1gu,s_ux,s_vg,s_m,s_jt,s_km,s_m,s_36,s_yf,s_z3,s_103,s_10n,s_10o,s_1gv,s_1gw,s_131,s_13k,s_14c,s_153,s_15w,s_m,s_wf,s_x4,s_4w,s_67,s_82,s_a1,s_be,s_ck,s_db,s_dc,s_1gx,s_1gy,s_go,s_hc,s_m,s_3w,s_m,s_1fw,s_1fx,s_m,s_1gz,s_m,s_1gn,s_171,s_17s,s_187,s_1h0,s_1h1,s_1h0,s_1h2,s_m,s_1h3,s_1h4,s_1h5,s_1h6,s_18v,s_1ah,s_1ai,s_1b4,s_1b5,s_m,s_1h7,s_1h8,s_1au,s_1h9,s_1be,s_1ha,s_1e2,s_1ej,s_1fa,s_1et,s_1fm] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_m,c_ik,c_1x,c_m1,c_mu,c_ny,c_nz,c_on,c_1gt,c_ou,c_1gu,c_ux,c_vg,c_jt,c_km,c_36,c_yf,c_z3,c_103,c_10n,c_10o,c_1gv,c_1gw,c_131,c_13k,c_14c,c_153,c_15w,c_wf,c_x4,c_4w,c_67,c_82,c_a1,c_be,c_ck,c_db,c_dc,c_1gx,c_1gy,c_go,c_hc,c_3w,c_1fw,c_1fx,c_1gz,c_1gn,c_171,c_17s,c_187,c_1h0,c_1h1,c_1h2,c_1h3,c_1h4,c_1h5,c_1h6,c_18v,c_1ah,c_1ai,c_1b4,c_1b5,c_1h7,c_1h8,c_1au,c_1h9,c_1be,c_1ha,c_1e2,c_1ej,c_1fa,c_1et,c_1fm,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed73 : dead 9 child73 = true := by
  apply closeShared _ [s_o0,s_pl,s_st,s_tt,s_su,s_1hb,s_ow,s_ju,s_10p,s_11u,s_12c,s_1hc,s_10u,s_13l,s_14d,s_154,s_wg,s_68,s_83,s_a2,s_dd,s_ep,s_fe,s_1hd,s_dk,s_1fy,s_m,s_1gc,s_0,s_1g2,s_172,s_m,s_1h2,s_1,s_6,s_1he,s_1he,s_1hf,s_1hg,s_1hh,s_1aj,s_1ak,s_1b6,s_1,s_7,s_1he,s_1h0,s_1he,s_1h2,s_m,s_1hi,s_1bw,s_1da,s_1db,s_1do,s_0,s_1hj,s_1hk,s_1av,s_1hl,s_1bf,s_1ek,s_1fb,s_1eu] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_o0,c_pl,c_st,c_tt,c_su,c_1hb,c_ow,c_ju,c_10p,c_11u,c_12c,c_1hc,c_10u,c_13l,c_14d,c_154,c_wg,c_68,c_83,c_a2,c_dd,c_ep,c_fe,c_1hd,c_dk,c_1fy,c_m,c_1gc,c_0,c_1g2,c_172,c_1h2,c_1,c_6,c_1he,c_1hf,c_1hg,c_1hh,c_1aj,c_1ak,c_1b6,c_7,c_1h0,c_1hi,c_1bw,c_1da,c_1db,c_1do,c_1hj,c_1hk,c_1av,c_1hl,c_1bf,c_1ek,c_1fb,c_1eu,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed74 : dead 9 child74 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed75 : dead 9 child75 = true := by
  apply closeShared _ [s_n,s_il,s_n,s_1y,s_m2,s_mv,s_o1,s_oo,s_op,s_pm,s_qh,s_rp,s_sw,s_tu,s_1hm,s_1hn,s_n,s_jv,s_kn,s_n,s_37,s_yg,s_z4,s_104,s_105,s_10q,s_11v,s_12d,s_1ho,s_10v,s_1hp,s_n,s_wh,s_x5,s_4x,s_69,s_84,s_a3,s_bf,s_cl,s_de,s_df,s_eq,s_ff,s_1hq,s_1hr,s_n,s_3x,s_n,s_1fz,s_1g0,s_n,s_1gd,s_n,s_1hs,s_173,s_17t,s_188,s_n,s_1h3,s_1h4,s_1hf,s_1hg,s_1ht,s_1hu,s_1ht,s_1hv,s_18w,s_1al,s_1am,s_1b7,s_1b8,s_n,s_1hw,s_1bx,s_1cd,s_1dc,s_1co,s_1dp,s_1hx,s_1az,s_1hy,s_1bk,s_1hz] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_n,c_il,c_1y,c_m2,c_mv,c_o1,c_oo,c_op,c_pm,c_qh,c_rp,c_sw,c_tu,c_1hm,c_1hn,c_jv,c_kn,c_37,c_yg,c_z4,c_104,c_105,c_10q,c_11v,c_12d,c_1ho,c_10v,c_1hp,c_wh,c_x5,c_4x,c_69,c_84,c_a3,c_bf,c_cl,c_de,c_df,c_eq,c_ff,c_1hq,c_1hr,c_3x,c_1fz,c_1g0,c_1gd,c_1hs,c_173,c_17t,c_188,c_1h3,c_1h4,c_1hf,c_1hg,c_1ht,c_1hu,c_1hv,c_18w,c_1al,c_1am,c_1b7,c_1b8,c_1hw,c_1bx,c_1cd,c_1dc,c_1co,c_1dp,c_1hx,c_1az,c_1hy,c_1bk,c_1hz,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed76 : dead 9 child76 = true := by
  apply closeShared _ [s_oq,s_qi,s_rq,s_sx,s_uy,s_vh,s_1i0,s_ox,s_jw,s_106,s_132,s_155,s_15x,s_156,s_1i1,s_10x,s_wi,s_6a,s_85,s_a4,s_dg,s_gp,s_hd,s_1i2,s_dl,s_1g1,s_n,s_1go,s_0,s_1g3,s_174,s_1h5,s_1h6,s_1hh,s_n,s_1hv,s_1,s_6,s_1i3,s_1i3,s_1an,s_1ao,s_1b9,s_n,s_1i4,s_0,s_1hj,s_1ce,s_1dd,s_1cp,s_1,s_8,s_1i3,s_1ht,s_1i3,s_1hv,s_1e6,s_1fc,s_1fd,s_1fn,s_1i5,s_1b0,s_1i6,s_1bl] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_oq,c_qi,c_rq,c_sx,c_uy,c_vh,c_1i0,c_ox,c_jw,c_106,c_132,c_155,c_15x,c_156,c_1i1,c_10x,c_wi,c_6a,c_85,c_a4,c_dg,c_gp,c_hd,c_1i2,c_dl,c_1g1,c_n,c_1go,c_0,c_1g3,c_174,c_1h5,c_1h6,c_1hh,c_1hv,c_1,c_6,c_1i3,c_1an,c_1ao,c_1b9,c_1i4,c_1hj,c_1ce,c_1dd,c_1cp,c_8,c_1ht,c_1e6,c_1fc,c_1fd,c_1fn,c_1i5,c_1b0,c_1i6,c_1bl,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed77 : dead 9 child77 = true := by
  apply closeShared _ [s_0,s_1,s_0,s_2,s_0,s_1,s_0,s_3,s_0,s_1,s_0,s_4,s_0,s_1,s_0,s_5,s_0,s_1,s_0,s_6,s_0,s_1,s_0,s_7,s_0,s_1,s_0,s_8,s_0,s_1,s_0,s_9,s_a,s_b,s_c,s_d,s_e,s_f,s_g,s_h,s_i,s_j,s_k,s_l,s_m,s_n,s_o,s_p,s_q,s_r,s_s,s_t,s_u,s_v,s_w] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_0,c_1,c_2,c_3,c_4,c_5,c_6,c_7,c_8,c_9,c_a,c_b,c_c,c_d,c_e,c_f,c_g,c_h,c_i,c_j,c_k,c_l,c_m,c_n,c_o,c_p,c_q,c_r,c_s,c_t,c_u,c_v,c_w,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem branchClosed78 : dead 9 child78 = true := by
  apply closeShared _ [s_t4,s_ty,s_t5,s_v2,s_1i7,s_u2,s_k0,s_11z,s_15b,s_161,s_15c,s_1i8,s_12k,s_wm,s_6g,s_8b,s_aa,s_fj,s_hh,s_1i9,s_fn,s_1ge,s_1gp,s_0,s_1gf,s_175,s_1hi,s_1i4,s_0,s_1hj,s_19c,s_1as,s_19p,s_1,s_7,s_1ia,s_1ia,s_1df,s_1dg,s_1dq,s_1,s_8,s_1ia,s_1ia,s_1ff,s_1fg,s_1fo,s_1ib,s_1dl,s_1ic,s_1dv] (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons,List.any_nil,c_t4,c_ty,c_t5,c_v2,c_1i7,c_u2,c_k0,c_11z,c_15b,c_161,c_15c,c_1i8,c_12k,c_wm,c_6g,c_8b,c_aa,c_fj,c_hh,c_1i9,c_fn,c_1ge,c_1gp,c_0,c_1gf,c_175,c_1hi,c_1i4,c_1hj,c_19c,c_1as,c_19p,c_1,c_7,c_1ia,c_1df,c_1dg,c_1dq,c_8,c_1ff,c_1fg,c_1fo,c_1ib,c_1dl,c_1ic,c_1dv,Bool.false_or]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem kids_ok : (allKids 9 (inputs.map BitVec.toNat)).all (dead 9) = true := by
  rw [firstLayout]
  simp only [List.all_cons, List.all_nil, Bool.true_and, branchClosed0, branchClosed1, branchClosed2, branchClosed3, branchClosed4, branchClosed5, branchClosed6, branchClosed7, branchClosed8, branchClosed9, branchClosed10, branchClosed11, branchClosed12, branchClosed13, branchClosed14, branchClosed15, branchClosed16, branchClosed17, branchClosed18, branchClosed19, branchClosed20, branchClosed21, branchClosed22, branchClosed23, branchClosed24, branchClosed25, branchClosed26, branchClosed27, branchClosed28, branchClosed29, branchClosed30, branchClosed31, branchClosed32, branchClosed33, branchClosed34, branchClosed35, branchClosed36, branchClosed37, branchClosed38, branchClosed39, branchClosed40, branchClosed41, branchClosed42, branchClosed43, branchClosed44, branchClosed45, branchClosed46, branchClosed47, branchClosed48, branchClosed49, branchClosed50, branchClosed51, branchClosed52, branchClosed53, branchClosed54, branchClosed55, branchClosed56, branchClosed57, branchClosed58, branchClosed59, branchClosed60, branchClosed61, branchClosed62, branchClosed63, branchClosed64, branchClosed65, branchClosed66, branchClosed67, branchClosed68, branchClosed69, branchClosed70, branchClosed71, branchClosed72, branchClosed73, branchClosed74, branchClosed75, branchClosed76, branchClosed77, branchClosed78]

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 10 :=
  no_rep 10 (refute 9 inputs (by decide) roots_ok kids_ok target rfl)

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
def A (i : Fin 4) (j : Fin 4) := Nat.testBit 30014 (4*i.val+j.val)
def B (i : Fin 4) (j : Fin 4) := Nat.testBit 6078 (4*i.val+j.val)
private def oldRow (i : Fin 4) : Fin 4 := (#[0,3,1,2] : Array (Fin 4))[i.val]!
private def oldCol (j : Fin 4) : Fin 4 := (#[0,2,1,3] : Array (Fin 4))[j.val]!
private def pi (v : Fin 8) : Fin 8 := (#[4,6,7,5,0,2,1,3] : Array (Fin 8))[v.val]!
private def line (i : Fin 4) (j : Fin 4) (v : Fin 8) := (oneEach i j).getD v.val false
private theorem cells : ∀ i j, A (oldRow j) (oldCol i) = B i j := by decide +kernel
private theorem freshInputs : ∀ i j, List.ofFn (line i j) = oneEach i j := by decide +kernel
private theorem oldInputs : ∀ i j, List.ofFn ((line i j) ∘ pi) = oneEach (oldRow j) (oldCol i) := by decide +kernel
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

def M0 (i : Fin 6) (j : Fin 6) := Nat.testBit 7590416618 (6*i.val+j.val)
def M1 (i : Fin 6) (j : Fin 5) := Nat.testBit 239445114 (5*i.val+j.val)
def M2 (i : Fin 5) (j : Fin 5) := Nat.testBit 7709818 (5*i.val+j.val)
def M3 (i : Fin 5) (j : Fin 4) := Nat.testBit 226622 (4*i.val+j.val)
abbrev M4 := Transfer.A

private theorem step0 (C : Circuit) (hm : Monotone2 C) (hr : Represents M0 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M1 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M0 M1 10 1 rfl rfl id ((4 : Fin 6).succAbove)
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨3, 4, 3, 2, by decide +kernel⟩, ⟨0, 1, by decide +kernel⟩⟩

private theorem step1 (C : Circuit) (hm : Monotone2 C) (hr : Represents M1 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M2 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M1 M2 4 6 rfl rfl ((4 : Fin 6).succAbove) id
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨4, 2, 0, 2, by decide +kernel⟩, ⟨0, 1, by decide +kernel⟩⟩

private theorem step2 (C : Circuit) (hm : Monotone2 C) (hr : Represents M2 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M3 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M2 M3 7 2 rfl rfl id ((2 : Fin 5).succAbove)
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨4, 2, 4, 3, by decide +kernel⟩, ⟨0, 1, by decide +kernel⟩⟩

private theorem step3 (C : Circuit) (hm : Monotone2 C) (hr : Represents M3 C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents M4 D ∧ D.size + 1 ≤ C.size := by
  apply Minor.delete M3 M4 4 4 rfl rfl ((4 : Fin 5).succAbove) id
    (by decide +kernel) (by decide +kernel) ?_ C hm hr
  exact ⟨⟨4, 0, 0, 0, by decide +kernel⟩, ⟨0, 1, by decide +kernel⟩⟩

theorem lower (C : Circuit) (hm : Monotone2 C) (hr : Represents M0 C) : 15 ≤ C.size := by
  obtain ⟨D1,m1,r1,h1⟩ := step0 C hm hr
  obtain ⟨D2,m2,r2,h2⟩ := step1 D1 m1 r1
  obtain ⟨D3,m3,r3,h3⟩ := step2 D2 m2 r2
  obtain ⟨D4,m4,r4,h4⟩ := step3 D3 m3 r3
  have h := Transfer.lower D4 m4 r4
  omega

private def matrixCircuit : Circuit :=
  ⟨[⟨.or, [5, 9]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.or, [4, 12]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.or, [17, 10]⟩,
    ⟨.or, [13, 18]⟩,
    ⟨.or, [20, 11]⟩,
    ⟨.and, [15, 19]⟩,
    ⟨.and, [14, 21]⟩,
    ⟨.and, [13, 18]⟩,
    ⟨.or, [22, 23]⟩,
    ⟨.or, [25, 24]⟩], 26⟩
theorem upper : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 15 ∧ Represents M0 C := by
  refine ⟨matrixCircuit, ?_, ?_, by decide, by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 15 at hj
    interval_cases j <;> decide

end PEqualNP.Outside.V_meta_124279__k15_aux

theorem PEqualNP.Outside.V_meta_124279__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7590416618 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7590416618 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124279__k15_aux.upper, fun C hm _ hr => PEqualNP.Outside.V_meta_124279__k15_aux.lower C hm hr⟩
