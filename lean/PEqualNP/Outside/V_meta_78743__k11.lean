import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_78743__k11_aux
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def mask256:Nat:=2 ^ 256 - 1
def negD (d w:Nat):Nat:=(w^^^mask256)&&&d
def andD (d a b:Nat):Nat:=(a&&&b)&&&d
def orD (d a b:Nat):Nat:=(a|||b)&&&d
def opD (d:Nat) (op:Nat) (a b:Nat):Nat :=
  if op==0 then andD d a b
  else if op==1 then orD d a b
  else if op==2 then andD d a (negD d b)
  else andD d (negD d a) b
def allowedB (u:Bool) (op:Nat):Bool :=
  decide (op < 2)||(u&&decide (op < 4))
def flipOp (op:Nat):Nat :=
  if op==2 then 3 else if op==3 then 2 else op
def nrmD (u:Bool) (d w:Nat):Nat :=
  if u&&w.testBit 0 then negD d w else w&&&d
def kept {α : Type} (b:Bool) (x : α) (xs:List α):List α :=
  if b then x :: xs else xs
def RunD (u:Bool) (d y:Nat) (t : ℕ) (ws:List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop,P 0 [y] →
    (∀ {s xs zs},List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a b r} (op:Nat) (ka kb:Bool),
      allowedB u op = true →
      opD d op a b ≠ 0 →
      opD d op a b ≠ d →
      opD d op a b ∉ (a :: b :: r) →
      P s (opD d op a b :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws
section
variable {u:Bool} {d y:Nat}
theorem Run.done : RunD u d y 0 [y]:=fun _ dn _ _=>dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD u d y s xs) :
    RunD u d y s zs:=fun P dn q b=>q p (h P dn q b)
theorem Run.two {s a b r} (op:Nat) (ka kb:Bool)
    (hop : allowedB u op = true)
    (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
    (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))) :
    RunD u d y (s + 1) (a :: b :: r):=fun P dn q v=>v op ka kb hop h0 hd hm (h P dn q v)
theorem Run.fold {P : ∀ t ws,RunD u d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD u d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (two : ∀ {s a b r} (op:Nat) (ka kb:Bool)
      (hop : allowedB u op = true)
      (h0 : opD d op a b ≠ 0) (hd : opD d op a b ≠ d) (hm : opD d op a b ∉ (a :: b :: r))
      (h : RunD u d y s (opD d op a b :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two op ka kb hop h0 hd hm h))
    {t ws} (h : RunD u d y t ws) : P t ws h:=by
  have hex:=h (fun s xs=>∃ h' : RunD u d y s xs,P s xs h')
    ⟨Run.done,done⟩
    (fun hp ⟨h',ih⟩=>⟨Run.perm hp h',perm hp h' ih⟩)
    (fun op ka kb hop h0 hd hm ⟨h',ih⟩=>⟨Run.two op ka kb hop h0 hd hm h',two op ka kb hop h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp=>hp
end
theorem allowed_cases {u:Bool} {op:Nat} (h : allowedB u op = true) :
    op = 0 ∨ op = 1 ∨ (u = true ∧ op = 2) ∨ (u = true ∧ op = 3):=by
  simp only [allowedB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨hu,h⟩
  · omega
  · have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨hu,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hu,rfl⟩))
theorem opD_comm {u:Bool} (d:Nat) {op:Nat} (hop : allowedB u op = true) (a b:Nat) :
    opD d op a b = opD d (flipOp op) b a:=by
  rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simp [opD,flipOp,andD,orD,Nat.and_comm,Nat.or_comm]
theorem flipOp_allowed {u:Bool} {op:Nat} (hop : allowedB u op = true) :
    allowedB u (flipOp op) = true:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [allowedB,flipOp]
theorem kept_map {α β : Type} (e : α → β) (b:Bool) (x : α) (xs:List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e):=by cases b <;> simp [kept]
theorem mem_kept {α : Type} (b:Bool) (x a : α) (xs:List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs:=by cases b <;> simp [kept]
theorem nodup_kept {α : Type} (b:Bool) (x : α) (xs:List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup:=by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h
theorem keep_perm {α : Type} {xs ys:List α} (p : xs.Perm ys) (b:Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys):=by cases b <;> simpa [kept] using p
theorem run_len {u d y s xs} (h : RunD u d y s xs) :
    xs.length ≤ s + 1:=by
  induction h using Run.fold with
  | done=>simp
  | perm hp _ ih=>rwa [← hp.length_eq]
  | two _ ka kb _ _ _ _ _ ih=>cases ka <;> cases kb <;> simp_all [kept] <;> omega
theorem zero_done {u d y t ws} (h : RunD u d y t ws) :
    t = 0 → ws = [y]:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | two=>simp
def IsConst (d w:Nat) : Prop:=(w&&&d) = 0 ∨ (w&&&d) = d
def isConstB (d w:Nat):Bool:=(w&&&d==0)||(w&&&d==d)
theorem isConstB_iff (d w:Nat) : isConstB d w = true ↔ IsConst d w:=by
  simp [isConstB,IsConst]
def Avail (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) : Prop :=
  IsConst d w ∨ (∃ v ∈ bank,(v&&&d) = (w&&&d)) ∨ (u = true ∧ ∃ v ∈ bank,(v&&&d) = negD d w)
def availB (u:Bool) (d:Nat) (bank:List Nat) (w:Nat):Bool :=
  let m:=w&&&d
  m==0||m==d||bank.any (fun v=>(v&&&d)==m) ||
    (u&&bank.any (fun v=>(v&&&d)==negD d w))
theorem availB_iff (u:Bool) (d:Nat) (bank:List Nat) (w:Nat) :
    availB u d bank w = true ↔ Avail u d bank w:=by
  simp [availB,Avail,IsConst,or_assoc]
def NatReach (u:Bool) (d:Nat) (roots:List Nat):Nat → List Nat → Prop
  | 0,bank=>bank = roots
  | p + 1,bank =>
    ∃ b a c op,allowedB u op = true ∧ bank = opD d op a c :: b ∧
      NatReach u d roots p b ∧ Avail u d b a ∧ Avail u d b c
def Lower (u:Bool) (d:Nat) (roots:List Nat) (T:Nat) (L:Nat) : Prop :=
  ∀ p bank,NatReach u d roots p bank → Avail u d bank T → L ≤ p
theorem avail_mono {d:Nat} {bank:List Nat} {w:Nat} (h : Avail false d bank w) :
    Avail true d bank w:=by
  rcases h with h | h | ⟨h,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · contradiction
theorem reach_up {d:Nat} {roots:List Nat} {p bank} (h:NatReach false d roots p bank) :
    NatReach true d roots p bank:=by
  induction p generalizing bank with
  | zero=>exact h
  | succ p ih =>
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=h
    have hop' : allowedB true op = true:=by
      rcases allowed_cases hop with rfl | rfl | ⟨hc,_⟩ | ⟨hc,_⟩ <;> first | decide | contradiction
    exact ⟨b,a,c,op,hop',rfl,ih hrb,avail_mono ha,avail_mono hc⟩
theorem lower_down {d:Nat} {roots:List Nat} {T L:Nat} (h : Lower true d roots T L) :
    Lower false d roots T L:=fun p bank hr ha=>h p bank (reach_up hr) (avail_mono ha)
theorem mask256_bit (i:Nat) : mask256.testBit i = decide (i < 256):=by
  rw [mask256,Nat.testBit_two_pow_sub_one]
theorem opD_and_sub {d d1:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d) (op a b:Nat) :
    opD d1 op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  have h2:=congrArg (fun v=>v.testBit i) hsub
  unfold opD
  split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] at * <;>
    cases hi : d.testBit i <;> simp_all
theorem negD_invol {d:Nat} (hd : d&&&mask256 = d) (a:Nat) :
    negD d (negD d a) = a&&&d:=by
  apply Nat.eq_of_testBit_eq; intro i
  have h1:=congrArg (fun v=>v.testBit i) hd
  simp only [negD,Nat.testBit_and,Nat.testBit_xor] at *
  cases hi : d.testBit i <;> cases ha : a.testBit i <;> simp_all
theorem negD_mask (d a:Nat) : negD d (a&&&d) = negD d a:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD,Nat.testBit_and,Nat.testBit_xor]
  cases d.testBit i <;> simp
theorem andD_mask (d a b:Nat) : andD d (a&&&d) (b&&&d) = andD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD,Nat.testBit_and]
  cases d.testBit i <;> simp
theorem orD_mask (d a b:Nat) : orD d (a&&&d) (b&&&d) = orD d a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD,Nat.testBit_and,Nat.testBit_or]
  cases d.testBit i <;> simp
theorem opD_mask_self (d op a b:Nat) : opD d op a b&&&d = opD d op a b:=by
  apply Nat.eq_of_testBit_eq; intro i
  unfold opD; split_ifs <;> simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor] <;>
    cases d.testBit i <;> simp
theorem negD_const {d:Nat} (hd : d&&&mask256 = d) {a:Nat} (hc : IsConst d a) :
    IsConst d (negD d a):=by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i:=congrArg (fun v=>v.testBit i) h0
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i:=congrArg (fun v=>v.testBit i) h1
    have hdi:=congrArg (fun v=>v.testBit i) hd
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
theorem avail_cons {u:Bool} {d:Nat} {bank:List Nat} (z w:Nat) (h : Avail u d bank w) :
    Avail u d (z :: bank) w:=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨hu,v,hv,he⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl ⟨v,List.mem_cons_of_mem _ hv,he⟩)
  · exact Or.inr (Or.inr ⟨hu,v,List.mem_cons_of_mem _ hv,he⟩)
theorem avail_of_eq {u:Bool} {d:Nat} {bank:List Nat} {v w:Nat}
    (he : v&&&d = w&&&d) (h : Avail u d bank v) : Avail u d bank w:=by
  rcases h with (h0 | h1) | ⟨x,hx,hxe⟩ | ⟨hu,x,hx,hxe⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr (Or.inl ⟨x,hx,hxe.trans he⟩)
  · exact Or.inr (Or.inr ⟨hu,x,hx,hxe.trans (by rw [← negD_mask,he,negD_mask])⟩)
theorem avail_neg {d:Nat} (hd : d&&&mask256 = d) {bank:List Nat} {w:Nat}
    (h : Avail true d bank w) : Avail true d bank (negD d w):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨_,v,hv,he⟩
  · exact Or.inl (negD_const hd hc)
  · refine Or.inr (Or.inr ⟨rfl,v,hv,?_⟩)
    rw [negD_invol hd,he]
  · refine Or.inr (Or.inl ⟨v,hv,?_⟩)
    rw [he]; simp [negD,Nat.and_assoc,Nat.and_self]
theorem opD_const_left {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {op:Nat}
    (hop : allowedB u op = true) {a b:Nat} (hc : IsConst d a) :
    (opD d op a b&&&d = 0) ∨ (opD d op a b&&&d = d) ∨
      (opD d op a b&&&d = b&&&d) ∨ (u = true ∧ opD d op a b&&&d = negD d b):=by
  rcases allowed_cases hop with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,Nat.testBit_and,Nat.zero_testBit,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,andD,Nat.testBit_and,beq_self_eq_true,ite_true] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      simp only [opD,orD,Nat.testBit_and,Nat.testBit_or,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · right; right; right; refine ⟨hu,?_⟩
      apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · rcases hc with h0 | h1
    · right; right; left; apply Nat.eq_of_testBit_eq; intro i
      have h0i:=congrArg (fun v=>v.testBit i) h0
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h1i:=congrArg (fun v=>v.testBit i) h1
      have hdi:=congrArg (fun v=>v.testBit i) hd
      simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit,beq_self_eq_true,ite_true,ite_false] at *
      cases hd' : d.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
theorem countP_kept_ge {α : Type} (p : α → Bool) (b:Bool) (a : α) (xs:List α) :
    xs.countP p ≤ (kept b a xs).countP p:=by
  cases b <;> simp [kept,List.countP_cons] <;> split <;> omega
theorem contraction {u:Bool} {d d1 T:Nat} (hd : d&&&mask256 = d) (hsub : d&&&d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD u d1 T s ws) {roots p bank}
    (hp:NatReach u d roots p bank) (hs : ∀ w ∈ ws,Avail u d bank w) :
    ∃ q next,NatReach u d roots q next ∧ Avail u d next T ∧
      q + ws.countP (isConstB d) ≤ p + s:=by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false:=by
      cases hc : isConstB d T with
      | false=>rfl
      | true=>exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p,bank,hp,hs T (by simp),by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q,next,hq,ht,hle⟩:=ih hp (fun w hw=>hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q,next,hq,ht,hle⟩
  | @two s a b r op ka kb hop _ _ _ _ ih =>
    have ha:=hs a List.mem_cons_self
    have hb:=hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1:=opD d1 op a b
    set z0:=opD d op a b
    have hz_eq : z1&&&d = z0&&&d:=by
      rw [opD_and_sub hd hsub,opD_mask_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail u d bank z1:=by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd hb)
        · dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨rfl,hn⟩
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
          · exact avail_of_eq (by rw [hn]; simp [negD,Nat.and_assoc,Nat.and_self]) (avail_neg hd ha)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d bank w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0):=by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true:=(isConstB_iff _ _).2 hca
          rcases opD_const_left hd hop hca with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1,hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b:=by simp only [isConstB,hz_eq.trans he]
            simp [ha1,hzb]
          · have hzb : isConstB d z1 = isConstB d b:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d b&&&d = negD d b:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hnb : IsConst d (negD d b):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq.symm.trans h1)))
                have h2:=negD_const hd hnb
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro hb'; have hnb:=negD_const hd hb'
                rcases hnb with h0 | h1
                · exact Or.inl (hz_eq.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq.trans (hn.trans (hnm.symm.trans h1)))
            simp [ha1,hzb]
        · have hb1 : isConstB d b = true:=(isConstB_iff _ _).2 hcb
          have hz_eq' : z1&&&d = opD d (flipOp op) b a&&&d:=by rw [hz_eq]; dsimp only [z0]; rw [opD_comm d hop a b]
          rcases opD_const_left hd (flipOp_allowed hop) hcb with h0 | h1 | he | ⟨_,hn⟩
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1,hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true:=(isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1,hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a:=by simp only [isConstB,hz_eq'.trans he]
            simp [hb1,hza]
          · have hza : isConstB d z1 = isConstB d a:=by
              apply Bool.eq_iff_iff.2; rw [isConstB_iff,isConstB_iff]
              have hnm : negD d a&&&d = negD d a:=by simp [negD,Nat.and_assoc,Nat.and_self]
              constructor
              · intro hz; have hna : IsConst d (negD d a):=by
                  rcases hz with h0 | h1
                  · exact Or.inl (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h0)))
                  · exact Or.inr (hnm.trans (hn.symm.trans (hz_eq'.symm.trans h1)))
                have h2:=negD_const hd hna
                rw [negD_invol hd] at h2
                rcases h2 with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)]
              · intro ha'; have hna:=negD_const hd ha'
                rcases hna with h0 | h1
                · exact Or.inl (hz_eq'.trans (hn.trans (hnm.symm.trans h0)))
                · exact Or.inr (hz_eq'.trans (hn.trans (hnm.symm.trans h1)))
            simp [hb1,hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
    · have hna : isConstB d a = false:=by
        cases h : isConstB d a with | false=>rfl | true=>exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false:=by
        cases h : isConstB d b with | false=>rfl | true=>exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach':NatReach u d roots (p + 1) (z0 :: bank):=⟨bank,a,b,op,hop,rfl,hp,ha,hb⟩
      have hz_av : Avail u d (z0 :: bank) z1:=Or.inr (Or.inl ⟨z0,List.mem_cons_self,hz_eq.symm⟩)
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r),Avail u d (z0 :: bank) w:=by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept,mem_kept] at hw
          rcases hw with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q,next,hq,ht,hle⟩:=ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons,hna,hnb,Bool.false_eq_true,ite_false] at hle ⊢
      exact ⟨q,next,hq,ht,by omega⟩
theorem nrmD_mask (u:Bool) (d w:Nat) : nrmD u d w&&&d = nrmD u d w:=by
  unfold nrmD; split <;> simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_of_bit0_false (u:Bool) (d w:Nat) (hw : w.testBit 0 = false) :
    nrmD u d w = w&&&d:=by
  simp [nrmD,hw]
theorem nrmD_and_d {d:Nat} (hd0 : d.testBit 0 = true) (u:Bool) (w:Nat) :
    nrmD u d (w&&&d) = nrmD u d w:=by
  unfold nrmD
  rw [Nat.testBit_and,hd0,Bool.and_true,negD_mask,Nat.and_assoc,Nat.and_self]
theorem nrmD_neg {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true) (w:Nat) :
    nrmD true d (negD d w) = nrmD true d w:=by
  have hm0 : mask256.testBit 0 = true:=by decide
  unfold nrmD
  have hnb : (negD d w).testBit 0 = !w.testBit 0:=by
    simp only [negD,Nat.testBit_and,Nat.testBit_xor,hd0,hm0,Bool.and_true,Bool.xor_true]
  rw [hnb]
  cases hw : w.testBit 0
  · simp [negD_invol hd]
  · simp [negD,Nat.and_assoc,Nat.and_self]
theorem nrmD_const_iff {d:Nat} (hd : d&&&mask256 = d) (u:Bool) (w:Nat) :
    (nrmD u d w ≠ 0 ∧ nrmD u d w ≠ d) ↔ ¬ IsConst d w:=by
  unfold nrmD
  have hnm : negD d w&&&d = negD d w:=by simp [negD,Nat.and_assoc,Nat.and_self]
  split
  · constructor
    · rintro ⟨h0,h1⟩ hc
      rcases negD_const hd hc with hn0 | hn1
      · exact h0 (hnm.symm.trans hn0)
      · exact h1 (hnm.symm.trans hn1)
    · intro hnc; refine ⟨fun h0=>?_,fun h1=>?_⟩
      · have:=negD_const hd (a:=negD d w) (Or.inl (hnm.trans h0))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
      · have:=negD_const hd (a:=negD d w) (Or.inr (hnm.trans h1))
        rw [negD_invol hd] at this
        exact hnc (by rcases this with e | e <;> [exact Or.inl (by simpa [Nat.and_assoc,Nat.and_self] using e); exact Or.inr (by simpa [Nat.and_assoc,Nat.and_self] using e)])
  · simp [IsConst,not_or]
theorem opD_bit {d:Nat} (hd : d&&&mask256 = d) (op a b i:Nat) (hdi : d.testBit i = true) :
    (opD d op a b).testBit i =
      if op==0 then a.testBit i&&b.testBit i
      else if op==1 then a.testBit i||b.testBit i
      else if op==2 then a.testBit i&&!(b.testBit i)
      else !(a.testBit i)&&b.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold opD; split_ifs <;>
    simp only [andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_bit {d:Nat} (hd : d&&&mask256 = d) (w i:Nat) (hdi : d.testBit i = true) :
    (nrmD true d w).testBit i = if w.testBit 0 then !(w.testBit i) else w.testBit i:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hdi] at this; exact this
  unfold nrmD
  cases hw0 : w.testBit 0 <;>
    simp only [hw0,Bool.true_and,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,
      negD,Nat.testBit_and,Nat.testBit_xor,hdi,hmi,Bool.and_true,Bool.xor_true]
theorem nrmD_opD {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (u:Bool) (op:Nat) (hop : allowedB u op = true) (a b:Nat) :
    ∃ op',allowedB u op' = true ∧
      nrmD u d (opD d op a b) = opD d op' (nrmD u d a) (nrmD u d b):=by
  cases u with
  | false =>
    rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
    · exact ⟨0,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,andD,Bool.false_and,Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,Nat.testBit_and]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,rfl,by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [nrmD,opD,orD,Bool.false_and,Bool.false_eq_true,ite_false]
        simp only [show (1==0) = false from rfl,show (1==1) = true from rfl,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_or]
        cases d.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · contradiction
    · contradiction
  | true =>
    have h4 : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3:=by
      rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    have hbit : ∀ (e:Nat),
        (∀ i,d.testBit i = true →
          (nrmD true d (opD d op a b)).testBit i =
          (opD d e (nrmD true d a) (nrmD true d b)).testBit i) →
        nrmD true d (opD d op a b) = opD d e (nrmD true d a) (nrmD true d b):=by
      intro e h; apply Nat.eq_of_testBit_eq; intro i
      by_cases hdi : d.testBit i = true
      · exact h i hdi
      · have hf : d.testBit i = false:=Bool.eq_false_iff.2 hdi
        have h1:=congrArg (fun v=>v.testBit i) (nrmD_mask true d (opD d op a b))
        have h2:=congrArg (fun v=>v.testBit i) (opD_mask_self d e (nrmD true d a) (nrmD true d b))
        simp only [Nat.testBit_and,hf,Bool.and_false] at h1 h2; exact h1.symm.trans h2
    rcases h4 with rfl | rfl | rfl | rfl <;>
      cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨3,by decide,hbit 3 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨1,by decide,hbit 1 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨0,by decide,hbit 0 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
    · exact ⟨2,by decide,hbit 2 fun i hdi=>by rw [nrmD_bit hd _ i hdi,opD_bit hd _ _ _ 0 hd0,opD_bit hd _ _ _ i hdi,opD_bit hd _ _ _ i hdi,nrmD_bit hd a i hdi,nrmD_bit hd b i hdi,ha0,hb0]; cases a.testBit i <;> cases b.testBit i <;> rfl⟩
theorem avail_nrm_mem {u:Bool} {d:Nat} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    {b:List Nat} {w:Nat} (h : Avail u d b w) (hnc : ¬ IsConst d w) :
    nrmD u d w ∈ b.map (nrmD u d):=by
  rcases h with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact absurd hc hnc
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_and_d hd0]
  · refine List.mem_map.2 ⟨v,hv,?_⟩
    rw [← nrmD_and_d hd0,he,nrmD_neg hd hd0]
theorem pull_two {u:Bool} {d Y k ws} (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hnd : ws.Nodup) (hprop : ∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) (h : RunD u d Y k ws)
    {b:List Nat} {a c:Nat} (op:Nat) (hop : allowedB u op = true)
    (ha : Avail u d b a) (hc : Avail u d b c)
    (hsub : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d)) :
    ∃ k' ws',k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws',w ∈ b.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  set z:=nrmD u d (opD d op a c)
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (nrmD u d)
    · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm,h⟩
    · have hzp:=hprop z hzm
      obtain ⟨op',hop',hez⟩:=nrmD_opD hd hd0 u op hop a c
      have ha_nc : ¬ IsConst d a:=by
        intro hca
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        rcases opD_const_left hd hop hca with e0 | e1 | ec | ⟨rfl,en⟩
        · exact hznc (Or.inl e0)
        · exact hznc (Or.inr e1)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by rcases hcc with e | e <;> [exact Or.inl (ec.trans e); exact Or.inr (ec.trans e)])
          have hz_eq : z = nrmD u d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),ec,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
        · have hcn : ¬ IsConst d c:=fun hcc=>hznc (by
            rcases negD_const hd hcc with e | e
            · exact Or.inl (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e))
            · exact Or.inr (en.trans (by simpa [negD,Nat.and_assoc,Nat.and_self] using e)))
          have hz_eq : z = nrmD true d c:=by dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 hc hcn)
      have hc_nc : ¬ IsConst d c:=by
        intro hcc
        have hznc : ¬ IsConst d (opD d op a c):=(nrmD_const_iff hd u _).1 hzp
        have hcm : opD d op a c = opD d (flipOp op) c a:=opD_comm d hop a c
        rcases opD_const_left hd (flipOp_allowed hop) hcc with e0 | e1 | ea | ⟨rfl,en⟩
        · exact hznc (Or.inl (hcm.symm ▸ e0))
        · exact hznc (Or.inr (hcm.symm ▸ e1))
        · have hz_eq : z = nrmD u d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 u (opD d op a c),hcm,ea,nrmD_and_d hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
        · have hz_eq : z = nrmD true d a:=by
            dsimp only [z]; rw [← nrmD_and_d hd0 true (opD d op a c),hcm,en,nrmD_neg hd hd0]
          exact hzb (hz_eq ▸ avail_nrm_mem hd hd0 ha ha_nc)
      set a':=nrmD u d a
      set c':=nrmD u d c
      have ha'_mem : a' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 ha ha_nc
      have hc'_mem : c' ∈ b.map (nrmD u d):=avail_nrm_mem hd hd0 hc hc_nc
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d:=(nrmD_const_iff hd u a).2 ha_nc
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d:=(nrmD_const_iff hd u c).2 hc_nc
      have hne_ac : a' ≠ c':=by
        intro heq
        have hz_eq : opD d op' a' a' = a' ∨ opD d op' a' a' = 0:=by
          rcases allowed_cases hop' with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,andD,Nat.testBit_and] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · left; apply Nat.eq_of_testBit_eq; intro i
            have hm:=congrArg (fun v=>v.testBit i) (nrmD_mask u d a)
            change (a'&&&d).testBit i = a'.testBit i at hm
            simp only [opD,orD,Nat.testBit_and,Nat.testBit_or] at hm ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
          · right; apply Nat.eq_of_testBit_eq; intro i
            have hdi:=congrArg (fun v=>v.testBit i) hd
            simp only [opD,andD,negD,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at hdi ⊢
            cases hd' : d.testBit i <;> cases ha' : a'.testBit i <;> simp_all
        have hez' : z = opD d op' a' a':=by
          have : z = opD d op' a' c':=hez
          rw [← heq] at this; exact this
        rcases hz_eq with e | e
        · exact hzb ((hez'.trans e).symm ▸ ha'_mem)
        · exact hzp.1 (hez'.trans e)
      set rest:=ws.erase z
      have hrest_nd : rest.Nodup:=hnd.erase z
      have hrest_sub : ∀ w ∈ rest,w ∈ b.map (nrmD u d):=by
        intro w hw
        have ⟨hne,hm⟩:=hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest,w ≠ 0 ∧ w ≠ d:=fun w hw=>hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest):=List.perm_cons_erase hzm
      have h1 : RunD u d Y k (opD d op' a' c' :: rest):=by
        rw [← hez]; exact Run.perm hp1 h
      set ka:=decide (a' ∈ rest)
      set kb:=decide (c' ∈ rest)
      set tail:=(rest.erase a').erase c'
      have htail_nd : tail.Nodup:=(hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail:=by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail:=(hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail:=by
        rw [mem_kept]; rintro (⟨_,h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)):=by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept,mem_kept,(hrest_nd.erase a').mem_erase_iff,hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka,kb]
      have h2:=Run.perm (hrest_perm.cons _) h1
      have hne0 : opD d op' a' c' ≠ 0:=fun h0=>hzp.1 (hez.trans h0)
      have hned : opD d op' a' c' ≠ d:=fun h1=>hzp.2 (hez.trans h1)
      have hnm : opD d op' a' c' ∉ (a' :: c' :: tail):=by
        rw [← hez,List.mem_cons,List.mem_cons]; rintro (e | e | hm)
        · exact hzb (by simpa [z,e] using ha'_mem)
        · exact hzb (by simpa [z,e] using hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD u d Y (k + 1) (a' :: c' :: tail):=Run.two op' ka kb hop' hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac,hna_tail],List.nodup_cons.2 ⟨hnc_tail,htail_nd⟩⟩
      refine ⟨k + 1,a' :: c' :: tail,le_rfl,hnd3,?_,?_,h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k,ws,by omega,hnd,hprop,fun w hw=>by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm,h⟩
theorem reach_to_run_aux {u:Bool} {d:Nat} {roots:List Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hr:NatReach u d roots p bank) :
    ∀ {Y k ws},ws.Nodup → (∀ w ∈ ws,w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws,w ∈ bank.map (nrmD u d)) → RunD u d Y k ws →
      ∃ k' ws',k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws',w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws',w ∈ roots.map (nrmD u d)) ∧ RunD u d Y k' ws':=by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k,ws,by omega,hnd,hprop,hsub,hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    have hsub' : ∀ w ∈ ws,w ∈ nrmD u d (opD d op a c) :: b.map (nrmD u d):=by
      intro w hw; simpa [List.map_cons] using hsub w hw
    obtain ⟨k1,ws1,hk1,hnd1,hprop1,hsub1,hrun1⟩:=pull_two hd hd0 hnd hprop hrun op hop ha hc hsub'
    obtain ⟨k2,ws2,hk2,hnd2,hprop2,hsub2,hrun2⟩:=ih hrb hnd1 hprop1 hsub1 hrun1
    exact ⟨k2,ws2,by omega,hnd2,hprop2,hsub2,hrun2⟩
theorem reach_to_run {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} {p bank}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : ¬ IsConst d T) (hr:NatReach u d roots p bank) (ha : Avail u d bank T) :
    ∃ s ws,s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws,w ∈ roots.map (·&&&d)) ∧ RunD u d (T&&&d) s ws:=by
  have hTmem : T&&&d ∈ bank.map (nrmD u d):=by
    have:=avail_nrm_mem hd hd0 ha hnc
    rwa [nrmD_of_bit0_false u d T hT0] at this
  have hprop : ∀ w ∈ [T&&&d],w ≠ 0 ∧ w ≠ d:=by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e=>hnc (Or.inl e),fun e=>hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T&&&d],w ∈ bank.map (nrmD u d):=by
    intro w hw; rw [List.mem_singleton.1 hw]; exact hTmem
  obtain ⟨s,ws,hs,hnd,_,hsub',hrun⟩:=reach_to_run_aux hd hd0 hr (List.nodup_singleton _) hprop hsub Run.done
  have hrmap : roots.map (nrmD u d) = roots.map (·&&&d):=by
    apply List.map_congr_left
    intro r hr_m
    have h0:=List.all_eq_true.1 hR0 r hr_m
    simp only [Bool.not_eq_true'] at h0
    exact nrmD_of_bit0_false u d r h0
  rw [hrmap] at hsub'
  exact ⟨s,ws,by omega,hnd,hsub',hrun⟩
theorem runD_bits {u d y s ws} (hd : d&&&mask256 = d) (h : RunD u d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i = w.testBit j) : y.testBit i = y.testBit j:=by
  have hmi : mask256.testBit i = true:=by
    have:=congrArg (fun v=>v.testBit i) hd; simp [Nat.testBit_and,hi] at this; exact this
  have hmj : mask256.testBit j = true:=by
    have:=congrArg (fun v=>v.testBit j) hd; simp [Nat.testBit_and,hj] at this; exact this
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        simp [opD,andD,orD,negD,ha,hb,hi,hj,hmi,hmj]
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem runD_bits_le_mono {d y s ws} (h : RunD false d y s ws) (i j:Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws,w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j:=by
  induction h using Run.fold with
  | done=>exact hw _ (by simp)
  | perm hp _ ih=>exact ih (fun w h=>hw w (hp.mem_iff.1 h))
  | two op ka kb hop _ _ _ _ ih =>
    apply ih; have ha:=hw _ List.mem_cons_self; have hb:=hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm
    rcases List.mem_cons.1 hm with rfl | hr
    · rcases allowed_cases hop with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [opD,andD,beq_self_eq_true,ite_true,Nat.testBit_and,hi,hj,Bool.and_true]; grind
      · simp only [opD,orD,beq_self_eq_true,ite_true,ite_false,Nat.testBit_and,Nat.testBit_or,hi,hj,Bool.and_true]; grind
      · contradiction
      · contradiction
    · rw [mem_kept,mem_kept] at hr
      rcases hr with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hr
      · exact ha
      · exact hb
      · exact hw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
theorem lower_base {u:Bool} {d:Nat} {roots:List Nat} {T:Nat} (h : availB u d roots T = false) :
    Lower u d roots T 1:=by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht:=(availB_iff u d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p=>omega
def moveBits (tag d w:Nat):Nat :=
  ((w&&&tag) <<< d)|||((w >>> d)&&&tag) |||
    (w^^^((w&&&tag)|||(w&&&(tag <<< d))))
theorem moved (tag d i w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i):=by
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  simp only [moveBits,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind
theorem move_hom (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) (a b:Nat) :
    moveBits tag d (a&&&b) = (moveBits tag d a&&&moveBits tag d b) ∧
    moveBits tag d (a|||b) = (moveBits tag d a|||moveBits tag d b) ∧
    moveBits tag d (a^^^b) = (moveBits tag d a^^^moveBits tag d b):=by
  refine ⟨?_,?_,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,moved tag d i _ h] <;>
    split_ifs <;> simp
theorem move_zero (tag d:Nat) (h : (tag&&&(tag <<< d)) = 0) : moveBits tag d 0 = 0:=by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp
def applyMoves (ms:List (Nat × Nat)) (w:Nat):Nat :=
  ms.foldl (fun acc p=>moveBits p.1 p.2 acc) w
def moveOK256 (p:Nat × Nat):Bool :=
  (p.1&&&(p.1 <<< p.2)==0)&&(moveBits p.1 p.2 mask256==mask256)
theorem applyMoves_hom (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b,applyMoves ms (a&&&b) = applyMoves ms a&&&applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a|||b) = applyMoves ms a|||applyMoves ms b) ∧
    (∀ a b,applyMoves ms (a^^^b) = applyMoves ms a^^^applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256:=by
  induction ms with
  | nil=>exact ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl,rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    obtain ⟨⟨hz,hm⟩,hps⟩:=hok
    obtain ⟨hand,hor,hxor,h0,h256⟩:=ih hps
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves,List.foldl_cons,(move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves,List.foldl_cons,move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves,List.foldl_cons,hm]; exact h256
theorem move_invol (tag d w:Nat) (h : (tag&&&(tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w:=by
  apply Nat.eq_of_testBit_eq; intro i
  have ht:=congrArg (fun v:Nat=>v.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1,ite_true,moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false:=by
      have htd:=congrArg (fun v:Nat=>v.testBit (d + i)) h
      simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.zero_testBit] at htd
      have hge : d ≤ d + i:=Nat.le_add_right d i
      have hsub : d + i - d = i:=Nat.add_sub_cancel_left d i
      simp [hge,hsub,h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true:=by
      simp [Nat.testBit_shiftLeft,Nat.le_add_right,Nat.add_sub_cancel_left,h1]
    simp [h2,h3,Nat.add_sub_cancel_left]
  · simp only [h1,ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2,ite_true,moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h2
      simp [h2.2,Nat.add_sub_of_le h2.1]
    · simp [h1,h2,moved tag d i w h]
theorem applyMoves_inj (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms):=by
  induction ms with
  | nil=>intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons,Bool.and_eq_true,moveOK256,beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves,List.foldl_cons] at h
    have h1:=ih hok.2 h
    have:=congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1,move_invol p.1 p.2 b hok.1.1] at this
theorem applyMoves_opD (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd : applyMoves ms d2 = d1) (op a b:Nat) :
    applyMoves ms (opD d2 op a b) = opD d1 op (applyMoves ms a) (applyMoves ms b):=by
  obtain ⟨hand,hor,hxor,_,h256⟩:=applyMoves_hom ms hok
  unfold opD; split_ifs <;> simp only [andD,orD,negD,hand,hor,hxor,h256,hd]
theorem applyMoves_runD {u d Y s} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD u d Y s ws) :
    RunD u d Y s (ws.map (applyMoves ms)):=by
  obtain ⟨_,_,_,h0,_⟩:=applyMoves_hom ms hok
  have hinj:=applyMoves_inj ms hok
  rw [← hY]
  induction h using Run.fold with
  | done=>exact Run.done
  | perm hp _ ih=>exact Run.perm (hp.map _) ih
  | @two s a b r op ka kb hop hne0 hned hnm _ ih =>
    have eop:=applyMoves_opD ms hok hd op a b
    have e1 : (opD d op a b :: kept ka a (kept kb b r)).map (applyMoves ms) =
        opD d op (applyMoves ms a) (applyMoves ms b) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))):=by
      simp [kept_map,eop]
    rw [e1] at ih
    refine Run.two op ka kb hop ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop,← List.map_cons,← List.map_cons,List.mem_map]; rintro ⟨x,hx,he⟩; exact hnm (hinj he ▸ hx)
theorem reach_map_moves {u:Bool} (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2:Nat} (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1)
    {roots1 roots2:List Nat} (hroots : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r)) :
    ∀ {p bank},NatReach u d2 roots2 p bank →
      ∃ bank',NatReach u d1 roots1 p bank' ∧ ∀ v ∈ bank,Avail u d1 bank' (applyMoves ms v):=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hav : ∀ {b b' w},(∀ v ∈ b,Avail u d1 b' (applyMoves ms v)) →
      Avail u d2 b w → Avail u d1 b' (applyMoves ms w):=by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
    · exact Or.inl (Or.inl (by rw [← hd,← hand,hz,h0]))
    · exact Or.inl (Or.inr (by rw [← hd,← hand,h1]))
    · have hve : applyMoves ms v&&&d1 = applyMoves ms w&&&d1:=by rw [← hd,← hand,← hand,he]
      exact avail_of_eq hve (hbb v hv)
    · have hve : applyMoves ms v&&&d1 = negD d1 (applyMoves ms w)&&&d1:=by
        rw [← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
      have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
      exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1,rfl,hroots⟩
  | succ p ih =>
    intro bank hr
    obtain ⟨b,a,c,op,hop,rfl,hrb,ha,hc⟩:=hr
    obtain ⟨b',hrb',hbb⟩:=ih hrb
    have ha':=hav hbb ha; have hc':=hav hbb hc
    refine ⟨opD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
      ⟨b',applyMoves ms a,applyMoves ms c,op,hop,rfl,hrb',ha',hc'⟩,?_⟩
    intro v hv; rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inr (Or.inl ⟨opD d1 op (applyMoves ms a) (applyMoves ms c),List.mem_cons_self,by
        rw [applyMoves_opD ms hok hd]⟩)
    · exact avail_cons _ _ (hbb v hv)
theorem lower_iso {u:Bool} {d1 d2 T1 T2 L:Nat} {roots1 roots2:List Nat}
    (ms:List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd1 : d1&&&mask256 = d1) (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r=>availB u d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower u d1 roots1 T1 L) : Lower u d2 roots2 T2 L:=by
  obtain ⟨hand,_,hxor,h0,h256⟩:=applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2,Avail u d1 roots1 (applyMoves ms r):=fun r hr =>
    (availB_iff u _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank',hrb',hbb⟩:=reach_map_moves ms hok hd1 hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl (Or.inl (by rw [← hT,← hd,← hand,hz,h0]))
  · exact Or.inl (Or.inr (by rw [← hT,← hd,← hand,ho]))
  · have hve : applyMoves ms v&&&d1 = T1&&&d1:=by rw [← hT,← hd,← hand,← hand,he]
    exact avail_of_eq hve (hbb v hv)
  · have hve : applyMoves ms v&&&d1 = negD d1 T1&&&d1:=by
      rw [← hT,← hd,← hand,he]; simp only [negD,hand,hxor,h256,hd,Nat.and_assoc,Nat.and_self]
    have hneg:=avail_neg hd1 (avail_of_eq hve (hbb v hv))
    exact avail_of_eq (by rw [negD_invol hd1,Nat.and_assoc,Nat.and_self]) hneg
def pairOK (d T:Nat) (p:Nat × Nat):Bool :=
  d.testBit p.1&&d.testBit p.2&&(T.testBit p.1 != T.testBit p.2)
def essOK (d T:Nat) (roots:List Nat) (a:Nat) (p:Nat × Nat):Bool :=
  pairOK d T p&&roots.all (fun v=>(v==a)||(v.testBit p.1==v.testBit p.2))
theorem countP_ge_sublist (p:Nat → Bool) {xs ys:List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs,a ∈ ys) (hall : ∀ a ∈ xs,p a = true) :
    xs.length ≤ ys.countP p:=by
  induction xs generalizing ys with
  | nil=>simp
  | cons a xs ih =>
    have ⟨hna,hnd'⟩:=List.nodup_cons.1 hnd
    have ham : a ∈ ys:=hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a):=List.perm_cons_erase ham
    rw [hperm.countP_eq,List.countP_cons,hall a List.mem_cons_self]
    have ih':=ih hnd' (fun x hx=>by
      have hne : x ≠ a:=fun e=>hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx=>hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true,List.length_cons]
    omega
theorem lower_slice {u:Bool} {d dSub T TSub L:Nat} {roots rootsSub:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB u dSub rootsSub) = true)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>isConstB dSub e.1&&essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true)
    (hprior : Lower u dSub rootsSub TSub L) :
    Lower u d roots T (L + singles.length):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T&&&d):=by
    intro h
    have e : (T&&&d)&&&dSub = TSub&&&dSub:=by
      rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hws_av : ∀ w ∈ ws,Avail u dSub rootsSub w:=by
    intro w hw
    obtain ⟨r,hr_m,rfl⟩:=List.mem_map.1 (hws_sub w hw)
    have hav:=(availB_iff u _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub]) hav
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hncSub' hrun (p:=0) (bank:=rootsSub) rfl hws_av
  have hTSub_av : Avail u dSub next TSub:=avail_of_eq (by
    rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht
  have hL : L ≤ q:=hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [Bool.and_eq_true,essOK,pairOK,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨_,⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst,isConstB dSub a = true:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt:=countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega
theorem lower_ess_count {u:Bool} {d T:Nat} {roots:List Nat}
    (hd : d&&&mask256 = d) (hd0 : d.testBit 0 = true)
    (hT0 : T.testBit 0 = false) (hR0 : roots.all (fun r=>!r.testBit 0) = true)
    (hnc : isConstB d T = false)
    (singles:List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e=>essOK d (T&&&d) (roots.map (·&&&d)) e.1 e.2) = true) :
    Lower u d roots T (singles.length - 1):=by
  have hnc' : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  intro p bank hr ha
  obtain ⟨s,ws,hs_le,_,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc' hr ha
  have hsin_mem : ∀ a ∈ singles.map Prod.fst,a ∈ ws:=by
    intro a ha
    obtain ⟨⟨a',r1,r2⟩,hm,rfl⟩:=List.mem_map.1 ha
    have hok:=List.all_eq_true.1 hs_ok (a',r1,r2) hm
    simp only [essOK,pairOK,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hok
    obtain ⟨⟨⟨hr1,hr2⟩,hdiff⟩,hiso⟩:=hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hcnt:=countP_ge_sublist (fun _=>true) hs_nd hsin_mem (fun _ _=>rfl)
  simp only [List.length_map,List.countP_true] at hcnt
  have hlen:=run_len hrun
  omega
def stepOp (u:Bool) (d:Nat) (st:Nat × List Nat) (g:Nat × Nat × Nat):Nat × List Nat :=
  if allowedB u g.1 then
    let om:=opD d g.1 g.2.1 g.2.2
    if availB u d st.2 om then st
    else if availB u d st.2 g.2.1&&availB u d st.2 g.2.2 then (st.1 + 1,om :: st.2)
    else st
  else st
def runOps (u:Bool) (d:Nat) (st:Nat × List Nat) (ops:List (Nat × Nat × Nat)):Nat × List Nat :=
  ops.foldl (stepOp u d) st
theorem getD_mem {xs:List Nat} {i:Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi
theorem avail_of_availB_pool {u:Bool} {d:Nat} (hd : d&&&mask256 = d)
    {bank pool:List Nat} (hsup : ∀ v ∈ pool,Avail u d bank v) {w:Nat}
    (hb : availB u d pool w = true) : Avail u d bank w:=by
  rcases (availB_iff u d pool w).1 hb with hc | ⟨v,hv,he⟩ | ⟨rfl,v,hv,he⟩
  · exact Or.inl hc
  · exact avail_of_eq he (hsup v hv)
  · have hneg:=avail_neg hd (hsup v hv)
    have he' : negD d v&&&d = w&&&d:=by
      rw [← negD_mask,he,negD_invol hd,Nat.and_assoc,Nat.and_self]
    exact avail_of_eq he' hneg
theorem stepOp_sound {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {roots bank:List Nat}
    (st:Nat × List Nat) (g:Nat × Nat × Nat)
    (hr:NatReach u d roots st.1 bank) (hsup : ∀ v ∈ st.2,Avail u d bank v) :
    ∃ bank',NatReach u d roots (stepOp u d st g).1 bank' ∧ ∀ v ∈ (stepOp u d st g).2,Avail u d bank' v:=by
  unfold stepOp; dsimp only
  split
  · rename_i hop
    split
    · exact ⟨bank,hr,hsup⟩
    · split
      · rename_i hab
        simp only [Bool.and_eq_true] at hab
        have ha:=avail_of_availB_pool hd hsup hab.1
        have hb:=avail_of_availB_pool hd hsup hab.2
        refine ⟨opD d g.1 g.2.1 g.2.2 :: bank,⟨bank,g.2.1,g.2.2,g.1,hop,rfl,hr,ha,hb⟩,?_⟩
        intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact Or.inr (Or.inl ⟨_,List.mem_cons_self,rfl⟩)
        · exact avail_cons _ _ (hsup v hv)
      · exact ⟨bank,hr,hsup⟩
  · exact ⟨bank,hr,hsup⟩
theorem runOps_sound {u:Bool} {d:Nat} (hd : d&&&mask256 = d) {roots:List Nat}
    (ops:List (Nat × Nat × Nat)) :
    ∀ (st:Nat × List Nat) (bank:List Nat),
      NatReach u d roots st.1 bank → (∀ v ∈ st.2,Avail u d bank v) →
      ∃ bank',NatReach u d roots (runOps u d st ops).1 bank' ∧ ∀ v ∈ (runOps u d st ops).2,Avail u d bank' v:=by
  induction ops with
  | nil=>intro st bank hr hsup; exact ⟨bank,hr,hsup⟩
  | cons g ops ih =>
    intro st bank hr hsup
    obtain ⟨bank1,hr1,hsup1⟩:=stepOp_sound hd st g hr hsup
    exact ih (stepOp u d st g) bank1 hr1 hsup1
def checkPool (u:Bool) (dSub LSub s:Nat) (st:Nat × List Nat) (ws:List Nat):Bool :=
  decide (s + st.1 < LSub + ws.countP (isConstB dSub))&&ws.all (availB u dSub st.2)
theorem checkPool_sound {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hdSub : dSub&&&mask256 = dSub) (hsub : dSub&&&d = dSub)
    (hT : T&&&dSub = TSub&&&dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (st:Nat × List Nat) (bank:List Nat)
    (hrb:NatReach u dSub rootsSub st.1 bank) (hsb : ∀ v ∈ st.2,Avail u dSub bank v)
    (hchk : checkPool u dSub LSub s st ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  intro hrun
  simp only [checkPool,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨hineq,hall⟩:=hchk
  have hws_av : ∀ w ∈ ws,Avail u dSub bank w:=fun w hw =>
    avail_of_availB_pool hdSub hsb (List.all_eq_true.1 hall w hw)
  have hnc' : ¬ IsConst dSub (T&&&d):=by
    intro h; have e : (T&&&d)&&&dSub = TSub&&&dSub:=by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  obtain ⟨q,next,hq,ht,hle⟩:=contraction hdSub hsub hnc' hrun hrb hws_av
  have hL:=hprior q next hq (avail_of_eq (by rw [Nat.and_assoc,Nat.and_comm d dSub,hsub,hT]) ht)
  omega
def subValidB (d dSub T TSub:Nat):Bool :=
  (dSub&&&mask256==dSub)&&(dSub&&&d==dSub)&&(T&&&dSub==TSub&&&dSub)&&!(isConstB dSub TSub)
theorem cpcs {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (ops:List (Nat × Nat × Nat)) (g:Nat × Nat × Nat)
    (hchk : checkPool u dSub LSub s (stepOp u dSub (runOps u dSub (0,rootsSub) ops) g) ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  have hsup0 : ∀ v ∈ rootsSub,Avail u dSub rootsSub v:=fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)
  obtain ⟨bank1,hr1,hsup1⟩:=runOps_sound hv.1.1.1 ops (0,rootsSub) rootsSub rfl hsup0
  obtain ⟨bank2,hr2,hsup2⟩:=stepOp_sound hv.1.1.1 _ g hr1 hsup1
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior _ bank2 hr2 hsup2 hchk
theorem checkRootSub_sound {u:Bool} {d dSub T TSub LSub s:Nat} {rootsSub ws:List Nat}
    (hv : subValidB d dSub T TSub = true)
    (hprior : Lower u dSub rootsSub TSub LSub)
    (hchk : checkPool u dSub LSub s (0,rootsSub) ws = true) :
    ¬ RunD u d (T&&&d) s ws:=by
  simp only [subValidB,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hv
  exact checkPool_sound hv.1.1.1 hv.1.1.2 hv.1.2 hv.2 hprior (0,rootsSub) rootsSub rfl (fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)) hchk
def coversP (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  if !u then
    pairs.all (fun p=>ws.any (fun w=>!w.testBit p.1&&w.testBit p.2))
  else
    pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem coversP_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : coversP u pairs ws = true:=by
  cases u with
  | false =>
    simp only [coversP,Bool.not_false,ite_true,List.all_eq_true,List.any_eq_true]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have hle:=runD_bits_le_mono h v1 u1 hp.1.1.2 hp.1.1.1 (fun w hw=>by
      have hbad:=hall w hw
      cases hu : w.testBit u1 <;> cases hv : w.testBit v1 <;> simp_all)
    rw [hp.1.2,hp.2] at hle; contradiction
  | true =>
    simp only [coversP,Bool.not_true,Bool.false_eq_true,ite_false,List.all_eq_true,List.any_eq_true,bne_iff_ne]
    intro ⟨u1,v1⟩ hm
    have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
    by_contra! hall
    have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2,hp.2] at heq; contradiction
def unorientedCov (pairs:List (Nat × Nat)) (ws:List Nat):Bool :=
  pairs.all (fun p=>ws.any (fun w=>w.testBit p.1 != w.testBit p.2))
theorem unorientedCov_ok {u:Bool} {d T s:Nat} (hd : d&&&mask256 = d)
    (pairs:List (Nat × Nat))
    (hpairs : pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    {ws:List Nat} (h : RunD u d (T&&&d) s ws) : unorientedCov pairs ws = true:=by
  simp only [unorientedCov,List.all_eq_true,List.any_eq_true,bne_iff_ne]
  intro ⟨u1,v1⟩ hm
  have hp:=List.all_eq_true.1 hpairs (u1,v1) hm
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hp
  by_contra! hall
  have heq:=runD_bits hd h u1 v1 hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2,hp.2] at heq; contradiction
def maskP (m:Nat):Nat:=2 ^ m - 1
def projBit (rs:List Nat) (w:Nat):Nat :=
  rs.foldr (fun r acc=>(acc <<< 1)|||(if w.testBit r then 1 else 0)) 0
theorem projBit_testBit (rs:List Nat) (w:Nat) (i:Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false:=by
  induction rs generalizing i with
  | nil=>simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false:=by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1,Bool.or_false]; exact ih i
def opP (mp op:Nat) (pa pb:Nat):Nat :=
  if op==0 then pa&&&pb
  else if op==1 then pa|||pb
  else if op==2 then pa&&&(pb^^^mp)
  else (pa^^^mp)&&&pb
theorem projBit_opD {dm:Nat} (hd : dm&&&mask256 = dm) {rs:List Nat}
    (hrs : ∀ r ∈ rs,dm.testBit r = true) (op a b:Nat) :
    projBit rs (opD dm op a b) = opP (maskP rs.length) op (projBit rs a) (projBit rs b):=by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < rs.length
  · have hdr:=hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true:=by
      have:=congrArg (fun v=>v.testBit rs[i]) hd; simp [Nat.testBit_and,hdr] at this; exact this
    unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_true,andD,orD,negD,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_true,hdr,hmr,Bool.and_true,Bool.xor_true] <;>
      (cases a.testBit rs[i] <;> cases b.testBit rs[i] <;> rfl)
  · unfold opD opP
    split_ifs <;>
      simp only [projBit_testBit,hi,dite_false,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
        maskP,Nat.testBit_two_pow_sub_one,decide_false,Bool.false_and,Bool.and_false,Bool.false_or,Bool.xor_false]
theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs:List α) (acc i:Nat) :
    (xs.foldl (fun a x=>a|||g x) acc).testBit i = (acc.testBit i||xs.any (fun x=>(g x).testBit i)):=by
  induction xs generalizing acc with
  | nil=>simp
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def colB (mp:Nat) (oriented:Bool) (p:Nat × Nat):Nat :=
  if oriented then (p.1^^^mp)&&&p.2 else p.1^^^p.2
def coversD (u:Bool) (mp:Nat) (dws:List (Nat × Nat × Nat)):Bool :=
  dws.foldl (fun acc d=>acc|||colB mp (!u) d.2) 0==mp
theorem coversD_eq (u:Bool) (pairs:List (Nat × Nat)) (ws:List Nat) :
    coversD u (maskP pairs.length) (ws.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) =
      coversP u pairs ws:=by
  set r1s:=pairs.map Prod.fst
  set r2s:=pairs.map Prod.snd
  set mp:=maskP pairs.length
  have hr1 : r1s.length = pairs.length:=List.length_map _
  have hr2 : r2s.length = pairs.length:=List.length_map _
  unfold coversD coversP
  cases u with
  | false =>
    simp only [Bool.not_false,colB,ite_true]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
        Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,
            Nat.testBit_two_pow_sub_one,decide_true,Bool.xor_true,r1s,r2s,List.getElem_map]
          exact hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_and,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Nat.testBit_two_pow_sub_one,decide_false,Bool.xor_false,Bool.and_false,not_false_eq_true,Bool.false_eq_true]
  | true =>
    simp only [Bool.not_true,colB,Bool.false_eq_true,ite_false]
    apply Bool.eq_iff_iff.2; rw [beq_iff_eq,List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i,hi,rfl⟩:=List.mem_iff_getElem.1 hpr
      have hb:=congrArg (fun v=>v.testBit i) heq
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map] at hb
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one,hi,decide_true] at hb
      obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 hb
      simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true] at hwt
      exact List.any_eq_true.2 ⟨w,hw,by simpa [r1s,r2s,bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,List.any_map]
      simp only [mp,maskP,Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi,decide_true]
        obtain ⟨w,hw,hwt⟩:=List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w,hw,by
          simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_true,r1s,r2s,List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi,decide_false,List.any_eq_false]
        intro w _
        simp only [Function.comp_def,Nat.testBit_xor,projBit_testBit,hr1,hr2,hi,dite_false,
          Bool.xor_false,Bool.false_eq_true,not_false_eq_true]
theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs:List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x==f a) = false:=beq_false_of_ne (fun e=>h (hinj e))
      have hx : (x==a) = false:=beq_false_of_ne h
      simp [hf,hx,ih]
def value6 (a b c d e f:Bool):Nat :=
  let x:=b.toNat + c.toNat
  let y:=(!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)
theorem value6_and : ∀ a b c d e f g h i j l m:Bool,
    value6 (a&&g) (b&&h) (c&&i) (d&&j) (e&&l) (f&&m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem value6_or : ∀ a b c d e f g h i j l m:Bool,
    value6 (a||g) (b||h) (c||i) (d||j) (e||l) (f||m)
      ≤ value6 a b c d e f + value6 g h i j l m:=by decide +kernel
theorem score_bound {d y s ws} (h : RunD false d y s ws) (hl : ws.length = s + 1)
    (v:Nat → Nat) (hand : ∀ a b,v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b,v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | two op ka kb hop _ _ _ h ih =>
    have hh:=run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih':=ih (by simp [kept]; omega)
    rcases allowed_cases hop with rfl | rfl | ⟨hc,_⟩ | ⟨hc,_⟩
    · simp only [opD,beq_self_eq_true,ite_true,kept,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons] at ih' ⊢
      grw [← Nat.add_assoc,← hand]; exact ih'
    · simp only [opD,beq_self_eq_true,ite_true,ite_false,kept,Bool.false_eq_true,List.map_cons,List.sum_cons] at ih' ⊢
      grw [← Nat.add_assoc,← hor]; exact ih'
    · contradiction
    · contradiction
def eval6 (a b c d e f v:Nat):=value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)
theorem eval6_bound {dm y s ws} (h : RunD false dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f:Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum:=by
  apply score_bound h hl
  · intro v w
    simpa only [eval6,andD,Nat.testBit_and,ha,hb,hc,hd,he,hf,Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6,orD,Nat.testBit_and,Nat.testBit_or,ha,hb,hc,hd,he,hf,Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
def sumBelow (v:Nat → Nat):List Nat → Nat → Bool
  | [],n=>n != 0
  | w :: ws,n=>decide (v w < n)&&sumBelow v ws (n - v w)
theorem sumBelow_iff (v:Nat → Nat) (ws:List Nat) (n:Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n:=by
  induction ws generalizing n with
  | nil=>simp [sumBelow]
  | cons w ws ih=>rw [sumBelow,Bool.and_eq_true,decide_eq_true_eq,ih,List.map_cons,List.sum_cons]; omega
def scoreCheck (dm y s:Nat) (ws:List Nat) (code:Nat):Bool :=
  let a:=code&&&255
  let b:=(code >>> 8)&&&255
  let c:=(code >>> 16)&&&255
  let d:=(code >>> 24)&&&255
  let e:=(code >>> 32)&&&255
  let f:=(code >>> 40)&&&255
  dm.testBit a&&dm.testBit b&&dm.testBit c&&dm.testBit d&&dm.testBit e&&dm.testBit f &&
    ws.length==s + 1&&sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)
theorem scoreCheck_no {dm y s ws} (h : RunD false dm y s ws) (code:Nat) :
    scoreCheck dm y s ws code = false:=by
  unfold scoreCheck
  by_cases hok : dm.testBit (code&&&255) = true ∧ dm.testBit ((code >>> 8)&&&255) = true ∧
      dm.testBit ((code >>> 16)&&&255) = true ∧ dm.testBit ((code >>> 24)&&&255) = true ∧
      dm.testBit ((code >>> 32)&&&255) = true ∧ dm.testBit ((code >>> 40)&&&255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha,hb,hc,hd,he,hf,hl⟩:=hok
    simp only [ha,hb,hc,hd,he,hf,hl,beq_self_eq_true,Bool.true_and]
    by_contra hbad
    have hsum:=(sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht:=Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true,beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1,ht.1.1.1.1.1.1.2,ht.1.1.1.1.1.2,ht.1.1.1.1.2,ht.1.1.1.2,ht.1.1.2,ht.1.2⟩
def scr (u:Bool) (dm y s:Nat) (pool:List Nat) (zs:List Nat):Bool :=
  !u&&zs.length==s + 1&&pool.any (scoreCheck dm y s zs)
theorem scr_no {u:Bool} {dm y s:Nat} (pool:List Nat) {zs:List Nat}
    (h : RunD u dm y s zs) : scr u dm y s pool zs = false:=by
  cases u with
  | true=>simp [scr]
  | false =>
    unfold scr; simp only [Bool.not_false,Bool.true_and]
    rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
    intro x _; rw [scoreCheck_no h x]; simp
def opsOf (u:Bool):List Nat:=if u then [0,1,2,3] else [0,1]
theorem mem_opsOf {u:Bool} {op:Nat} (hop : allowedB u op = true) : op ∈ opsOf u:=by
  rcases allowed_cases hop with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases u <;> decide
  · cases u <;> decide
  · decide
  · decide
def nextD (u:Bool) (dm:Nat) (slack:Nat) (ws:List Nat) (f : (Nat × Nat × Nat) → List Nat → Bool):Bool :=
  ws.any fun a =>
    let ra:=ws.erase a
    ra.any fun b =>
      a ≤ b&&(let r:=ra.erase b
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(ws.contains w) &&
            (f g (w :: r)||(slack ≥ 1&&(f g (w :: a :: r)||f g (w :: b :: r))) ||
              (slack ≥ 2&&f g (w :: a :: b :: r))))
theorem nextD_two_sorted {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  have ha:=p.mem_iff.1 List.mem_cons_self
  have pp:=(p.trans (List.perm_cons_erase ha)).cons_inv
  have hb:=pp.mem_iff.1 List.mem_cons_self
  have pr:=(pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh:=run_len h; have hl:=p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (opD dm op a b) = false:=by
    cases h : ws.contains (opD dm op a b) with
    | false=>rfl
    | true=>exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (opD dm op a b != 0) = true:=bne_iff_ne.2 h0
  have hdb : (opD dm op a b != dm) = true:=bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a,ha,?_⟩
  apply List.any_eq_true.2 ⟨b,hb,?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab,?_⟩
  apply List.any_eq_true.2 ⟨op,mem_opsOf hop,?_⟩
  simp only [h0b,hdb,hnc,Bool.not_false,Bool.true_and]
  have ht:=hf (op,a,b) _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht,Bool.true_or,Bool.or_true,Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])
theorem nextD_two {u:Bool} {dm y a b rest} {op:Nat} {ka kb:Bool} {s ws}
    (hop : allowedB u op = true) (p : (a :: b :: rest).Perm ws)
    (h0 : opD dm op a b ≠ 0) (hd : opD dm op a b ≠ dm) (hnm : opD dm op a b ∉ (a :: b :: rest))
    (h : RunD u dm y s (opD dm op a b :: kept ka a (kept kb b rest)))
    (f : (Nat × Nat × Nat) → List Nat → Bool) (hf : ∀ g ys,RunD u dm y s ys → f g ys = true) :
    nextD u dm (s + 2 - ws.length) ws f = true:=by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hop hab p h0 hd hnm h f hf
  · have he : opD dm op a b = opD dm (flipOp op) b a:=opD_comm dm hop a b
    have hnm' : opD dm (flipOp op) b a ∉ (b :: a :: rest):=by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (op:=flipOp op) (ka:=kb) (kb:=ka) (flipOp_allowed hop) hba
      ((List.Perm.swap _ _ _).trans p) (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _
theorem nextD_complete {u:Bool} {dm y t ws} (h : RunD u dm y t ws) :
    ∀ s,t = s + 1 → ∀ zs,ws.Perm zs → ∀ f : (Nat × Nat × Nat) → List Nat → Bool,
      (∀ g ys,RunD u dm y s ys → f g ys = true) →
      nextD u dm (s + 2 - zs.length) zs f = true:=by
  induction h using Run.fold with
  | done=>simp
  | perm p _ ih=>intro s he zs q; exact ih s he zs (p.trans q)
  | two op ka kb hop h0 hd hnm h _=>intro s he zs p f hf; cases he; exact nextD_two hop p h0 hd hnm h f hf
def span (f:Nat → Bool):Nat → Nat → Bool
  | 0,_=>true
  | n + 1,i=>f i&&span f n (i + 1)
theorem span_ok {f n o} (h : span f n o = true) : ∀ i,o ≤ i → i < o + n → f i = true:=by
  induction n generalizing o with
  | zero=>omega
  | succ n ih =>
    simp only [span,Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)
theorem range_split {P:Nat → Prop} {lo mid hi:Nat}
    (h1 : ∀ i,lo ≤ i → i < mid → P i) (h2 : ∀ i,mid ≤ i → i < hi → P i) :
    ∀ i,lo ≤ i → i < hi → P i:=fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi
def fld (T w i:Nat):Nat :=
  (T >>> (w * i))&&&(if w==32 then 4294967295 else if w==52 then 4503599627370495 else if w==256 then mask256 else 2 ^ w - 1)
def bsr (read:Nat → Nat) (h:Nat):Nat → Nat → Nat → Nat
  | 0,lo,_=>lo
  | f + 1,lo,hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo
def hw256 (seed w:Nat):Nat :=
  let x:=(((w&&&4294967295)^^^seed) * 2654435761 +
            (((w >>> 32)&&&4294967295)^^^seed) * 2246822519 +
            (((w >>> 64)&&&4294967295)^^^seed) * 3266489917 +
            (((w >>> 96)&&&4294967295)^^^seed) * 668265263 +
            (((w >>> 128)&&&4294967295)^^^seed) * 374761393 +
            (((w >>> 160)&&&4294967295)^^^seed) * 1274126177 +
            (((w >>> 192)&&&4294967295)^^^seed) * 2869860233 +
            (((w >>> 224)&&&4294967295)^^^seed) * 1640531527)&&&4294967295
  let y:=((x^^^(x >>> 16)) * 2246822519)&&&4294967295
  ((y^^^(y >>> 13)) * 3266489917)&&&4294967295
def hz (seed:Nat):List Nat → Nat
  | []=>0
  | w :: t=>hw256 seed w + hz seed t
def hk (seed:Nat) (zs:List Nat):Nat:=hz seed zs&&&4294967295
def found (S:Nat → Nat → List Nat) (N:Nat → Nat) (idx:Nat → List Nat → Nat)
    (s:Nat) (zs:List Nat):Bool :=
  decide (idx s zs < N s)&&zs.isPerm (S s (idx s zs))
def foundH (S:Nat → Nat → List Nat) (N:Nat → Nat) (htAt:Nat → Nat → Nat)
    (idxH:Nat → Nat → Nat) (s h:Nat) (zs:List Nat):Bool :=
  let i:=idxH s h
  decide (i < N s)&&(htAt s i==h)&&zs.isPerm (S s i)
def nextD_decor (u:Bool) (dm mp:Nat) (slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  dws.any fun da =>
    let a:=da.1
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b&&(let r:=ra.erase db
        (opsOf u).any fun op =>
          let w:=opD dm op a b
          let g:=(op,a,b)
          w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
            let dw:=(w,opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
            (f g (dw :: r)||(slack ≥ 1&&(f g (dw :: da :: r)||f g (dw :: db :: r))) ||
              (slack ≥ 2&&f g (dw :: da :: db :: r))))
theorem nextD_decor_gen (u:Bool) (dm mp:Nat) (dec:Nat → Nat × Nat × Nat)
    (hfst : ∀ w,(dec w).1 = w)
    (hop : ∀ op a b,(opD dm op a b,opP mp op (dec a).2.1 (dec b).2.1,opP mp op (dec a).2.2 (dec b).2.2) = dec (opD dm op a b))
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_decor u dm mp slack (ws.map dec) g = nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  have hinj : Function.Injective dec:=fun x y h=>by rw [← hfst x,← hfst y,h]
  have herase : ∀ (l:List Nat) x,(l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x=>erase_map_inj dec hinj l x
  have hcont : ∀ (l:List Nat) w,(l.map dec).any (fun x=>x.1==w) = l.contains w:=by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map,Function.comp_def,hfst,herase,hcont,hop,List.map_cons]
theorem nextD_decor_eq (u:Bool) {dm:Nat} (hd : dm&&&mask256 = dm)
    (pairs:List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true)
    (slack:Nat) (ws:List Nat) (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    let dec:=fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w)
    nextD_decor u dm (maskP pairs.length) slack (ws.map dec) g =
      nextD u dm slack ws (fun opab zs=>g opab (zs.map dec)):=by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro op a b
    simp only [dec,projBit_opD hd hr1,projBit_opD hd hr2,List.length_map]
def addC (x:Nat) (c:Nat × Nat × Nat):Nat × Nat × Nat :=
  (c.1|||x,c.2.1|||(c.1&&&x),c.2.2|||(c.2.1&&&x))
def cov3 (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)):Nat × Nat × Nat :=
  dws.foldl (fun c dw=>addC (colB mp d dw.2) c) (0,0,0)
def takeOne (c:Nat × Nat × Nat) (x:Nat):Nat:=(c.1^^^x)|||c.2.1
def takeTwo (c:Nat × Nat × Nat) (x y:Nat):Nat :=
  (c.1^^^(x|||y))|||(c.2.1&&&(x^^^y))|||c.2.2
theorem cov3_bit (mp:Nat) (d:Bool) (dws:List (Nat × Nat × Nat)) (i:Nat) :
    let k:=dws.countP (fun dw=>(colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k):=by
  have hgen : ∀ (xs:List (Nat × Nat × Nat)) (c:Nat × Nat × Nat) (k0:Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k:=k0 + xs.countP (fun dw=>(colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw=>addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k):=by
    intro xs
    induction xs with
    | nil=>intro c k0 ⟨h1,h2,h3⟩; simp [h1,h2,h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1,h2,h3⟩
      simp only [List.foldl_cons,List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)):=by
        simp only [addC,Nat.testBit_or,Nat.testBit_and,h1,h2,h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb,Nat.le_add_left]
      have ih':=ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb,↓reduceIte,Bool.false_eq_true,Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc,Nat.add_comm 1] using ih'
  simpa only [cov3,Nat.zero_testBit,Nat.zero_add] using hgen dws (0,0,0) 0 (by simp)
theorem cov3_perm (mp:Nat) (d:Bool) {xs ys:List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys:=by
  have heq : ∀ i,(cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i:=by
    intro i
    obtain ⟨a1,a2,a3⟩:=cov3_bit mp d xs i
    obtain ⟨b1,b2,b3⟩:=cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm,a2.trans b2.symm,a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i=>(heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i=>(heq i).2.2)
theorem takeOne_eq (mp:Nat) (d:Bool) (a:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,_⟩:=cov3_bit mp d (a :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeOne,Nat.testBit_or,Nat.testBit_xor,h1,h2,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,decide_true,Bool.xor_false,Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 1 ≤ k + 3 by omega,
      decide_true,Bool.xor_true,Bool.or_true,Bool.or_false]
theorem takeTwo_eq (mp:Nat) (d:Bool) (a b:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1:=by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1,h2,h3⟩:=cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1,_,_⟩:=cov3_bit mp d rest i
  simp only [takeTwo,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,h1,h2,h3,r1,List.countP_cons]
  set k:=rest.countP (fun dw=>(colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha,hb,Bool.false_eq_true,↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega,show 2 ≤ k + 3 by omega,show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega,show 2 ≤ k + 3 + 1 by omega,show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega,show 2 ≤ k + 3 + 1 + 1 by omega,show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true,Bool.xor_true,Bool.xor_false,Bool.or_true,Bool.or_false,Bool.and_true,Bool.and_false])
theorem cov3_coversD (u:Bool) (mp:Nat) (dw:Nat × Nat × Nat) (rest:List (Nat × Nat × Nat)) :
    ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2==mp) = coversD u mp (dw :: rest):=by
  have e : ((cov3 mp (!u) rest).1|||colB mp (!u) dw.2) =
      (dw :: rest).foldl (fun acc x=>acc|||colB mp (!u) x.2) 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1,_,_⟩:=cov3_bit mp (!u) rest i
    rw [foldl_or_testBit,Nat.zero_testBit,Bool.false_or,Nat.testBit_or,h1,List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw=>(colB mp (!u) dw.2).testBit i)) =
        rest.any (fun x=>(colB mp (!u) x.2).testBit i):=by
      rw [Bool.eq_iff_iff,decide_eq_true_eq,Nat.succ_le_iff,List.countP_pos_iff,List.any_eq_true]
    rw [hp,Bool.or_comm]
  unfold coversD; exact congrArg (·==mp) e
def nextD_cov (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (f : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool):Bool :=
  let ori:=!u
  let cov:=cov3 mp ori dws
  dws.any fun da =>
    let a:=da.1
    let ca:=colB mp ori da.2
    let ra:=dws.erase da
    ra.any fun db =>
      let b:=db.1
      a ≤ b &&
        (let cb:=colB mp ori db.2
         let base0:=takeTwo cov ca cb
         let base1a:=takeOne cov cb
         let base1b:=takeOne cov ca
         let r:=ra.erase db
         (opsOf u).any fun op =>
           let pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
           let cz:=colB mp ori pz
           let ok0:=(base0|||cz)==mp
           let ok1a:=slack ≥ 1&&((base1a|||cz)==mp)
           let ok1b:=slack ≥ 1&&((base1b|||cz)==mp)
           let ok2:=slack ≥ 2&&((cov.1|||cz)==mp)
           (ok0||ok1a||ok1b||ok2) &&
           (let w:=opD dm op a b
            let g:=(op,a,b)
            w != 0&&w != dm&&!(dws.any (fun x=>x.1==w)) &&
              let dw:=(w,pz)
              ((ok0&&f g (dw :: r))||(ok1a&&f g (dw :: da :: r)) ||
               (ok1b&&f g (dw :: db :: r))||(ok2&&f g (dw :: da :: db :: r)))))
theorem nextD_cov_eq (u:Bool) (dm mp slack:Nat) (dws:List (Nat × Nat × Nat))
    (g : (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool) :
    nextD_cov u dm mp slack dws g =
      nextD_decor u dm mp slack dws (fun opab dzs=>coversD u mp dzs&&g opab dzs):=by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨da,hda,db,hdb,hab,op,hop,_,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with ((⟨hu0,hf0⟩ | ⟨⟨hsl1,hu1a⟩,hf1a⟩) | ⟨⟨hsl1,hu1b⟩,hf1b⟩) | ⟨⟨hsl2,hu2⟩,hf2⟩
    · left; left; exact ⟨hcov0 ▸ hu0,hf0⟩
    · left; right; exact ⟨hsl1,Or.inl ⟨hcov1a ▸ hu1a,hf1a⟩⟩
    · left; right; exact ⟨hsl1,Or.inr ⟨hcov1b ▸ hu1b,hf1b⟩⟩
    · right; exact ⟨hsl2,hcov2 ▸ hu2,hf2⟩
  · rintro ⟨da,hda,db,hdb,hab,op,hop,⟨⟨hw0,hwdm⟩,hnw⟩,hfx⟩
    refine ⟨da,hda,db,hdb,hab,op,hop,?_⟩
    set pz:=(opP mp op da.2.1 db.2.1,opP mp op da.2.2 db.2.2)
    set dw:=(opD dm op da.1 db.1,pz)
    set ra:=dws.erase da
    set r:=ra.erase db
    have hp : dws.Perm (da :: db :: r):=(List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
    have hc2:=cov3_perm mp (!u) hp
    have hca:=cov3_perm mp (!u) (hp.trans (List.Perm.swap _ _ _))
    have hcov0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: r):=by rw [hc2,takeTwo_eq]; exact cov3_coversD u mp dw r
    have hcov1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: r):=by rw [hca,takeOne_eq]; exact cov3_coversD u mp dw (da :: r)
    have hcov1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: db :: r):=by rw [hc2,takeOne_eq]; exact cov3_coversD u mp dw (db :: r)
    have hcov2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) =
        coversD u mp (dw :: da :: db :: r):=by rw [hc2]; exact cov3_coversD u mp dw (da :: db :: r)
    rcases hfx with (⟨hc0,hg0⟩ | ⟨hsl1,⟨hc1a,hg1a⟩ | ⟨hc1b,hg1b⟩⟩) | ⟨hsl2,hc2',hg2⟩
    · have u0 : (takeTwo (cov3 mp (!u) dws) (colB mp (!u) da.2) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov0.symm ▸ hc0
      exact ⟨Or.inl (Or.inl (Or.inl u0)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inl ⟨u0,hg0⟩))⟩
    · have u1a : (takeOne (cov3 mp (!u) dws) (colB mp (!u) db.2)|||colB mp (!u) pz==mp) = true:=hcov1a.symm ▸ hc1a
      exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1,u1a⟩)),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inl (Or.inr ⟨⟨hsl1,u1a⟩,hg1a⟩))⟩
    · have u1b : (takeOne (cov3 mp (!u) dws) (colB mp (!u) da.2)|||colB mp (!u) pz==mp) = true:=hcov1b.symm ▸ hc1b
      exact ⟨Or.inl (Or.inr ⟨hsl1,u1b⟩),⟨⟨hw0,hwdm⟩,hnw⟩,Or.inl (Or.inr ⟨⟨hsl1,u1b⟩,hg1b⟩)⟩
    · have u2 : ((cov3 mp (!u) dws).1|||colB mp (!u) pz==mp) = true:=hcov2.symm ▸ hc2'
      exact ⟨Or.inr ⟨hsl2,u2⟩,⟨⟨hw0,hwdm⟩,hnw⟩,Or.inr ⟨⟨hsl2,u2⟩,hg2⟩⟩
def bar (u:Bool) (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat) (pool:List Nat)
    (mkCut:Nat → Nat → (Nat × Nat × Nat) → List Nat → Bool):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    !(nextD_cov u dm mp (s + 2 - dws.length) dws fun g dzs =>
        let zs:=dzs.map Prod.fst
        !(scr u dm Y s pool zs)&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz)))
def barP (u:Bool) (dm Y:Nat) (mp:Nat)
    (SD:Nat → Nat → List (Nat × Nat × Nat)) (S:Nat → Nat → List Nat)
    (N:Nat → Nat) (htAt idxH:Nat → Nat → Nat)
    (ori:List Nat → List Nat) (seed:Nat) (pool:List Nat)
    (mkPools:Nat → Nat → List (Nat × Nat × (Nat × List Nat))):Nat → Nat → Bool
  | 0,i=>!(S 0 i==[Y])
  | s + 1,i =>
    let dws:=SD (s + 1) i
    match mkPools (s + 1) i with
    | [] =>
      !(nextD_cov u dm mp (s + 2 - dws.length) dws fun _ dzs =>
          let zs:=dzs.map Prod.fst
          !(scr u dm Y s pool zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
    | p :: ps =>
      !(nextD_cov u dm mp (s + 2 - dws.length) dws fun g dzs =>
          let zs:=dzs.map Prod.fst
          !(scr u dm Y s pool zs) &&
          !((p :: ps).any fun e=>checkPool u e.1 e.2.1 s (stepOp u e.1 e.2.2 g) zs) &&
          (let cz:=ori zs; let h:=hk seed cz; !(foundH S N htAt idxH s h cz)))
theorem lower_of_search {u:Bool} {d T L:Nat} {roots:List Nat} {pairs:List (Nat × Nat)}
    (hinit : (d&&&mask256==d)&&d.testBit 0&&!(T.testBit 0)&&roots.all (fun r=>!r.testBit 0) &&
             !(isConstB d T)&&(roots.map (·&&&d)).Nodup &&
             pairs.all (fun p=>d.testBit p.1&&d.testBit p.2&&!(T&&&d).testBit p.1&&(T&&&d).testBit p.2) = true)
    (hpf : ∀ zs ∈ (roots.map (·&&&d)).sublists,zs ≠ roots.map (·&&&d) → unorientedCov pairs zs = false)
    (hno : ∀ s ≤ L - 1,RunD u d (T&&&d) s (roots.map (·&&&d)) → False) :
    Lower u d roots T L:=by
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hinit
  obtain ⟨⟨⟨⟨⟨⟨hd,hd0⟩,hT0⟩,hR0⟩,hncb⟩,hnd_xs⟩,hpairs⟩:=hinit
  have hnd_xs' : (roots.map (·&&&d)).Nodup:=by simpa using hnd_xs
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst d T:=fun h=>by rw [(isConstB_iff _ _).2 h] at hncb; contradiction
  obtain ⟨s,ws,hs_le,hnd,hws_sub,hrun⟩:=reach_to_run hd hd0 hT0 hR0 hnc hr ha
  have hperm_sub : ∃ zs,zs.Sublist (roots.map (·&&&d)) ∧ ws.Perm zs:=by
    refine ⟨(roots.map (·&&&d)).filter (fun x=>decide (x ∈ ws)),List.filter_sublist,?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ hnd_xs')).2 ?_
    intro x; simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx=>⟨hws_sub x hx,hx⟩,fun h=>h.2⟩
  obtain ⟨zs,hsub,hpz⟩:=hperm_sub
  have hrun':=Run.perm hpz hrun
  by_cases heq : zs = roots.map (·&&&d)
  · subst heq; exact hno s (by omega) hrun'
  · have hcov:=unorientedCov_ok hd pairs hpairs hrun'
    rw [hpf zs (List.mem_sublists.2 hsub) heq] at hcov; contradiction
theorem barP_eq (u:Bool) (dm Y mp:Nat) (SD S N htAt idxH ori seed pool mkPools s i) :
    barP u dm Y mp SD S N htAt idxH ori seed pool mkPools s i =
      bar u dm Y mp SD S N htAt idxH ori seed pool
        (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool u e.1 e.2.1 (s' - 1) (stepOp u e.1 e.2.2 g) zs) s i:=by
  cases s with
  | zero=>rfl
  | succ s =>
    unfold barP bar; dsimp only
    cases mkPools (s + 1) i with
    | nil=>simp
    | cons p ps=>rfl
theorem bar_all {u:Bool} {dm T:Nat} {pairs:List (Nat × Nat)} {r1s r2s mp SD S N htAt idxH ori seed pool mkCut cap}
    (hd : dm&&&mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j,SD s j = (S s j).map (fun w=>(w,projBit r1s w,projBit r2s w)))
    (hpairs : pairs.all (fun p=>dm.testBit p.1&&dm.testBit p.2&&!(T&&&dm).testBit p.1&&(T&&&dm).testBit p.2) = true)
    (hr : ∀ {v ys},RunD u dm (T&&&dm) v ys → RunD u dm (T&&&dm) v (ori ys))
    (hcut : ∀ {s i g ys},mkCut (s + 1) i g ys = true → ¬ RunD u dm (T&&&dm) s ys)
    (hc : ∀ s ≤ cap,∀ i < N s,bar u dm (T&&&dm) mp SD S N htAt idxH ori seed pool mkCut s i = true) :
    ∀ s ≤ cap,∀ i < N s,¬ RunD u dm (T&&&dm) s (S s i):=by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd,dm.testBit r = true:=by
    intro r hr'; obtain ⟨p,hp,rfl⟩:=List.mem_map.1 hr'
    have h:=List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb:=hc s hs i hi
    cases s with
    | zero=>simp [bar,zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (g:Nat × Nat × Nat) (zs:List Nat) :=
        coversP u pairs zs&&!(scr u dm (T&&&dm) s pool zs)&&!(mkCut (s + 1) i g zs) &&
        (let cz:=ori zs
         let h:=hk seed cz
         !(foundH S N htAt idxH s h cz))
      have hF (g zs) (hz : RunD u dm (T&&&dm) s zs) : F g zs = true:=by
        have hcz:=hr hz
        have hcutf : mkCut (s + 1) i g zs = false:=by
          cases h : mkCut (s + 1) i g zs with
          | false=>rfl
          | true=>exact absurd hz (hcut h)
        simp only [F,coversP_ok hd pairs hpairs hz,scr_no pool hz,hcutf,Bool.not_false,Bool.true_and,foundH]
        simp only [Bool.not_eq_true',Bool.and_eq_false_imp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
        rintro ⟨hj,_⟩
        by_contra! hp
        have p:=List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN:=nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD,List.length_map,nextD_cov_eq,nextD_decor_eq u hd pairs hr1 hr2] at hb
      have hFeq : (fun g zs=>coversD u (maskP pairs.length) (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))) &&
          (let zs':=(zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr u dm (T&&&dm) s pool zs')&&!(mkCut (s + 1) i g zs') &&
           (let cz:=ori zs'
            let h:=hk seed cz
            !(foundH S N htAt idxH s h cz)))) = F:=by
        funext g zs
        have hfst : (zs.map (fun w=>(w,projBit (pairs.map Prod.fst) w,projBit (pairs.map Prod.snd) w))).map Prod.fst = zs:=by
          simp [List.map_map,Function.comp_def]
        rw [coversD_eq,hfst]
        simp only [F,Bool.and_assoc]
      rw [hFeq,hN] at hb
      contradiction
def pickMin (seed:Nat) (orig:List Nat):List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [],best,_=>best
  | ms :: rest,best,bestH =>
    let img:=orig.map (applyMoves ms)
    let h:=hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH
theorem pickMin_runD {u:Bool} {dm Y v} (seed:Nat) (orig:List Nat) (h0 : RunD u dm Y v orig) :
    ∀ (syms:List (List (Nat × Nat))) (best:List Nat) (bestH:Nat),
      syms.all (fun ms=>ms.all moveOK256&&(applyMoves ms dm==dm)&&(applyMoves ms Y==Y)) = true →
      RunD u dm Y v best →
      RunD u dm Y v (pickMin seed orig syms best bestH)
  | [],_,_,_,hb=>hb
  | ms :: rest,best,bestH,hok,hb=>by
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb
def gvN (w:List Nat) (g : Gate):Nat :=
  match g.op with
  | .and=>g.inputs.foldr (fun i acc=>andD mask256 (w.getD i 0) acc) mask256
  | .or =>g.inputs.foldr (fun i acc=>orD mask256 (w.getD i 0) acc) 0
  | .not=>match g.inputs with | []=>mask256 | i :: _=>negD mask256 (w.getD i 0)
  | _=>0
def execN (gs:List Gate) (w:List Nat):List Nat :=
  gs.foldl (fun l g=>l ++ [gvN l g]) w
theorem gvN_bit (w:List Nat) (g : Gate) (r:Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i=>(w.map (·.testBit r)).getD i false):=by
  have hm : mask256.testBit r = true:=by simp [mask256_bit,hr]
  have hgd : ∀ i,(w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r:=by
    intro i; simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
    cases w[i]? with | none=>simp | some v=>rfl
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.all_cons,id_eq,andD,Nat.testBit_and,Nat.testBit_and,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    induction g.inputs with
    | nil=>simp
    | cons i l ih =>
      rw [List.foldr_cons,List.map_cons,List.any_cons,id_eq,orD,Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,hgd,ih]
  · simp only [gvN,GateOp.eval,h]
    cases g.inputs with
    | nil=>simp [hm]
    | cons i l=>simp only [List.map_cons,List.headD_cons,negD,Nat.testBit_and,Nat.testBit_xor,hm,Bool.and_true,Bool.xor_true,hgd]
theorem execN_bit (gs:List Gate) (w:List Nat) (r:Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g=>l ++ [g.op.eval (g.inputs.map fun i=>l.getD i false)]) (w.map (·.testBit r)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    simp only [execN,List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]
def isNotGate (g : Gate):Bool:=match g.op with | .not=>true | _=>false
theorem execN_reach (u:Bool) (gs:List Gate) (roots:List Nat)
    (hfan : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hmono : u = false → ∀ g ∈ gs,isNotGate g = false) :
    ∀ (p:Nat) (w bank:List Nat),NatReach u mask256 roots p bank →
      (∀ v ∈ w,Avail u mask256 bank v) →
      ∃ p' bank',p' ≤ p + gs.countP (fun g=>!isNotGate g) ∧ NatReach u mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w,Avail u mask256 bank' v:=by
  have hm256 : mask256&&&mask256 = mask256:=Nat.and_self _
  induction gs with
  | nil=>intro p w bank hr hsup; exact ⟨p,bank,by simp,hr,hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i,Avail u mask256 bank (w.getD i 0):=by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hstep : ∃ p1 bank1,p1 ≤ p + (if !isNotGate g then 1 else 0) ∧ NatReach u mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g],Avail u mask256 bank1 v):=by
      have hg:=hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      obtain ⟨hop,hlen⟩:=hg
      have hand_m : ∀ a,andD mask256 a mask256&&&mask256 = a&&&mask256:=fun a=>by
        simp [andD,Nat.and_assoc,Nat.and_self]
      have hor_0 : ∀ a,orD mask256 a 0&&&mask256 = a&&&mask256:=fun a=>by
        simp [orD,Nat.and_assoc,Nat.and_self]
      have lift_w : ∀ z,(∀ v ∈ w,Avail u mask256 (z :: bank) v):=fun z v hv=>avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 0 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,0,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by simp [opD,andD,Nat.and_assoc,Nat.and_self]⟩)
        · rw [hgi] at hlen; simp at hlen
      · have hn : (!isNotGate g) = true:=by simp [isNotGate,h]
        rw [hn]; simp only [ite_true]
        rcases hgi : g.inputs with _ | ⟨i,_ | ⟨j,_ | ⟨k,l⟩⟩⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN,h,hgi]))⟩
        · exact ⟨p,bank,by omega,hr,fun v hv=>by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1,opD mask256 1 (w.getD i 0) (w.getD j 0) :: bank,le_rfl,
            ⟨bank,_,_,1,by simp [allowedB],rfl,hr,hav_gd i,hav_gd j⟩,fun v hv=>?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi,List.foldr_cons,List.foldr_nil]
            exact Or.inr (Or.inl ⟨_,List.mem_cons_self,by apply Nat.eq_of_testBit_eq; intro r; simp [opD,orD]; cases mask256.testBit r <;> simp⟩)
        · rw [hgi] at hlen; simp at hlen
      · cases u with
        | false =>
          have hbad:=hmono rfl g List.mem_cons_self
          simp [isNotGate,h] at hbad
        | true =>
          have hn : (!isNotGate g) = false:=by simp [isNotGate,h]
          rw [hn]; simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
          rcases hgi : g.inputs with _ | ⟨i,l⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN,h,hgi]))⟩
          · exact ⟨p,bank,le_rfl,hr,fun v hv=>by
              rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
              · rw [List.mem_singleton.1 hv]; simp only [gvN,h,hgi]
                exact avail_neg hm256 (hav_gd i)⟩
    obtain ⟨p1,bank1,hp1,hr1,hsup1⟩:=hstep
    obtain ⟨p2,bank2,hp2,hr2,hsup2⟩:=ih (fun g' hg'=>hfan g' (List.mem_cons_of_mem _ hg'))
      (fun hu g' hg'=>hmono hu g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    rw [List.countP_cons]
    cases hb : !isNotGate g <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] at hp1 ⊢ <;>
      exact ⟨p2,bank2,by omega,hr2,hsup2⟩
def xs256:List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def pt8 (r:Nat) : Fin 8 → Bool:=fun i=>r.testBit i.val
theorem xs256_bits : ∀ r : Fin 256,xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val):=by
  decide +kernel
theorem countP_not_lt {gs:List Gate} {g : Gate} (hg : g ∈ gs) (hn : isNotGate g = true) :
    gs.countP (fun x=>!isNotGate x) + 1 ≤ gs.length:=by
  induction gs with
  | nil=>simp at hg
  | cons x xs ih =>
    rw [List.countP_cons,List.length_cons]
    rcases List.mem_cons.1 hg with rfl | hxs
    · simp only [hn,Bool.not_true,Bool.false_eq_true,ite_false]
      have:=List.countP_le_length (p:=fun y=>!isNotGate y) (l:=xs); omega
    · have:=ih hxs; cases hb : !isNotGate x <;> simp only [hb,ite_true,Bool.false_eq_true,ite_false] <;> omega
theorem directSplit_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb:Nat)
    (hT : ∀ r : Fin 256,T.testBit r.val = f (pt8 r.val))
    (hS : Lower true mask256 xs256 T (lb - 1))
    (hM : Lower false mask256 xs256 T lb) :
    ∀ t : ℕ,HasCircuitSize 8 f t → lb ≤ t:=by
  rintro t ⟨C,hfan,hsz,hev⟩
  have hout : (execN C.gates xs256).getD C.output 0&&&mask256 = T&&&mask256:=by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and,Nat.testBit_and,mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt,decide_true,Bool.and_true]
      have h1:=execN_bit C.gates xs256 r hlt (fun g hg=>(hfan g hg).1)
      have h2:=congrArg (fun l=>l.getD C.output false) h1
      rw [xs256_bits ⟨r,hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r:=by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none=>simp | some v=>rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r):=hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r,hlt⟩).symm)
    · simp [hlt]
  by_cases hhas : ∃ g ∈ C.gates,isNotGate g = true
  · obtain ⟨g,hg,hgn⟩:=hhas
    have hsup0 : ∀ v ∈ xs256,Avail true mask256 xs256 v:=fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)
    obtain ⟨p,bank,hp,hr,hsup⟩:=execN_reach true C.gates xs256 hfan (fun h=>Bool.noConfusion h) 0 xs256 xs256 rfl hsup0
    have hav_out : Avail true mask256 bank ((execN C.gates xs256).getD C.output 0):=by
      by_cases hi : C.output < (execN C.gates xs256).length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hL:=hS p bank hr (avail_of_eq hout hav_out)
    have hlt:=countP_not_lt hg hgn
    have : C.gates.length ≤ t:=hsz
    omega
  · push_neg at hhas
    have hmono : ∀ g ∈ C.gates,isNotGate g = false:=fun g hg=>Bool.eq_false_iff.2 (hhas g hg)
    have hsup0 : ∀ v ∈ xs256,Avail false mask256 xs256 v:=fun v hv=>Or.inr (Or.inl ⟨v,hv,rfl⟩)
    obtain ⟨p,bank,hp,hr,hsup⟩:=execN_reach false C.gates xs256 hfan (fun _=>hmono) 0 xs256 xs256 rfl hsup0
    have hav_out : Avail false mask256 bank ((execN C.gates xs256).getD C.output 0):=by
      by_cases hi : C.output < (execN C.gates xs256).length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hL:=hM p bank hr (avail_of_eq hout hav_out)
    have hle:=List.countP_le_length (p:=fun y=>!isNotGate y) (l:=C.gates)
    have : C.gates.length ≤ t:=hsz
    omega
def dom_7:=0xff
def roots_7:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0]
def dom_11:=0xf0f
def roots_11:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 3 0]
def dom_15:=0xffff
def roots_15:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0]
def dom_19:=0xf000f
def roots_19:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 4 0]
def dom_23:=0xff00ff
def roots_23:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 4 0]
def dom_27:=0xf0f0f0f
def roots_27:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_29:=0x33333333
def roots_29:List Nat:=[xs256.getD 0 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_30:=0x55555555
def roots_30:List Nat:=[xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_31:=0xffffffff
def roots_31:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0]
def dom_63:=0xffffffffffffffff
def roots_63:List Nat:=[xs256.getD 0 0,xs256.getD 1 0,xs256.getD 2 0,xs256.getD 3 0,xs256.getD 4 0,xs256.getD 5 0]
def goal_7_32:=0xe8
def goal_11_32:=0xe08
def goal_15_32:=0xeee8
def goal_19_32:=0xe0008
def goal_23_32:=0xee00e8
def goal_27_32:=0xe0e0e08
def goal_29_0:=0x32222220
def goal_29_32:=0x32222220
def goal_30_32:=0x54444440
def goal_31_32:=0xfeeeeee8
def goal_63_0:=0xfeeeeee8feeaeee0
namespace S_29_0
def pairsG:List (Nat × Nat):=[(1,5),(1,9),(1,17),(4,5),(8,9),(12,13),(12,28),(16,17),(20,21),(20,28),(24,25),(24,28)]
def r1sG:List Nat:=pairsG.map Prod.fst
def r2sG:List Nat:=pairsG.map Prod.snd
def mpG:Nat:=0xfff
def pool6G:List Nat:=[]
def xsM:List Nat:=roots_29.map (· &&& dom_29)
def goalM:Nat:=goal_29_0 &&& dom_29
def NN:Nat → Nat
|2=>2
|3=>11
|4=>8
|5=>1
|_=>0
def HT:Nat → Nat → Nat
|2,0=>0x83148db1045eb9c4
|3,0=>0xe8a74740865805664ce5c9db4658d5063537a6e520703c3a1ca9f09d1aa2ff7f159ce3aa1352da780a3445e4
|4,0=>0x8658056674bc402643d60cad3109826f2e4aa4b60e367e880d12eb640a23838c
|5,0=>0x86580566
|_,_=>0
def dictB:Nat → Nat → Nat
|0,0=>0xccccc0c303000000000888a2002200444400033223322ccc0ccc3000300000cc008b0302020440044000220022cccc00c10103030c000c0c333322228888000030300000000c0c33332020c0c0c0c222222220cc00cc33330000cc00cc012121212
|_,_=>0
def stPool:Nat → Nat
|0=>0x20948209499104a4104b82082525c41292c209495104a438a8129053910412904524441810457b9a12904123041591412a42441cc12904418820
|_=>0
def stOffB:Nat → Nat → Nat
|2,0=>0x19803
|3,0=>0xb9152264448790d216424839052064
|4,0=>0xaa94165ac6582af15bab25
|5,0=>0x594
|_,_=>0
def wireSAt (i:Nat):Nat:=if i < 26 then fld (dictB (i / 512) (i / 32 % 16)) 30 (i % 32) else 0
def readSt:Nat → Nat → List Nat
|0,_=>[]
|n+1,p=>wireSAt (fld (stPool (p / 128)) 5 (p % 128))::readSt n (p+1)
def SS (s j:Nat):List Nat:=let v:=fld (stOffB s (j / 64)) 11 (j % 64);readSt (v &&& 15) (v >>> 4)
def SD (s j:Nat):List (Nat × Nat × Nat):=(SS s j).map (fun w=>(w,projBit r1sG w,projBit r2sG w))
def htAt (s i:Nat):Nat:=fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h:Nat):Nat:=bsr (htAt s) h 5 0 (NN s)
def idx (s:Nat) (zs:List Nat):Nat:=idxH s (hk 0 zs)
def opPool:Nat → Nat
|_=>0
def opOffB:Nat → Nat → Nat
|_,_=>0
def readOps:Nat → Nat → List (Nat × Nat × Nat)
|0,_=>[]
|n+1,p=>let code:=fld (opPool (p / 64)) 12 (p % 64);(code &&& 3,wireSAt ((code >>> 2) &&& 31),wireSAt ((code >>> 7) &&& 31))::readOps n (p+1)
def PO (s j:Nat):List (Nat × Nat × Nat):=let v:=fld (opOffB s (j / 64)) 5 (j % 64);readOps (v &&& 15) (v >>> 4)
def pmPalB:Nat → Nat
|0=>0
|_=>0
def pmB:Nat → Nat → Nat
|_,_=>0
def PM (s j:Nat):Nat:=let k:=fld (pmB s (j / 128)) 1 (j % 128);fld (pmPalB (k / 32)) 1 (k % 32)
def mkPools (_ _:Nat):List (Nat × Nat × (Nat × List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat × Nat × Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬ RunD true dom_29 goalM s ys:=by simp [mkCut] at h
def cutRoot (_:Nat) (_:List Nat):Bool:=false
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬ RunD true dom_29 goalM v ys:=by simp [cutRoot] at h
def symsG:List (List (Nat × Nat)):=[[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8)],[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)],[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12)],[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12)],[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256 && (applyMoves ms dom_29==dom_29) && (applyMoves ms goalM==goalM))=true:=by decide +kernel
def ori (zs:List Nat):List Nat:=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_29 goalM v ys):RunD true dom_29 goalM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP true dom_29 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkPools s
private theorem z0:∀ i,0 ≤ i → i < 0 → Z 0 i=true:=by omega
private theorem z1:∀ i,0 ≤ i → i < 0 → Z 1 i=true:=by omega
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2:∀ i,0 ≤ i → i < 2 → Z 2 i=true:=span_ok (by decide +kernel:span (Z 2) 2 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3:∀ i,0 ≤ i → i < 11 → Z 3 i=true:=span_ok (by decide +kernel:span (Z 3) 11 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4:∀ i,0 ≤ i → i < 8 → Z 4 i=true:=span_ok (by decide +kernel:span (Z 4) 8 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5:∀ i,0 ≤ i → i < 1 → Z 5 i=true:=span_ok (by decide +kernel:span (Z 5) 1 0=true)
theorem checked (s:Nat) (hs:s ≤ 5):∀ i < NN s,bar true dom_29 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool true e.1 e.2.1 (s'-1) (stepOp true e.1 e.2.2 g) zs) s i=true;rw [← barP_eq];interval_cases s
  · exact z0 i (Nat.zero_le i) hi
  · exact z1 i (Nat.zero_le i) hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=scr true dom_29 goalM s pool6G xsM || cutRoot s xsM || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 3 3=true:=by decide +kernel
theorem proper_failG:∀ zs ∈ xsM.sublists,zs ≠ xsM → unorientedCov pairsG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s ≤ 5) (h:RunD true dom_29 goalM s xsM):False:=by
  have hmin:3 ≤ s:=by have hl:=run_len h;change 4 ≤ s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [scr_no pool6G h,Bool.false_or,Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pairsG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_29 roots_29 goal_29_0 6:=lower_of_search (pairs:=pairsG) (by decide +kernel) proper_failG noRunFull
end S_29_0
theorem lowS_29_0:Lower true dom_29 roots_29 goal_29_0 6:=S_29_0.noCircuit
def isoMv_29_32:List (Nat × Nat):=[]
theorem lowS_29_32:Lower true dom_29 roots_29 goal_29_32 6:=lower_iso isoMv_29_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_29_0
namespace S_7_32
def pairsG:List (Nat × Nat):=[(1,3),(1,5),(2,3),(2,6),(4,5),(4,6)]
def r1sG:List Nat:=pairsG.map Prod.fst
def r2sG:List Nat:=pairsG.map Prod.snd
def mpG:Nat:=0x3f
def pool6G:List Nat:=[]
def xsM:List Nat:=roots_7.map (· &&& dom_7)
def goalM:Nat:=goal_7_32 &&& dom_7
def NN:Nat → Nat
|2=>1
|3=>1
|_=>0
def HT:Nat → Nat → Nat
|2,0=>0xd4bda944
|3,0=>0xd4bda944
|_,_=>0
def dictB:Nat → Nat → Nat
|0,0=>0xf0ccaa
|_,_=>0
def stPool:Nat → Nat
|0=>0x924
|_=>0
def stOffB:Nat → Nat → Nat
|2,0=>3
|3,0=>0x33
|_,_=>0
def wireSAt (i:Nat):Nat:=if i < 3 then fld (dictB (i / 512) (i / 32 % 16)) 8 (i % 32) else 0
def readSt:Nat → Nat → List Nat
|0,_=>[]
|n+1,p=>wireSAt (fld (stPool (p / 128)) 2 (p % 128))::readSt n (p+1)
def SS (s j:Nat):List Nat:=let v:=fld (stOffB s (j / 64)) 7 (j % 64);readSt (v &&& 15) (v >>> 4)
def SD (s j:Nat):List (Nat × Nat × Nat):=(SS s j).map (fun w=>(w,projBit r1sG w,projBit r2sG w))
def htAt (s i:Nat):Nat:=fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h:Nat):Nat:=bsr (htAt s) h 2 0 (NN s)
def idx (s:Nat) (zs:List Nat):Nat:=idxH s (hk 0 zs)
def opPool:Nat → Nat
|_=>0
def opOffB:Nat → Nat → Nat
|_,_=>0
def readOps:Nat → Nat → List (Nat × Nat × Nat)
|0,_=>[]
|n+1,p=>let code:=fld (opPool (p / 64)) 6 (p % 64);(code &&& 3,wireSAt ((code >>> 2) &&& 3),wireSAt ((code >>> 4) &&& 3))::readOps n (p+1)
def PO (s j:Nat):List (Nat × Nat × Nat):=let v:=fld (opOffB s (j / 64)) 5 (j % 64);readOps (v &&& 15) (v >>> 4)
def pmPalB:Nat → Nat
|0=>0
|_=>0
def pmB:Nat → Nat → Nat
|_,_=>0
def PM (s j:Nat):Nat:=let k:=fld (pmB s (j / 128)) 1 (j % 128);fld (pmPalB (k / 32)) 1 (k % 32)
def mkPools (_ _:Nat):List (Nat × Nat × (Nat × List Nat)):=[]
def mkCut (_ _:Nat) (_:Nat × Nat × Nat) (_:List Nat):Bool:=false
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬ RunD true dom_7 goalM s ys:=by simp [mkCut] at h
def cutRoot (_:Nat) (_:List Nat):Bool:=false
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬ RunD true dom_7 goalM v ys:=by simp [cutRoot] at h
def symsG:List (List (Nat × Nat)):=[[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2)],[(0x2222222222222222222222222222222222222222222222222222222222222222,1)],[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)],[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,3)],[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,2),(0x2222222222222222222222222222222222222222222222222222222222222222,1)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256 && (applyMoves ms dom_7==dom_7) && (applyMoves ms goalM==goalM))=true:=by decide +kernel
def ori (zs:List Nat):List Nat:=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_7 goalM v ys):RunD true dom_7 goalM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP true dom_7 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkPools s
private theorem z0:∀ i,0 ≤ i → i < 0 → Z 0 i=true:=by omega
private theorem z1:∀ i,0 ≤ i → i < 0 → Z 1 i=true:=by omega
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2:∀ i,0 ≤ i → i < 1 → Z 2 i=true:=span_ok (by decide +kernel:span (Z 2) 1 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3:∀ i,0 ≤ i → i < 1 → Z 3 i=true:=span_ok (by decide +kernel:span (Z 3) 1 0=true)
theorem checked (s:Nat) (hs:s ≤ 3):∀ i < NN s,bar true dom_7 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool true e.1 e.2.1 (s'-1) (stepOp true e.1 e.2.2 g) zs) s i=true;rw [← barP_eq];interval_cases s
  · exact z0 i (Nat.zero_le i) hi
  · exact z1 i (Nat.zero_le i) hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=scr true dom_7 goalM s pool6G xsM || cutRoot s xsM || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 2 2=true:=by decide +kernel
theorem proper_failG:∀ zs ∈ xsM.sublists,zs ≠ xsM → unorientedCov pairsG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s ≤ 3) (h:RunD true dom_7 goalM s xsM):False:=by
  have hmin:2 ≤ s:=by have hl:=run_len h;change 3 ≤ s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [scr_no pool6G h,Bool.false_or,Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pairsG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_7 roots_7 goal_7_32 4:=lower_of_search (pairs:=pairsG) (by decide +kernel) proper_failG noRunFull
end S_7_32
theorem lowS_7_32:Lower true dom_7 roots_7 goal_7_32 4:=S_7_32.noCircuit
def isoMv_19_32:List (Nat × Nat):=[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)]
theorem lowS_19_32:Lower true dom_19 roots_19 goal_19_32 4:=lower_iso isoMv_19_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_7_32
def isoMv_30_32:List (Nat × Nat):=[(0x2222222222222222222222222222222222222222222222222222222222222222,1)]
theorem lowS_30_32:Lower true dom_30 roots_30 goal_30_32 6:=lower_iso isoMv_30_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_29_0
def isoMv_11_32:List (Nat × Nat):=[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)]
theorem lowS_11_32:Lower true dom_11 roots_11 goal_11_32 4:=lower_iso isoMv_11_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_7_32
theorem lowS_15_32:Lower true dom_15 roots_15 goal_15_32 5:=lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) [(0xf0f0,1,5)] (by decide +kernel) (by decide +kernel) lowS_11_32
def isoMv_27_32:List (Nat × Nat):=[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12)]
theorem lowS_27_32:Lower true dom_27 roots_27 goal_27_32 5:=lower_iso isoMv_27_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_15_32
def isoMv_23_32:List (Nat × Nat):=[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8)]
theorem lowS_23_32:Lower true dom_23 roots_23 goal_23_32 5:=lower_iso isoMv_23_32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_15_32
namespace S_31_32
def pairsG:List (Nat × Nat):=[(1,3),(1,5),(1,9),(1,17),(2,3),(2,6),(2,10),(2,18),(4,5),(4,6),(8,9),(8,10),(12,13),(12,14),(12,28),(16,17),(16,18),(20,21),(20,22),(20,28),(24,25),(24,26),(24,28)]
def r1sG:List Nat:=pairsG.map Prod.fst
def r2sG:List Nat:=pairsG.map Prod.snd
def mpG:Nat:=0x7fffff
def pool6G:List Nat:=[]
def xsM:List Nat:=roots_31.map (· &&& dom_31)
def goalM:Nat:=goal_31_32 &&& dom_31
def NN:Nat → Nat
|2=>7
|3=>77
|4=>153
|5=>235
|6=>70
|7=>9
|8=>1
|_=>0
def HT:Nat → Nat → Nat
|2,0=>0x53a856674fc033df3f5c7174300689a01c45d31a14d70c5d03a150a5
|3,0=>0x90d1dfab8990f69b7550d4cf6c27ed326ad4e26f687ea07466a4a2016485eb3b5f115b9559a823b5580ade9757d13d2c54ef1fcd54e018925492e55d51e88ee04fd0f70f4eb3003f46adbe744669e3ce43f88d7143f161e63e2141793e03051b3c2dc9d83a98596f36dc9f2934cc583834bb24832d88e36a2cf84f962c27310429ce880427770a5426ed54d5258e37d52530e16723bc204423466522231d07d52236d8382185747e1ed7e9c71d94767f1d1f4d5b19d0a71018859ea7169e8a92167df7c91640cb1f162e3dfa15ca8b371432d8791398d167130d49ad11d3f69911985e74105f55731036b4f80f99f16d0f122e680f08ea810f04c6610e99da4d0d26bab30c18d3fc0aef656e09f54dd609367e180709043d058262a70550edfb04e9f8c7020dde5201e7a253014ecf35009331b2
|4,0=>0x417116b14111b6ca403943e73f5779483e9d7ea43e74c82e3c3152cd3bab22263b7223f73b64c5eb3ae364283acec3433aa6da43392d25963612eb463610e05d34e563ce34df5f8b344f881e33a4ec4e33954b5a337fa951337d731c33119725330866f931b974602fece2e22e29117d2d42133f2b554e262a762288291d942f28ac9fee288e39c827e7812e25ef984c2597348f24d241e023a162b42301b65422e77f7422276a1e2202a83f21dec1e921d9df3d21bd1f10218d36b120522a481fed43491f87dcae1eeae2421e12d5871e0d96ef1d975c5c1d96002f1d913ce91c6661981c23c53c1bf44b9b1b40d4571af13ced1ac52f871aa8bce31a408d241a1de5d518ffead01808b88017981dfe174af65717273acf170094d3170044ca161826c715ce67fc1572a7d615312f4d1519cabf1477929913beb97213b9c81912a1dbc511977d28110eb67b10b55d7c1057524d0fdad2790f62f8d50f2fbc530edac97f0eb820b10e5a37fa0ded2e230da9eaf90c39d32b0c1c7d880bbf78840b0803980abb799d09c38b2009548af9093d1a6708d8015408c6b48c089a430008409c3508404deb0835b913081c44550814ddb50772805a06d064e806cd007a05ac74cf05a7da5705a4e2df052c73b2051e3347050e3e9c04a3aa0f0466f7b3045051b303fb133802dd8e9a02a367b901e0b4050117afc300778aa300652a94
|4,1=>0xb4762afdaff2ec2eac90b1389614f7c49514aad292e964ed8eb8a31989019e80818f08507f6dd25e7522687e74c145256edf4c7f6a1cce1f686c08cd656fcc035dab739f596b636c5889f44a4fc7bf944d6566ce4bd64c55474361b54572d46341e662fb
|5,0=>0x1f78c0bb1f7108561f1cfbd21ecf0f801dedd7871dc83cfa1da9ab4e1d1e9bca1c919a4c1c77b5a01c6866fd1c4e1fac1bb691161b4479a01afefac519dd335419927a8f198ce1f3190b5d3b1855f9d317f89e0017b0a43a17a8e1701792c8a71752c815172ed2cf172bdf4117273acf170044ca16b77f9b1627544f16138e7415f4f6f015ad7704157282eb149dce491492d12714878698144a2dda13d99da613b0ee6e12e256e812673055125ab8bb11ec379b11d035ac11c48365118951c4116c7f2a115af43c1123d3a61050a71010410323100289440f9e51030f9b99650f7afd400f3e81490ee631fc0eaea8060e9b53410e1ec4c70df86a1c0d7cdf9a0d6f08870cb795590c2eb2090c287cef0c19c63b0c173e4c0b0e103c0ad15a450a4954ce0a09a33009f7608009d9191309b7f91f09a7d8f70976a6d00944797a0904989008de7bf2089caaa2087b1dd708701565085a2f7e07f0828e07c0faa80733b4020726a3c3071722e2070556e006dcae4206d064e806c052ef06ac28f20698ad3f0675993406687d6d065e2909060de89705a7cb2605a1a993056afecc054408c7053466f8051c01440517f4bd042f0bce03bfdaad039aaf3f03810e8c0370aea602fb675302e31f0e02a0479c029aafff027d3ea5026521b7022e015201d6939901963a33015d58120145c5820135fc7a00fcb71300bc555a00487229
|5,1=>0xb3ebbbb79e0ec00589c585397e0e41b17d6d1c6571a1abf3710c456670d611ff6fb648e86a75fe2263b605c6638b72ac62943e5560f470056059d0125fabf0a55f25078f5c2226c25b7132d65a1964a056b9bb4053b9c923520615d751790c815155ba4150cf838b4dc7e76c4d840cc64aca59594aa1c6924a8223184a1feaf949df6f9248532aec4633d28f42973adb4187025541206af340b2036a3ee26ebd3e7cf6c63e75b9c93dd1a5683da0d34f3d4119e43d3f4bc73d0cba1c3b7560c23ada78ab3a9736fe3949d80738e89bda3846c0e237934907377b388b362c6c3635b5e6c535929ab034a30c62344e843d33ccea183349baee324af45532324c2131faa9a7314295dc30b117c63092493b30749df82f3520cf2eb642ba2e73afda2e6a8a592e176abf2da5b6192d7170af2d5758972ce69fc12c0462612bf9d69a2bde9fb52a7c26da290f041828c79243289f9d762806214e27b8c47025694e7d255673e4255288b024fe9f8024f1e17b24dcb66424ab7caf245ac8f3241448e02352f7c22311a020220ce3132203710d2197c44a210ae4e520969c35200d758c20084a331fe97d201fcff3db
|6,0=>0x95d2cc119515d9ac925b8bc48cc90b26680ad10c5f84236f5f4048c95cc01e275aa3dacd53b9c9235226a46650ad6cda4dd461924c7b514944e04f8d431deb0141fd8d203f1826db3c811b283abf15463a5bd97936ace4533471b2f2341309da33c935fc31c1c2363161aefe30b117c62f3da2442eb642ba2c5545952bf9d69a28c7924328b4b7a6289999ce2806214e2726249d25bdec562311a02022fed1a021b4f2fa1fbd27c91f7108561b0358021b017318197bee9418d417f81843313c17f89e0017f3b30d17232ed71649e54b162c983815af50bf114131721058cbbe0f837eb50f7afd400e61fd7609a0ff5b08f6698f089d02fa08088c3706c052ef05f43a9b0550d33f042f0bce02d98d73017e3b29017db7bb
|7,0=>0x569c8b902c56ab27258c480e205f4d0c1f16380d1495c9760d59fc0a09e2bbbd090d6eb4
|8,0=>0x1f16380d
|_,_=>0
def dictB:Nat → Nat → Nat
|0,0=>0xffffaa88ffccffcc00fe00fe8888888811ee11eeffffccccffeeff00fefef0f0aaaaaaaacc88cc8855ee55eef8fff8f810f010f0cccccccc5555aaaa0f0f0e0effff8888ffe0ffe0ffff0000116611660f0ff0f08f8ff8f8eeaaeeaa0033ffccff88ff881111eeeeff00ff00eeeeeeee0f0ff8f8f0f0f0f06666666600ffff00
|0,1=>0xe8e8e8e8570057003c3c3c3c1144114400220022fefe0000fcfcf8f833cc33ccf000f0f0e0e0e0e076767676aa88aa8833ee33eeffffaaaaeeeeeeccffe8ffe8aa00aa000055ffaafffff0f0f0f00000ff880f08ff0f0000f8f8f8f8f8e8f8e8f8ff888888ff88880000ff00f0f0e0e0ffffa8a8fcfcfcfceaeaeaea0000ffee
|0,2=>0xf000f088ffff884444444422222222eeeeeeeacc00cc0055665566ffeeee00fcfca8a8ffffff00ff888888ffffcc8811ff0000ff0fff00c0c0c0c056565656f0f00e0e111100000000eeeefafafafaeee0eee0f0faf0fa00fc00fc00ff000099ff8888ffaaffaaeecceecc0f0e0f0effff00f0ffffee0011cc11ccfefefefe
|0,3=>0x555544443333ccccff00ee00f0fff0f0a4a4a4a432323232ffffff88ff00000000f800f8ffa8ffa8ffeeffeeee00ee00ff00ffaa0000ffcc1100110000660066ffff0a0a0f0f0c0ceeeeeeec989898980e0e0e0eaaaa444433332222bebebebea8a8a8a8ff000f0000007676ecececec37370000fff0fff0f000f0000f000f00
|0,4=>0xffffe0e0ffc8ffc8fafac8c8ccccaaaaf0f0fff000ff00cccecececec2c2c2c255aa55aa00440044afafaeae0a0a0a0a77667766eeeeaaaacfcacfca1a1a1a1af0ff000000aa00aaffc0ffc00f0a0f0aff0eff0effccaaaaffff0f0000ff00aa111144440f0f0000cfcfcccc10101010ff0aff0a0f0c0f0cff00fff0faaafaaa
|0,5=>0xcc00cc0000aaaa0000fffe0000fcfcaafaaafaaaaa00003030707088f888f8ccccccc0fff8fff8fffffcfc0000f0f01100ff00fffafffaffee0000f0f000f0fefe0e0e55445544ee88ee88ffff88f81f1f0000eeee0000ffaaff88ffafff00ff00ff500f0f0a0aa0a0a0a0fef0fef0aaaafafaff0cff0ccccccc8800ee00ee
|0,6=>0x33330000ffff5500ff00ffeefffffafaffaaaaaafc00fc000000ff0eaaaaaaa0fcccfccc00ff00ee0000feee1e1e1e1e8f8f888811aa11aaff888f8854545454feeefeee3366336654445444ffffeeee00004444ffccccccccccfcfc00ff33cc1c1c1c1c5555555400000e0e00ff55aaff22ff22ff03ff00eeeecccc0000cccc
|0,7=>0x5454f000ff00f5f5f0f0fffffff0ff00fffc0000ffaaa0a0aaaafafaaaaaccffcccc3300ff00fffefffe3030303000fa00fabbbbaaaa3f3f0000cccc0000ffeeffaa22322232ffff332233ff22aacfcf8a8a050500000000fafa1010f0f0aaaaffaaff00aa000c0c0c0c03000300ffff00aac8c8c8c8ffffffaaffff0050
|0,8=>0xcccc8888555554545050505003030202fffffffa5555555000000f0c55005500ffccff88fcfc0c0caaffaaaaddccddcc04040404fbfafbfaffff0500ffffbbaa8888ff88ddddcccc33333232cf00cf00ff11ff00fac8fac84444f4f4cccceeeeaaaacccc33223322ffffffcc00ff00fcaaaa8888ffffcc00cfcccfccee00eeee
|0,9=>0xff00cc00afafaaaa555500000f0f0f0aefeeefeef0e0f0e000eeeeee0303000005000500fa0afa0aaafeaafeccaaccaa
|_,_=>0
def stPool:Nat → Nat
|0=>0x105c700d028dc020d028d86a0d03810260d010d0663202808620d180080802090bc5c2d038b0080d15808082a028a4080d028a00805138080802020984a0f02890082302888420701010401f0f008120d02860020f010103a0d01070361a0c8602e0d010582a0d02850080f02810260509044200f07008080d010300e0405814080a010241007010180a04018080200
|1=>0x31184020d00980be020905cbc052e970160d02888b60d01168b258010482e2d0295c08562a80808540280808290905c000501004a60d290a4080d02944a00d0280488420f0081205278482e07011389a0d0f130960d250109229021204a05010108e0d23114884302808020d0389008420105c820d029007e0d0b8f87a0f0c808080d010f0760e1d0482e0d028e4081f
|2=>0xd01404174388c0a22010101e05010110c320280808850681c0404420340a22109241a830905d040d408882e5d0698900040901404173f9f81a7d0905c200f029f0080d029ecf4793c008080d02180ee0d3b05c7a0f3a808e87301010e40d011c4e00502070166f02810dc051d008023202808da0d029b0d605011a8d20d029a0ce0f33008080501010ca0526190c60d
|3=>0x4e8482e3202860241706814805133808081c240943405012702e0d4d8482e9a010102417000340a02021c01a054c85cdc0d0288930170681480360e03404124ba581a4c0105c700d028492a94068140404498686405012481a05488482e0d02930249002a3c2417358340a22260101a8d0905d180d458482e604501404120ba2404120ba201a020b8e0e40d0f1180445
|4=>0x92b00a020905cac320f0080805110d82eab0d01404aa0b8340a02021b01a050905c200d0380808860694804040e03552020905c1a0501004be0d0285cce3d1901404044d06950020905c1aa70905d4c0d4f13024a506a902417240340a220228c641901010240d2328804040f0140412088680a025085c1a0501005409f029002417078146e120b8353c4c010105a05
|5=>0x104976a02b0340a29020c80a125d2e41a05110846c0d0280808b80681444b70b8356c05010100a8f01174b8b50681498041681458040e0b41a05148100a120b97416052e9710cb40691948040903c0a02022d004120b870000d0101038b306ac80a22022c404120ba813e0501010380f02ac02417068155e120b8340412572800a0202070401a0286154170691804ad
|6=>0xb9341a7501168680d010482ec802808384e268340a220bb1c1a0501004e246010485e200681404126301458120bb141a020905d880d61a6c241707814f8120b8348c023a2fc1a05120103832610082417068080849470340a29022101e05010109a7d012a82417068780404460c80a0260b001a02022217e050105cfcbe0781536120b81404120baf40a120b9b9780d
|7=>0x687936040b814241769ad01a052b808080d02930c87a0d1180a02490c80a7c091701a023a049a452010482e7f2181424173d0348c0222a5984020905d780d6880824170681404d03d00824174d1c81e120b980be0d3133c241706814041767034c4120bb3404120b974000547808081c6614804120bb301a05010041a07010109a05012e8d2cb2b32804040b81404c9
|8=>0x10482e7206b740a020905c1a05111442ebc6e0340a120ba981a0526048b8b406b6c0a02020483405010102e4d0699804040905c1a050105cbabc0698844da0905c0a020905db2320280824d806814444c42034c4d70b9741e750280808cc078140404168340a02008c80a7c020481a0511084ce4302808ba5c068482e106b01404120bb541a050905da856650082e5d
|9=>0x4481404120b971b80d0280808120681c04120b895c20d73008241706814241753394ac05010482e720d01404045505c1a05020482e1006808241772125c60d0280824170681480027105dc20d028082417168340a4c02049c04602808241706814444c010101a05010102488068788c02092b81ac3010482e25190340a120bae5980d0289024170d3780a020905c5a05
|10=>0x28482ef4798340a0202049e446028082417788c81a0501084241a0681536120b835de05010482e0d4080824172e0348c0501011ca0d3e80824170681404120bbb81a05010119217768340a020905c5a0d02808081c0681404120bbb01a0501010384e0681404eb0905c0a020905dd4e9068142417740340a22260101a0501324241706814f8120b9701a0501049ce5c
|11=>0x7d1588c020905dbe0d0293004127c834c446010482e05010482e69433781a1e010482e2d1901444120b8340a2c0905cd60f0280824172f8340af801048b80d029300404710680a020b9750c0d310142417370c81a05010117e0d0280808f70b8348c020905dec0d590082417798c80a020905cdc0d02848a217530340a022e9710c0d3a878045a0b835ea05010482e0d
|12=>0x905cf43206a3404120bc086405010482e0d0280a0217728340a02800482e0d0280824177f83424172e180be0d0f30c04120b8340a020905c200d028482ef4410340a0202049a00d013f824170e0340a4c7e8482e320280824ba600340a4c093894a32068140404348340a027b85d7efc1901404120b8343c05010111c0d0286008120b835f605010482ee1028082417
|13=>0x834146405010482e0d028082417628340a020b9a5961a190140404093843405010482e0d028080817348340a020905e08dc0280824176f83480020905c3a0d028082417348c81a020905dac1a19014041281834ea023a0482e0d230080874090340a4c648482e1a02bf404120b8680a025505c1a050905c20e10681404122e0343c020939c2e05010482edf44034c405
|14=>0x1681444120baf05a0d0288824170681430120b834c44601048b80d0280a1c172e8340a020205cdc0d0280824178681404120ba18e40d2300a18120b834c446260482e0d0380824172f8340a120ba09280d028082417370c81a1e02808080d8581404120b8340b0a010482e0d028082417848681a05014202e1a0280825070b8c80a02092e94c020905c000d23008242f
|15=>0x1012060d230142417220b59805010482e0d3a814041257034c40526048b80d0f11804120b8340a02091fd7c320280824df2e0348c023a0481a05010482e722181404040905c1a05010482ea02b07804120b9c81a05010103886068142417532d01a050905d4a6e0681624020905e2205260082417880340a020905c5a0d028880817068780a027b85c1a05010482f0f
|16=>0x2b32804120b8c81b17010482efc0681498120b8340acf010482e0d0288a2c120b81404040905ca60d3100a28120b8340a020204a2a0d02808241766c141a05010102e0d0290024175a0688c05013c02e0d029300412684141a05010482e05010482e252683404fe0905cba0d230082417390340a028a0482e0d230082417500c81a0501049460d0293024a5898681a05
|17=>0x20709a0d2300825200b81404120bb7c9a0d0f008241724b301a050147c2e0d0280824178f01404124e05dbe0d6501404040b8b41a050905d080d02888251d4a0680a020905ce40d0280824178e46c1a05010482e0d0280824178d0c80a7c0905c1a05010482f192181404120b8706462010482e48068149804092d01a05013242e5d0d03404128c2381a1e010102e25
|18=>0xb8c80a0202049be0d3135c24177081404120bb7c04120b9709025068482e1c3017c1a62260482e48028e804040905c640d02808247f0280824173fa181a0511008c8171901404120bc91980d028082417068082417301241a1e010482f230681499220905c1a050104a421706988c2040905c1a040905cc05f2181498120b95864020905d100d028082e5d348340a02
|19=>0x104a5417069180a02093c02e0d0288804120bca41a051100824175d0340a02648482e2d0280824176f8c81a050101024e10681404120b8340a02020482e250681444020905d7c0d02bf404120bb301a0501010381a190140412948340a020905e500d0280a4e120b8343c05930482e0d6501404172e83404120b9c5400d02808241792b300a020905c9a1a0681404c1
|20=>0xb8340a4c010482e250681498020905d7e0d028082417370348c020905c4a0d0288804120b99c1a62029302417069180a020905cbecc0d0340a020905c1a05010482e691901404120bb7c1a460280824176f8340a02020482ea0069880a4c010482e0d0280824170e0941a027f0482e0d0f1180a020905c1a620f01404120b834c446010482e0d0280824178c3941a05
|21=>0x2181404120b8343c020905c4a0d2301404120b920340d02cac04120b8340a020905cba25190340a22010482e0d0280808360905e0a0d028082417068780a020905ce40d0280a28120b8356446028082417068788c020905c1a05010482e720d0340a020905cfeb50681444020905c1a05010482ea0068780a020205df80d028082417168340a220905cac0d028880412
|22=>0x280808120b8c81a050104a3e17168348c05010482e0d0288804120b8941a05260482ef406988c2120b83424173017c1a05110082417720340ad7010482ecc0681404120b8c81a05010482e88069180a020905d2c1a0681404120baf81a05010482e71068140461020482e0d028086c120bb301a0501010241706b280a020905c1a05260082417918340a02020482e71
|23=>0x681404120b8340a02308482e0d0280824176f8343c05010482e0d0280824178e8340a020905c1a05010482e250681404040905c1a46028082417069880a020905c5a0d
|_=>0
def stOffB:Nat → Nat → Nat
|2,0=>0x12300f300c30093006300330003
|3,0=>0x111410d41094105410140fd40f940f540f140ed40e940e540e140dd40d940d540d140cd40c940c540c140bd40b940b540b140ad40a940a540a1409d409940954091408d408940854081407d407940754071406d406940654061405d405940554051404d404940454041403d403940354031402d402940254021401d401940154
|3,1=>0x1454141413d413941354131412d412941254121411d411941154
|4,0=>0x284527f527a52755270526b52665261525c52575252524d52485243523e52395234522f522a52255220521b52165211520c5207520251fd51f851f351ee51e951e451df51da51d551d051cb51c651c151bc51b751b251ad51a851a3519e51995194518f518a51855180517b51765171516c51675162515d51585153514e51495
|4,1=>0x3c453bf53ba53b553b053ab53a653a1539c53975392538d53885383537e53795374536f536a53655360535b53565351534c53475342533d53385333532e53295324531f531a53155310530b5306530152fc52f752f252ed52e852e352de52d952d452cf52ca52c552c052bb52b652b152ac52a752a2529d52985293528e52895
|4,2=>0x441543c54375432542d54285423541e54195414540f540a5405540053fb53f653f153ec53e753e253dd53d853d353ce53c95
|5,0=>0x5bd65b765b165ab65a5659f65996593658d65876581657b6575656f65696563655d65576551654c55466540653a6534652e65286522651c65175512550c6506650064fa64f464ee64e864e264dc64d664d064ca64c464be64b864b264ac64a664a0649a6494648e64886482647c64766470646a6464645e64586452644c64466
|5,1=>0x7396733672d67276721671b6715670f6709670546ff66f966f366ed66e766e166db66d566cf66c966c366bd66b766b166ab66a5669f669a5695568f66896683667d66776671666b6665665f66596653664d66476641663b6635662f66296623661d66176611660b660565ff65f965f365ed65e765e165db65d565cf65c965c36
|5,2=>0x8b568af68aa58a4689e68986892688c68866880687b5875686f68696863685d68576851684b6845683f68396833682d68276821681b6815680f6809680367fd67f767f167eb67e567df67d967d367ce57c867c267bc67b667b067aa67a4679e67986792678c67866780677a6774676f57696763675d67576751674b6745673f6
|5,3=>0x9b569af69a969a3699d69976991698b6985697f69796974596e69686962695c69566950694a6944693e69386932692c69266920691a6914690f5909690368fd68f768f168eb68e568df68d968d368cd68c768c168bb6
|6,0=>0xb565b4f7b496b436b3c7b357b2e7b286b217b1b6b147b0e6b077b007afb5af56aee7ae77ae07ad97ad27acc6ac57abf6ab87ab26aac6aa57a9e7a986a926a8c6a866a7f7a787a717a6b6a656a5e7a586a517a4a7a446a3e6a377a307a297a227a1d5a167a0f7a096a0279fc69f579ee79e779e169db69d569cf69c879c179bb6
|6,1=>0xb7b7b747b6d7b667b606b5b5
|7,0=>0xbb16bab6ba56b9f6b9a5b946b8e6b886b826
|8,0=>0xbb75
|_,_=>0
def wireSAt (i:Nat):Nat:=if i < 300 then fld (dictB (i / 512) (i / 32 % 16)) 32 (i % 32) else 0
def readSt:Nat → Nat → List Nat
|0,_=>[]
|n+1,p=>wireSAt (fld (stPool (p / 128)) 9 (p % 128))::readSt n (p+1)
def SS (s j:Nat):List Nat:=let v:=fld (stOffB s (j / 64)) 16 (j % 64);readSt (v &&& 15) (v >>> 4)
def SD (s j:Nat):List (Nat × Nat × Nat):=(SS s j).map (fun w=>(w,projBit r1sG w,projBit r2sG w))
def htAt (s i:Nat):Nat:=fld (HT s (i / 128)) 32 (i % 128)
def idxH (s h:Nat):Nat:=bsr (htAt s) h 9 0 (NN s)
def idx (s:Nat) (zs:List Nat):Nat:=idxH s (hk 0 zs)
def opPool:Nat → Nat
|0=>0x28100687b0105d0905d0691b0285d010490905d0687a010490f05d0137d0905d02848068793085d028080905d028120905d0685d0f05f01049190880105d010490905d0905d26049010490905d0104902810010490905d010130905d0280a028090280a0905c02809230480905d02812010130280a0685c0105d0905d0685e0105d028090905d0285e0285c0f05e0105d0101102a390285e01049010130905d
|1=>0x2bc1068480105d0105e0280a0905d0f05e010490105d010110905c0687b01049230480f05f010490280a069890285e010490905d0905d0f009010490105d068170104902b7d0285f0280a0105d0685e0280a02bc3068480688a0f0090f05d010490bb7d0105d0105d01049233c1068480105d0905f0105e0f05d0280a028090105d0105d190160285d010490905d0905e0905e068790905c01049068150105d
|2=>0x68480f05f0285d010490285d010120105d0280a0f05c260490d05d0f05f06815010490285f010490684a010490285f01049010100905d0905d0105d0280a068170687b010490905d0687b010490905c0280a010490280b010490905d01049028090bb7d0104901049028090280a190880105d010490285e010490285f0104906848010490285d0104906879010110f05d010100137d0285f028100104906848
|3=>0x68480105d0685f010490685c010490280a068090284b0905d0104906879010490280a0905d0105e010490137d0284b010490f05d010120905d0285f010490905c02809010490905d0f05d01049010490bb7d068170681602809028080905d010490f05f01012010490285f010120105d0285f0104930849028080905d0905d010490f00906879010490905c0105d010490905d0284b0280a010490f05d06849
|4=>0x1049068170104906878010490905e0280a01049010100905d010490f00b010490bb7d0284b230090285d010490691a0105d0f05f0104901049010120905d010490905d06989028090681501049010490105d0105d0f00b0104906816010490f05c01049010490280906817010490f05f010490285f010490684b0105d010120905d068150105d0905c0280a0280a0285d010490681502809010490105e0280a
|5=>0x28080284b010490105f0280a0105d02809028090905d230480105d0680901049010490105f0280902808068170687b010493085d028080f05d2300b0f05e0285e010490905d028080905d010100905d0905d30849028080691b0105d0905d0280b
|_=>0
def opOffB:Nat → Nat → Nat
|4,0=>0x5440000000a084c424200000000000001110790000000000000038400000006883041620000508000000000000000000009100000000000000390000000061000014400000000000000460000000000000000000000000000000000440000000000004000000
|4,1=>0x1208000000000000088800000000008440000001008000000000000000000000000000003a600000000003820000000000000000000000000000000000000001b10d080003220000000000000000000000030217100005840000000000000000000
|4,2=>0xa4c00000000000000000000000000000000000000000026300000000002510000000000000
|5,0=>0xc025f12e916c80000000001684b220002c095c4ac25512919444a024f100013840004d126080009624a100011cc000461000114488243121080008043f10000f840003d10000f047623831b88d840000001a88d040003311908c440002e31688b04000000
|5,1=>0x48980011e48d2000000116400000000011248814388000000861000000000000042880010648210000000000000408a004fa67b23d080000007820001dc4ec27513990000e427023789b84d666a10001a08ce26520000000c640000001884000611
|5,2=>0x650800192200064080000000006388000000000630b144000000620b0c4000c21608afc978600000000000000005d12e08000b710002d85684b225812b89584aa20002a44000a81538a9840000005210001462a124f927853849b14c926052e200000000012a4941
|5,3=>0x1d820000003ac40000000003a85d22e720000000000e6172138c5c240007008001be2de10003744000da30003644000d816b8b585a84d310000001a24ce3668b305962000
|6,0=>0xaa8d4caa25501a78d3869854b1a4951ca8c3442a1150440013f29e94eca7253819b14d46665312980cb8a5852a2948c9ca4a523290948063e31e18e1468a3051628a8c506245102871430a145082838c14a083022808c005fc4fc27d13e45ee4f527993c49de4ed2
|6,1=>0x2bc55c2ad8d686b05562
|7,0=>0x1661b28d906c62000b108002c23601
|_,_=>0
def readOps:Nat → Nat → List (Nat × Nat × Nat)
|0,_=>[]
|n+1,p=>let code:=fld (opPool (p / 64)) 20 (p % 64);(code &&& 3,wireSAt ((code >>> 2) &&& 511),wireSAt ((code >>> 11) &&& 511))::readOps n (p+1)
def PO (s j:Nat):List (Nat × Nat × Nat):=let v:=fld (opOffB s (j / 64)) 13 (j % 64);readOps (v &&& 15) (v >>> 4)
def pmPalB:Nat → Nat
|0=>0x302f2c2a292625242321201c19181614131211100d0c0b090806050403020100
|1=>0xa6a28c8b8a8786858381807d746b595751504e4948454341403d3c3938363432
|2=>0xfffbf3efecdfc6bfbeafadaba9
|_=>0
def pmB:Nat → Nat → Nat
|4,0=>0xc0000000180000008000040000000000000000500000008000000000000000000060402000800000000000008600040000000000001c000080408000000011a00000001000002080801800000000000100000000200001000400000004000000000000000000042000010000
|4,1=>0x20000000000c0000000000000800000040000000
|5,0=>0x100040318183800000401020000400006000e0008100000006a7c4816a0000800040b95800908028458c2a0d3870800080000400100100870e1400c0005380020978e5654084001c001060008c002c00200d4082040148100100010030c0b021c00c0804a9518340370208000
|5,1=>0x10000100000004608340003966304000e0009508540190080201022808100001bb201c080020030042100000401c800cf8a802a04007201c4000000000106c0010060087101c40a0054027027c6000c006282c0818c0e043800000501
|6,0=>0x9934a6931e7e4609828044218098643221113a5a3db2336715493a2d9315c905cc6088d0169204443a49a09562deba8c2cca57105631110a5132ef044b
|7,0=>0x418e9934c8621345
|8,0=>8
|_,_=>0
def PM (s j:Nat):Nat:=let k:=fld (pmB s (j / 128)) 7 (j % 128);fld (pmPalB (k / 32)) 8 (k % 32)
def mkPools (s i:Nat):List (Nat × Nat × (Nat × List Nat)):=
  let pm:=PM s i
  if pm==0 then [] else
    let ops:=PO s i
    (if pm.testBit 0 then [(dom_29,6,runOps true dom_29 (0,roots_29) ops)] else [])++(if pm.testBit 1 then [(dom_7,4,runOps true dom_7 (0,roots_7) ops)] else [])++(if pm.testBit 2 then [(dom_19,4,runOps true dom_19 (0,roots_19) ops)] else [])++(if pm.testBit 3 then [(dom_30,6,runOps true dom_30 (0,roots_30) ops)] else [])++(if pm.testBit 4 then [(dom_11,4,runOps true dom_11 (0,roots_11) ops)] else [])++(if pm.testBit 5 then [(dom_27,5,runOps true dom_27 (0,roots_27) ops)] else [])++(if pm.testBit 6 then [(dom_15,5,runOps true dom_15 (0,roots_15) ops)] else [])++(if pm.testBit 7 then [(dom_23,5,runOps true dom_23 (0,roots_23) ops)] else [])
def mkCut (s i:Nat) (g:Nat × Nat × Nat) (zs:List Nat):Bool:=(mkPools s i).any fun e=>checkPool true e.1 e.2.1 (s-1) (stepOp true e.1 e.2.2 g) zs
theorem mkCut_sound {s i g ys} (h:mkCut (s+1) i g ys=true):¬ RunD true dom_31 goalM s ys:=by
  unfold mkCut mkPools at h;dsimp only at h
  split at h
  · simp at h
  · rw [List.any_eq_true] at h
    obtain ⟨e,he,hchk⟩:=h
    simp only [List.mem_append,List.mem_ite_nil_right,List.mem_singleton,or_assoc] at he
    rcases he with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact cpcs (by decide +kernel) lowS_29_32 _ g hchk
    · exact cpcs (by decide +kernel) lowS_7_32 _ g hchk
    · exact cpcs (by decide +kernel) lowS_19_32 _ g hchk
    · exact cpcs (by decide +kernel) lowS_30_32 _ g hchk
    · exact cpcs (by decide +kernel) lowS_11_32 _ g hchk
    · exact cpcs (by decide +kernel) lowS_27_32 _ g hchk
    · exact cpcs (by decide +kernel) lowS_15_32 _ g hchk
    · exact cpcs (by decide +kernel) lowS_23_32 _ g hchk
def cutRoot (s:Nat) (ws:List Nat):Bool:=checkPool true dom_29 6 s (0,roots_29) ws
theorem cutRoot_sound {v ys} (h:cutRoot v ys=true):¬ RunD true dom_31 goalM v ys:=by
  unfold cutRoot at h
  exact checkRootSub_sound (by decide +kernel) lowS_29_32 h
def symsG:List (List (Nat × Nat)):=[[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8)],[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)],[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12)],[(0x2222222222222222222222222222222222222222222222222222222222222222,1)],[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0,12)],[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0,4)],[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00,8),(0x2222222222222222222222222222222222222222222222222222222222222222,1)]]
theorem symsG_ok:symsG.all (fun ms=>ms.all moveOK256 && (applyMoves ms dom_31==dom_31) && (applyMoves ms goalM==goalM))=true:=by decide +kernel
def ori (zs:List Nat):List Nat:=pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {v ys} (h:RunD true dom_31 goalM v ys):RunD true dom_31 goalM v (ori ys):=pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h
def Z (s:Nat):=barP true dom_31 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkPools s
private theorem z0:∀ i,0 ≤ i → i < 0 → Z 0 i=true:=by omega
private theorem z1:∀ i,0 ≤ i → i < 0 → Z 1 i=true:=by omega
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z2:∀ i,0 ≤ i → i < 7 → Z 2 i=true:=span_ok (by decide +kernel:span (Z 2) 7 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z3:∀ i,0 ≤ i → i < 77 → Z 3 i=true:=span_ok (by decide +kernel:span (Z 3) 77 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_0:∀ i,0 ≤ i → i < 128 → Z 4 i=true:=span_ok (by decide +kernel:span (Z 4) 128 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z4_128:∀ i,128 ≤ i → i < 153 → Z 4 i=true:=span_ok (by decide +kernel:span (Z 4) 25 128=true)
private theorem z4:∀ i,0 ≤ i → i < 153 → Z 4 i=true:=(range_split z4_0 z4_128)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_0:∀ i,0 ≤ i → i < 128 → Z 5 i=true:=span_ok (by decide +kernel:span (Z 5) 128 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z5_128:∀ i,128 ≤ i → i < 235 → Z 5 i=true:=span_ok (by decide +kernel:span (Z 5) 107 128=true)
private theorem z5:∀ i,0 ≤ i → i < 235 → Z 5 i=true:=(range_split z5_0 z5_128)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z6:∀ i,0 ≤ i → i < 70 → Z 6 i=true:=span_ok (by decide +kernel:span (Z 6) 70 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z7:∀ i,0 ≤ i → i < 9 → Z 7 i=true:=span_ok (by decide +kernel:span (Z 7) 9 0=true)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in private theorem z8:∀ i,0 ≤ i → i < 1 → Z 8 i=true:=span_ok (by decide +kernel:span (Z 8) 1 0=true)
theorem checked (s:Nat) (hs:s ≤ 8):∀ i < NN s,bar true dom_31 goalM mpG SD SS NN htAt idxH ori 0 pool6G mkCut s i=true:=by
  intro i hi;change bar _ _ _ _ _ _ _ _ _ _ _ _ (fun s' i' g zs=>(mkPools s' i').any fun e=>checkPool true e.1 e.2.1 (s'-1) (stepOp true e.1 e.2.2 g) zs) s i=true;rw [← barP_eq];interval_cases s
  · exact z0 i (Nat.zero_le i) hi
  · exact z1 i (Nat.zero_le i) hi
  · exact z2 i (Nat.zero_le i) hi
  · exact z3 i (Nat.zero_le i) hi
  · exact z4 i (Nat.zero_le i) hi
  · exact z5 i (Nat.zero_le i) hi
  · exact z6 i (Nat.zero_le i) hi
  · exact z7 i (Nat.zero_le i) hi
  · exact z8 i (Nat.zero_le i) hi
def RootG (s:Nat):Bool:=scr true dom_31 goalM s pool6G xsM || cutRoot s xsM || found SS NN idx s (ori xsM)
set_option maxRecDepth 40000 in set_option maxHeartbeats 0 in theorem rootChecked:span RootG 5 4=true:=by decide +kernel
theorem proper_failG:∀ zs ∈ xsM.sublists,zs ≠ xsM → unorientedCov pairsG zs=false:=by decide +kernel
theorem noRunFull (s:Nat) (hs:s ≤ 8) (h:RunD true dom_31 goalM s xsM):False:=by
  have hmin:4 ≤ s:=by have hl:=run_len h;change 5 ≤ s+1 at hl;omega
  have hr:=span_ok rootChecked s hmin (by omega)
  unfold RootG at hr;rw [scr_no pool6G h,Bool.false_or,Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutRoot_sound hcut h
  · rw [found,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff] at hf
    exact bar_all (pairs:=pairsG) (by decide +kernel) rfl rfl (by decide +kernel) (fun _ _=>rfl) (by decide +kernel) ori_ok mkCut_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))
theorem noCircuit:Lower true dom_31 roots_31 goal_31_32 9:=lower_of_search (pairs:=pairsG) (by decide +kernel) proper_failG noRunFull
end S_31_32
theorem lowS_31_32:Lower true dom_31 roots_31 goal_31_32 9:=S_31_32.noCircuit
def dzo_31_32:=0xffffffff00000000
def gzo_31_32_32:=0xfeeeeee800000000
theorem lowSh_31_32_32:Lower true dzo_31_32 roots_31 gzo_31_32_32 9:=lower_iso (d1:=dom_31) (roots1:=roots_31) (T1:=goal_31_32) [(dom_31,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lowS_31_32
def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem roots_63_bits : ∀ r : Fin 64, roots_63.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem dom_63_lt : ∀ r : Fin 64, dom_63.testBit r.val = true := by decide +kernel

theorem signed_to_mono6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (wit : Circuit) (hwm : Monotone2 wit) (hws : wit.size ≤ lb + 1)
    (hwe : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = f x)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hT0 : T.testBit 0 = false)
    (hncT : ¬ IsConst dom_63 T)
    (hS : Lower true dom_63 roots_63 T lb) :
    ∀ s : ℕ, HasCircuitSize 6 f s →
      ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x := by
  rintro s ⟨C, hfan, hsz, hev⟩
  by_cases hhas : ∃ g ∈ C.gates, isNotGate g = true
  · obtain ⟨g, hg, hgn⟩ := hhas
    have hsup0 : ∀ v ∈ roots_63, Avail true mask256 roots_63 v := fun v hv => Or.inr (Or.inl ⟨v, hv, rfl⟩)
    obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach true C.gates roots_63 hfan (fun h => Bool.noConfusion h) 0 roots_63 roots_63 rfl hsup0
    set out := (execN C.gates roots_63).getD C.output 0
    have hout : out &&& dom_63 = T &&& dom_63 := by
      apply Nat.eq_of_testBit_eq; intro r
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hlt : r < 64
      · rw [dom_63_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
        have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
        have h2 := congrArg (fun l => l.getD C.output false) h1
        rw [roots_63_bits ⟨r, hlt⟩] at h2
        have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false = out.testBit r := by
          simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
        rw [hgd] at h2
        exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
      · have hd : dom_63.testBit r = false := by
          apply Nat.testBit_lt_two_pow
          have h64 : dom_63 < 2 ^ 64 := by decide
          exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
        rw [hd, Bool.and_false, Bool.and_false]
    have hav_out : Avail true mask256 bank out := by
      by_cases hi : C.output < (execN C.gates roots_63).length
      · exact hsup _ (getD_mem hi)
      · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    have hd63 : dom_63 &&& mask256 = dom_63 := by decide
    have hm256 : mask256 &&& mask256 = mask256 := by decide
    have hm0 : mask256.testBit 0 = true := by decide
    have hR0 : roots_63.all (fun r => !r.testBit 0) = true := by decide
    have hout0 : out.testBit 0 = false := by
      have h0 := congrArg (fun v => v.testBit 0) hout
      have hd0 : dom_63.testBit 0 = true := dom_63_lt ⟨0, by omega⟩
      simp only [Nat.testBit_and, hd0, Bool.and_true, hT0] at h0
      exact h0
    have houtm : (out &&& mask256) &&& dom_63 = T &&& dom_63 := by
      rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
    have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by
      rcases hc with h0 | h1
      · exact Or.inl (houtm.symm.trans h0)
      · exact Or.inr (houtm.symm.trans h1))
    have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
      rcases hc with h0 | h1
      · exact Or.inl (by rw [h0]; simp)
      · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
    obtain ⟨s0, ws, hs0, _, hws_sub, hrun⟩ := reach_to_run hm256 hm0 hout0 hR0 hnc_256 hr hav_out
    have hws63 : ∀ w ∈ ws, Avail true dom_63 roots_63 w := fun w hw => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws_sub w hw)
      exact Or.inr (Or.inl ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩)
    obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach true dom_63 roots_63 0 roots_63 from rfl) hws63
    have hL := hS q next hq (avail_of_eq houtm hav_q)
    have hlt := countP_not_lt hg hgn
    have hsz' : C.gates.length ≤ s := hsz
    exact ⟨wit, hwm, le_trans hws (by omega), hwe⟩
  · refine ⟨C, ?_, hsz, hev⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨g, hg, by simp [isNotGate, h]⟩ hhas

def newGoal : Nat := 0xfeeeeee8faaae8a8
def rearranged : Nat := 0xfaaae8a8feeeeee8
theorem sliced : Lower true dom_63 roots_63 rearranged 10 := by
  exact lower_slice (dSub:=dom_31) (TSub:=goal_31_32) (rootsSub:=roots_31) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) [(0xffffffff00000000,6,38)] (by decide +kernel) (by decide +kernel) lowS_31_32
theorem paid : Lower true dom_63 roots_63 newGoal 10 := lower_iso [(0xffffffff,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) sliced

def target (x : Fin 6 → Bool) := (16909583425631979648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def eleven : Circuit := ⟨[⟨.and,[0,1]⟩,⟨.or,[6,2]⟩,⟨.and,[7,3]⟩,⟨.or,[2,5]⟩,⟨.and,[9,0]⟩,⟨.and,[8,1]⟩,⟨.or,[11,10]⟩,⟨.and,[8,5]⟩,⟨.or,[13,6]⟩,⟨.or,[4,14]⟩,⟨.and,[12,15]⟩],16⟩
theorem upper : HasCircuitSize 6 target 11 := ⟨eleven,by simp [eleven,FanInTwo],by decide +kernel,by decide +kernel⟩
theorem transfer : Lower true dom_63 roots_63 16909583425631979648 10 := by
  have lo : Lower true dom_63 roots_63 (negD dom_63 newGoal) 10 := by
    intro n bank hr hv
    apply paid n bank hr
    have v := avail_neg (d := dom_63) (by decide +kernel) hv
    exact (show negD dom_63 (negD dom_63 newGoal) = newGoal from by decide +kernel) ▸ v
  exact lower_iso [(0x5555555555555555,1),(0x3333333333333333,2),(0xf0f0f0f0f0f0f0f,4),(0xff00ff00ff00ff,8),(0xffff0000ffff,16),(0xffffffff,32),(0xff00ff00,24),(0xffff0000,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lo
theorem toMono (t : ℕ) (h : HasCircuitSize 6 target t) : ∃ C : Circuit, Monotone2 C ∧ C.size ≤ t ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  exact signed_to_mono6 target 16909583425631979648 10 eleven (by simp [eleven,Monotone2]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold IsConst; decide +kernel) transfer t h
end PEqualNP.Outside.V_meta_78743__k11_aux

namespace PEqualNP.Outside.V_meta_78743__k11_aux.Mono
private def bigNat_0 : ℕ := (Nat.lor (Nat.shiftLeft (0xffffffffffffffff : ℕ) 64) (0xffffffffffffffff : ℕ))
private def bigNat_1 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1 : ℕ) 64) (0x0 : ℕ)) 64) (0x0 : ℕ))
private def bigNat_2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xffffffffffffffff : ℕ) 64) (0xffffffffffffffff : ℕ)) 64) (0xffffffffffffffff : ℕ)) 64) (0xffffffffffffffff : ℕ))
private def bigNat_3 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc200800000220003 : ℕ) 64) (0x8401000000440007 : ℕ)) 64) (0xc00003fffe01fc03 : ℕ)) 64) (0x800007fffc03f807 : ℕ))
private def bigNat_4 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x43000218280443c : ℕ) 64) (0x860004305008878 : ℕ)) 64) (0xffc00001e003c : ℕ)) 64) (0x1ff800003c0078 : ℕ))
private def bigNat_5 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10c420c0893c0 : ℕ) 64) (0x2188418112780 : ℕ)) 64) (0x3ff0000001e003c0 : ℕ)) 64) (0x7fe0000003c00780 : ℕ))
private def bigNat_6 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x39ce739c71552800 : ℕ) 64) (0x739ce738e2aa5000 : ℕ)) 64) (0x0 : ℕ)) 64) (0x0 : ℕ))
private def bigNat_7 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xca02808410660003 : ℕ) 64) (0x9405010820cc0007 : ℕ)) 64) (0x1f07c00006600cc : ℕ)) 64) (0x3e0f80000cc0198 : ℕ))
private def bigNat_8 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x54112881800c14 : ℕ) 64) (0xa8225103001828 : ℕ)) 64) (0x7e0000007f800f00 : ℕ)) 64) (0xfc000000ff001e01 : ℕ))
private def bigNat_9 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1080264024183140 : ℕ) 64) (0x21004c8048306280 : ℕ)) 64) (0x800f801f80183031 : ℕ)) 64) (0x1f003f00306062 : ℕ))
private def bigNat_10 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x252948134a01c2a8 : ℕ) 64) (0x4a52902694038550 : ℕ)) 64) (0x3e00001c002 : ℕ)) 64) (0x7c000038004 : ℕ))

abbrev W := BitVec 256
abbrev B := BitVec 128

def zero : W := 0
def one : W := BitVec.allOnes 256
def target : W := (0 : B) ++ (-1 : B)
def negW (a : W) : W := ~~~a
def binW (isOr : Bool) (a b : W) : W := if isOr then a ||| b else a &&& b
def sepW (d : Bool) (a : W) : B :=
  if d then a.setWidth 128 ^^^ (a >>> 128).setWidth 128
  else a.setWidth 128 &&& ~~~((a >>> 128).setWidth 128)
def cutsW (d : Bool) (ws : List W) : B := ws.foldr (fun w v => sepW d w ||| v) 0
def proper (a : W) : Prop := a ≠ zero ∧ a ≠ one

section LiveAON

theorem binW_comm (d : Bool) (a b : W) : binW d a b = binW d b a := by
  cases d <;> simp [binW, BitVec.and_comm, BitVec.or_comm]

theorem target_proper : proper target := by
  unfold proper target zero one; decide +kernel

def Live : ℕ → ℕ → Finset W → Prop
  | 0, t, S => t = 0 ∧ S = {target}
  | k + 1, t, S =>
    (∃ u U a, t = u + 1 ∧ S = insert a U ∧ proper a ∧ negW a ∉ insert a U ∧
      Live k u (insert (negW a) U)) ∨
    (∃ U a b d, S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧
      binW d a b ∉ insert a (insert b U) ∧ Live k t (insert (binW d a b) U))

theorem Live.stop : Live 0 0 {target} := ⟨rfl, rfl⟩

theorem Live.unary {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
    (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)) :
    Live (k + 1) (t + 1) (insert a U) := Or.inl ⟨_, _, _, rfl, rfl, ha, hfresh, tail⟩

theorem Live.binary {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)) :
    Live (k + 1) t (insert a (insert b U)) := Or.inr ⟨_, _, _, _, rfl, ha, hb, hab, hfresh, tail⟩

theorem liveInd {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
      (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)),
      P k t (insert (negW a) U) tail → P (k + 1) (t + 1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)),
      P k t (insert (binW d a b) U) tail → P (k + 1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact stop
  | succ k ih =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveCases {P : ∀ k t S, Live k t S → Prop}
    (stop : P 0 0 {target} Live.stop)
    (unary : ∀ {k t : ℕ} {U : Finset W} {a : W} (ha : proper a)
      (hfresh : negW a ∉ insert a U) (tail : Live k t (insert (negW a) U)),
      P (k + 1) (t + 1) (insert a U) (Live.unary ha hfresh tail))
    (binary : ∀ {k t : ℕ} {U : Finset W} {a b : W} {d : Bool}
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : binW d a b ∉ insert a (insert b U)) (tail : Live k t (insert (binW d a b) U)),
      P (k + 1) t (insert a (insert b U)) (Live.binary ha hb hab hfresh tail))
    {k t S} (h : Live k t S) : P k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl⟩ := h
    exact stop
  | succ k _ =>
    rcases h with ⟨u, U, a, rfl, rfl, ha, hf, tail⟩ | ⟨U, a, b, d, rfl, ha, hb, hab, hf, tail⟩
    · exact unary ha hf tail
    · exact binary ha hb hab hf tail

theorem live_proper {k t S} (h : Live k t S) : ∀ a ∈ S, proper a := by
  induction h using liveInd with
  | stop => simpa using target_proper
  | unary ha _ _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem live_size {k t S} (h : Live k t S) : t ≤ k ∧ S.card + t ≤ k + 1 := by
  induction h using liveInd with
  | stop => simp
  | @unary k t U a _ hf _ ih =>
    have hu : negW a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega, by omega⟩
  | @binary k t U a b d _ _ _ hf _ ih =>
    have hu : binW d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega, by omega⟩

theorem sepW_bit (d : Bool) (a : W) (i : Fin 128) :
    (sepW d a).getLsbD i.val =
      if d then (a.getLsbD i.val ^^ a.getLsbD (128 + i.val))
      else (a.getLsbD i.val && !(a.getLsbD (128 + i.val))) := by
  have hi : i.val < 128 := i.isLt
  cases d <;> simp [sepW, hi, Nat.add_comm]

theorem sep_unary (t : ℕ) (a : W) (i : Fin 128)
    (h : (sepW (decide (0 < t)) (negW a)).getLsbD i.val = true) :
    (sepW true a).getLsbD i.val = true := by
  have h1 : i.val < 256 := by omega
  have h2 : 128 + i.val < 256 := by omega
  rw [sepW_bit] at h ⊢
  simp only [negW, BitVec.getLsbD_not, h1, h2, decide_true, Bool.true_and] at h
  cases ht : decide (0 < t) <;> cases hx : a.getLsbD i.val <;> cases hy : a.getLsbD (128 + i.val) <;>
    simp_all

theorem sep_binary (t d : Bool) (a b : W) (i : Fin 128)
    (h : (sepW t (binW d a b)).getLsbD i.val = true) :
    (sepW t a).getLsbD i.val = true ∨ (sepW t b).getLsbD i.val = true := by
  rw [sepW_bit] at h
  rw [sepW_bit, sepW_bit]
  cases d <;> simp only [binW, Bool.false_eq_true, ite_true, ite_false, BitVec.getLsbD_and, BitVec.getLsbD_or] at h <;>
    cases t <;> cases ax : a.getLsbD i.val <;> cases ay : a.getLsbD (128 + i.val) <;>
    cases bx : b.getLsbD i.val <;> cases byy : b.getLsbD (128 + i.val) <;> simp_all

theorem sep_weaken (t : ℕ) (a : W) (i : Fin 128)
    (h : (sepW (decide (0 < t)) a).getLsbD i.val = true) :
    (sepW true a).getLsbD i.val = true := by
  rw [sepW_bit] at h ⊢
  cases ht : decide (0 < t) <;> cases ax : a.getLsbD i.val <;> cases ay : a.getLsbD (128 + i.val) <;>
    simp_all

theorem target_sep (i : Fin 128) : (sepW false target).getLsbD i.val = true := by
  revert i; decide +kernel

theorem live_sep {k t S} (h : Live k t S) (i : Fin 128) :
    ∃ a ∈ S, (sepW (decide (0 < t)) a).getLsbD i.val = true := by
  induction h using liveInd with
  | stop =>
    exact ⟨target, by simp, target_sep i⟩
  | unary _ _ _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    simp only [Finset.mem_insert] at hx
    simp only [Nat.zero_lt_succ, decide_true]
    rcases hx with rfl | hU
    · exact ⟨_, Finset.mem_insert_self _ _, sep_unary _ _ i h⟩
    · exact ⟨x, Finset.mem_insert_of_mem hU, sep_weaken _ _ i h⟩
  | binary _ _ _ _ _ ih =>
    obtain ⟨x, hx, h⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl | hU
    · rcases sep_binary _ _ _ _ i h with h | h
      · exact ⟨_, Finset.mem_insert_self _ _, h⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h⟩
    · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU), h⟩

theorem cutsW_spec (d : Bool) (ws : List W) (i : Fin 128) :
    (cutsW d ws).getLsbD i.val = true ↔ ∃ w ∈ ws, (sepW d w).getLsbD i.val = true := by
  induction ws with
  | nil => simp [cutsW]
  | cons a rest ih =>
    change (sepW d a ||| cutsW d rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    simp

theorem live_cover {k t S} {ws : List W} (h : Live k t S) (he : ws.toFinset = S) :
    cutsW (decide (0 < t)) ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨a, ha, hsep⟩ := live_sep h ⟨j, hj⟩
  have hmem : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ ha)
  have hbit := (cutsW_spec (decide (0 < t)) ws ⟨j, hj⟩).mpr ⟨a, hmem, hsep⟩
  change (cutsW (decide (0 < t)) ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem live_cover_true {k t S} {ws : List W} (h : Live k t S) (he : ws.toFinset = S) :
    cutsW true ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨a, ha, hsep⟩ := live_sep h ⟨j, hj⟩
  have hmem : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ ha)
  have hbit := (cutsW_spec true ws ⟨j, hj⟩).mpr ⟨a, hmem, sep_weaken t a ⟨j, hj⟩ hsep⟩
  change (cutsW true ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def keepChoices1 (a : W) (r : List W) : List (List W) := [r, a :: r]

theorem recover_kept1 {ws r : List W} {a : W} {needed : Finset W}
    (hp : ws.Perm (a :: r)) (hn : ws.Nodup) (hs : ws.toFinset = insert a needed) :
    ∃ kept ∈ keepChoices1 a r, kept.Nodup ∧ kept.toFinset = needed := by
  have har := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a r.toFinset := by
    ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a := by
    intro v
    have he : v ∈ insert a r.toFinset ↔ v ∈ insert a needed := by rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons] at har
    grind
  by_cases ha : a ∈ needed
  · refine ⟨a :: r, by simp [keepChoices1], har, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices1], (List.nodup_cons.mp har).2, ?_⟩
    ext v; simp [henne]; grind

def keepChoices2 (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept2 {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices2 a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v; simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : v ∈ insert a (insert b r.toFinset) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices2], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices2], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices2], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices2], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

end LiveAON

noncomputable section Fast

def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1
def M2  : ℕ := bigNat_2

def nneg (x : ℕ) : ℕ := Nat.sub M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.sub M60 (Nat.mod (Nat.shiftRight x 128) P60))

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x 128) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

def len (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def nisGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun w t _ => List.rec (motive := fun _ => Bool)
      (Nat.beq w M60) (fun _ _ _ => false) t) ws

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

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => call next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (nsep d a) (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => call next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def nopt0 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (fun ws => nisGoal ws)
    (fun k1 ih ws =>
      Bool.rec
        (Bool.rec false (bScan false (Nat.succ k1) ih ws) (Nat.ble (len ws) (Nat.succ (Nat.succ k1))))
        true (nisGoal ws))

def noptStep (tn : ℕ) (prev : ℕ → List ℕ → Bool) : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    (fun _ => false)
    (fun k1 ih ws =>
      Bool.rec false
        (orB (uScan (decide (0 < tn)) (Nat.sub (Nat.succ k1) tn) (prev k1) ws)
             (bScan true (Nat.sub k1 tn) ih ws))
        (Bool.rec false (Nat.ble (len ws) (Nat.sub (Nat.succ k1) tn)) (Nat.ble tn k1)))

def noptT : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) nopt0 noptStep

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

def cutR (d : Bool) (l : List ℕ) : ℕ := l.foldr (fun x c => Nat.lor c (nsep d x)) 0

def baseOfU (d : Bool) (pre post : List ℕ) : ℕ := Nat.lor (cutR d pre) (ncuts d post)
def rOfU (pre post : List ℕ) : List ℕ := pre.reverse ++ post

def baseOfB (d : Bool) (pre mid post : List ℕ) : ℕ :=
  Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post)
def rOfB (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b]

abbrev USplit := List ℕ × ℕ × List ℕ
abbrev BSplit := List ℕ × ℕ × List ℕ × ℕ × List ℕ

def uSplitAux : List ℕ → List ℕ → List USplit
  | [], _ => []
  | a :: post, pre => (pre, a, post) :: uSplitAux post (a :: pre)

def innerS (pre : List ℕ) (a : ℕ) : List ℕ → List ℕ → List BSplit
  | [], _ => []
  | b :: post, mid => (pre, a, mid, b, post) :: innerS pre a post (b :: mid)

def outerS : List ℕ → List ℕ → List BSplit
  | [], _ => []
  | a :: rest, pre => innerS pre a rest [] ++ outerS rest (a :: pre)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (t : USplit) : List (List ℕ) :=
  let a := t.2.1
  let w := nneg a
  let base := baseOfU d t.1 t.2.2
  let r := rOfU t.1 t.2.2
  if isFresh w ws = true then
    (if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (nsep d w) base) M60 = true then [ins w r] else [] else []) ++
    (if Nat.ble (Nat.succ sz) maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) (nsep d a)) M60 = true then [ins w (ins a r)] else [] else [])
  else []

def kidsU (d : Bool) (maxNext : ℕ) (ws : List ℕ) : List (List ℕ) :=
  (uSplitAux ws []).flatMap (kidsUOne d maxNext (len ws) ws)

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ)
    (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws = true then
    (if Nat.ble (Nat.sub sz 1) maxNext = true then
       if Nat.beq (Nat.lor (nsep d w) base) M60 = true then [ins w r] else [] else []) ++
    ((if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 = true then [ins w (ins a r)] else [] else []) ++
    ((if Nat.ble sz maxNext = true then
       if Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 = true then [ins w (ins b r)] else [] else []) ++
     (if Nat.ble (Nat.succ sz) maxNext = true then [ins w (ins a (ins b r))] else [])))
  else []

def kidsBPair (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (t : BSplit) : List (List ℕ) :=
  (opsN t.2.1 t.2.2.2.1).flatMap
    (kidsBOne d maxNext sz ws t.2.1 t.2.2.2.1 (nsep d t.2.1) (nsep d t.2.2.2.1)
      (baseOfB d t.1 t.2.2.1 t.2.2.2.2) (rOfB t.1 t.2.2.1 t.2.2.2.2))

def kidsB (d : Bool) (maxNext : ℕ) (ws : List ℕ) : List (List ℕ) :=
  (outerS ws []).flatMap (kidsBPair d maxNext (len ws) ws)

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
    rw [e, ih]; simp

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
  unfold call; cases next c <;> rfl

theorem orB_eq (x y : Bool) : orB x y = (x || y) := by
  cases x <;> rfl

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a (nsep d a) (baseOfU d pre post) pre post =
      (kidsUOne d maxNext sz ws (pre, a, post)).any next := by
  unfold uOne kidsUOne rOfU
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec]
  cases isFresh (nneg a) ws
  · simp
  · simp only [ite_true, List.any_append]
    generalize Nat.ble sz maxNext = b1
    generalize Nat.beq (Nat.lor (nsep d (nneg a)) (baseOfU d pre post)) M60 = c1
    generalize Nat.ble (Nat.succ sz) maxNext = b2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d (nneg a)) (baseOfU d pre post)) (nsep d a)) M60 = c2
    cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> simp

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rest pre : List ℕ,
    uAux d maxNext sz next ws rest pre (cutR d pre) =
      ((uSplitAux rest pre).flatMap (kidsUOne d maxNext sz ws)).any next := by
  intro rest
  induction rest with
  | nil => intro pre; rfl
  | cons a post ih =>
    intro pre
    have e : uAux d maxNext sz next ws (a :: post) pre (cutR d pre) =
        Bool.rec (uAux d maxNext sz next ws post (a :: pre) (Nat.lor (cutR d pre) (nsep d a)))
          true (uOne d maxNext sz next ws a (nsep d a) (Nat.lor (cutR d pre) (ncuts d post)) pre post) := rfl
    have c : Nat.lor (cutR d pre) (nsep d a) = cutR d (a :: pre) := rfl
    have hb : Nat.lor (cutR d pre) (ncuts d post) = baseOfU d pre post := rfl
    rw [e, brec, c, hb, ih, uOne_eq]
    simp only [uSplitAux, List.flatMap_cons, List.any_append]
    cases (kidsUOne d maxNext sz ws (pre, a, post)).any next <;> simp

theorem uScan_eq (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    uScan d maxNext next ws = (kidsU d maxNext ws).any next := by
  have z : (0 : ℕ) = cutR d [] := rfl
  unfold uScan kidsU
  rw [z, uAux_eq]

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOfB pre mid post) w).any next := by
  unfold bOne kidsBOne rOfB
  simp only [frc_eq, revK_eq, insK_eq, call_eq, orB_eq, brec]
  cases isFresh w ws
  · simp
  · simp only [ite_true, List.any_append]
    generalize Nat.ble (Nat.sub sz 1) maxNext = b1
    generalize Nat.beq (Nat.lor (nsep d w) base) M60 = c1
    generalize Nat.ble sz maxNext = b2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 = c2
    generalize Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 = c3
    generalize Nat.ble (Nat.succ sz) maxNext = b4
    cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> cases c3 <;> cases b4 <;> simp

theorem bPair_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) :
    bPair d maxNext sz next ws a b sa sb base pre mid post =
      ((opsN a b).flatMap (kidsBOne d maxNext sz ws a b sa sb base (rOfB pre mid post))).any next := by
  unfold bPair opsN
  simp only [orB_eq, bOne_eq, List.flatMap_cons, List.flatMap_nil, List.any_append,
    List.any_nil, Bool.or_false]

def HP (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) (t : BSplit) : Bool :=
  P t.2.1 t.2.2.2.1 (nsep d t.2.1) (nsep d t.2.2.2.1) (baseOfB d t.1 t.2.2.1 t.2.2.2.2)
    t.1 t.2.2.1 t.2.2.2.2

theorem innerAux_eq (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a : ℕ) (pre : List ℕ) : ∀ rest mid : List ℕ,
    innerAux d P a (nsep d a) pre (cutR d pre) rest mid (cutR d mid) =
      (innerS pre a rest mid).any (HP d P) := by
  intro rest
  induction rest with
  | nil => intro mid; rfl
  | cons b post ih =>
    intro mid
    have e : innerAux d P a (nsep d a) pre (cutR d pre) (b :: post) mid (cutR d mid) =
        Bool.rec (innerAux d P a (nsep d a) pre (cutR d pre) post (b :: mid)
            (Nat.lor (cutR d mid) (nsep d b)))
          true (P a b (nsep d a) (nsep d b) (Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post))
            pre mid post) := rfl
    have c : Nat.lor (cutR d mid) (nsep d b) = cutR d (b :: mid) := rfl
    rw [e, brec, c, ih]
    simp only [innerS, List.any_cons, HP, baseOfB]
    cases P a b (nsep d a) (nsep d b) (Nat.lor (Nat.lor (cutR d pre) (cutR d mid)) (ncuts d post))
      pre mid post <;> simp

theorem outerAux_eq (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool) :
    ∀ ws pre : List ℕ, outerAux d P ws pre (cutR d pre) = (outerS ws pre).any (HP d P) := by
  intro ws
  induction ws with
  | nil => intro pre; rfl
  | cons a rest ih =>
    intro pre
    have e : outerAux d P (a :: rest) pre (cutR d pre) =
        Bool.rec (outerAux d P rest (a :: pre) (Nat.lor (cutR d pre) (nsep d a))) true
          (innerAux d P a (nsep d a) pre (cutR d pre) rest [] 0) := rfl
    have c : Nat.lor (cutR d pre) (nsep d a) = cutR d (a :: pre) := rfl
    have z : (0 : ℕ) = cutR d [] := rfl
    rw [e, brec, c, ih, z, innerAux_eq]
    simp only [outerS, List.any_append]
    cases (innerS pre a rest []).any (HP d P) <;> simp

theorem HP_bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    HP d (bPair d maxNext sz next ws) = fun t => (kidsBPair d maxNext sz ws t).any next := by
  funext t
  simp only [HP, bPair_eq, kidsBPair]

theorem bScan_eq (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    bScan d maxNext next ws = (kidsB d maxNext ws).any next := by
  have z : (0 : ℕ) = cutR d [] := rfl
  unfold bScan kidsB
  rw [z, outerAux_eq, HP_bPair, List.any_flatMap]

theorem noptT_zero_zero (ws : List ℕ) : noptT 0 0 ws = nisGoal ws := rfl

theorem noptT_zero_succ (k : ℕ) (ws : List ℕ) :
    noptT 0 (k + 1) ws =
      (nisGoal ws || (Nat.ble (len ws) (k + 2) && (kidsB false (k + 1) ws).any (noptT 0 k))) := by
  have e : noptT 0 (k + 1) ws =
      Bool.rec (Bool.rec false (bScan false (k + 1) (noptT 0 k) ws) (Nat.ble (len ws) (k + 2)))
        true (nisGoal ws) := rfl
  rw [e, brec, brec, bScan_eq]
  cases nisGoal ws <;> cases Nat.ble (len ws) (k + 2) <;> simp

theorem noptT_succ_succ (tn k : ℕ) (ws : List ℕ) :
    noptT (tn + 1) (k + 1) ws =
      (Nat.ble tn k && Nat.ble (len ws) (k + 1 - tn) &&
        ((kidsU (decide (0 < tn)) (k + 1 - tn) ws).any (noptT tn k) ||
         (kidsB true (k - tn) ws).any (noptT (tn + 1) k))) := by
  have e : noptT (tn + 1) (k + 1) ws =
      Bool.rec false
        (orB (uScan (decide (0 < tn)) (Nat.sub (Nat.succ k) tn) (noptT tn k) ws)
             (bScan true (Nat.sub k tn) (noptT (tn + 1) k) ws))
        (Bool.rec false (Nat.ble (len ws) (Nat.sub (Nat.succ k) tn)) (Nat.ble tn k)) := rfl
  rw [e, brec, brec, orB_eq, uScan_eq, bScan_eq]
  cases Nat.ble tn k <;> cases Nat.ble (len ws) (k + 1 - tn) <;> simp

end Fast

noncomputable section Bridge

theorem beq_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := h ▸ Nat.beq_refl a

theorem negOneP : (-1 : B).toNat = M60 := by decide +kernel
theorem oneW_toNat : one.toNat = M2 := by decide +kernel
theorem zeroW_toNat : zero.toNat = 0 := rfl

theorem nneg_toNat (w : W) : nneg w.toNat = (negW w).toNat := by
  have hM2 : M2 = 2 ^ 256 - 1 := by decide +kernel
  simp only [nneg, negW, BitVec.toNat_not, hM2]
  rfl

theorem nsep_toNat (d : Bool) (w : W) : nsep d w.toNat = (sepW d w).toNat := by
  cases d
  · simp only [nsep, nsep0, sepW, Bool.false_eq_true, ite_false, BitVec.toNat_and, BitVec.toNat_not,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rfl
  · simp only [nsep, nsep1, sepW, ite_true, BitVec.toNat_xor,
      BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    rfl

theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) :
    ncuts d (w :: ws) = Nat.lor (nsep d w) (ncuts d ws) := rfl

theorem cutsW_cons (d : Bool) (a : W) (l : List W) :
    cutsW d (a :: l) = sepW d a ||| cutsW d l := rfl

theorem ncuts_map (d : Bool) (l : List W) :
    ncuts d (l.map BitVec.toNat) = (cutsW d l).toNat := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ncuts_cons, cutsW_cons, BitVec.toNat_or, ih, nsep_toNat]
    rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = Nat.lor (ncuts d l1) (ncuts d l2) := by
  induction l1 with
  | nil =>
    have e : ncuts d ([] : List ℕ) = 0 := rfl
    rw [List.nil_append, e]
    exact (Nat.zero_or _).symm
  | cons a l ih =>
    rw [List.cons_append, ncuts_cons, ih, ncuts_cons]
    exact (Nat.or_assoc _ _ _).symm

theorem cutR_eq (d : Bool) (l : List ℕ) : cutR d l = ncuts d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : cutR d (a :: l) = Nat.lor (cutR d l) (nsep d a) := rfl
    rw [e, ih, ncuts_cons]
    exact Nat.or_comm _ _

theorem ncuts_reverse (d : Bool) (l : List ℕ) : ncuts d l.reverse = ncuts d l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e1 : ncuts d [a] = nsep d a ||| 0 := rfl
    have e2 : ncuts d (a :: l) = nsep d a ||| ncuts d l := rfl
    rw [List.reverse_cons, ncuts_append, ih, e1, e2]
    change (ncuts d l ||| (nsep d a ||| 0)) = (nsep d a ||| ncuts d l)
    rw [Nat.or_zero, Nat.or_comm]

theorem baseOfU_map (d : Bool) (xs zs : List W) :
    baseOfU d (xs.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cutsW d (xs ++ zs)).toNat := by
  rw [← ncuts_map, List.map_append, ncuts_append]
  unfold baseOfU
  rw [cutR_eq, ncuts_reverse]

theorem baseOfB_map (d : Bool) (xs ys zs : List W) :
    baseOfB d (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (cutsW d (xs ++ (ys ++ zs))).toNat := by
  rw [← ncuts_map, List.map_append, List.map_append, ncuts_append, ncuts_append]
  unfold baseOfB
  rw [cutR_eq, cutR_eq, ncuts_reverse, ncuts_reverse]
  exact Nat.or_assoc _ _ _

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : len (a :: l) = Nat.succ (len l) := rfl
    rw [e, ih]; rfl

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = true ↔ w ∈ ws := by
  induction ws with
  | nil => simp [memN]
  | cons x xs ih =>
    have e : memN w (x :: xs) = Bool.rec (memN w xs) true (Nat.beq w x) := rfl
    rw [e, brec]
    cases h : Nat.beq w x
    · simp only [Bool.false_eq_true, ite_false, ih, List.mem_cons]
      have hne : w ≠ x := by intro he; subst he; simp at h
      simp [hne]
    · simp only [ite_true, true_iff, List.mem_cons]
      exact Or.inl (Nat.eq_of_beq_eq_true h)

theorem isFresh_true {w : W} {ws : List W} (hp : proper w) (hn : w ∉ ws) :
    isFresh w.toNat (ws.map BitVec.toNat) = true := by
  have hz : Nat.beq w.toNat 0 = false := by
    cases h : Nat.beq w.toNat 0
    · rfl
    · exfalso; apply hp.1; apply BitVec.eq_of_toNat_eq; exact Nat.eq_of_beq_eq_true h
  have ho : Nat.beq w.toNat M2 = false := by
    cases h : Nat.beq w.toNat M2
    · rfl
    · exfalso; apply hp.2; apply BitVec.eq_of_toNat_eq
      rw [oneW_toNat]; exact Nat.eq_of_beq_eq_true h
  have hm : memN w.toNat (ws.map BitVec.toNat) = false := by
    cases h : memN w.toNat (ws.map BitVec.toNat)
    · rfl
    · exfalso
      obtain ⟨x, hx, he⟩ := List.mem_map.mp ((memN_eq _ _).mp h)
      have : x = w := BitVec.eq_of_toNat_eq he
      exact hn (this ▸ hx)
  simp [isFresh, hz, ho, hm]

theorem opsN_map (op : Bool) (a b : W) : (binW op a b).toNat ∈ opsN a.toNat b.toNat := by
  cases op <;> simp [binW, opsN, BitVec.toNat_and, BitVec.toNat_or]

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

theorem mem_uSplitAux (a : ℕ) (zs : List ℕ) : ∀ xs pre : List ℕ,
    (xs.reverse ++ pre, a, zs) ∈ uSplitAux (xs ++ a :: zs) pre := by
  intro xs
  induction xs with
  | nil => intro pre; simp [uSplitAux]
  | cons x xs ih =>
    intro pre
    simp only [List.cons_append, uSplitAux, List.reverse_cons, List.append_assoc]
    exact List.mem_cons_of_mem _ (ih (x :: pre))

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

theorem nisGoal_target : nisGoal [target.toNat] = true := by decide +kernel

theorem guard1 {d : Bool} {z : W} {r : List W} (h : cutsW d (z :: r) = -1) :
    Nat.beq (Nat.lor (nsep d z.toNat) (cutsW d r).toNat) M60 = true := by
  rw [cutsW_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, ← nsep_toNat, negOneP] at e
  exact beq_of_eq e

theorem guard2 {d : Bool} {z a : W} {r : List W} (h : cutsW d (z :: a :: r) = -1) :
    Nat.beq (Nat.lor (Nat.lor (nsep d z.toNat) (cutsW d r).toNat) (nsep d a.toNat)) M60 = true := by
  rw [cutsW_cons, cutsW_cons] at h
  have e := congrArg BitVec.toNat h
  rw [BitVec.toNat_or, BitVec.toNat_or, ← nsep_toNat, ← nsep_toNat, negOneP] at e
  refine beq_of_eq (Eq.trans ?_ e)
  change (nsep d z.toNat ||| (cutsW d r).toNat ||| nsep d a.toNat) =
    (nsep d z.toNat ||| (nsep d a.toNat ||| (cutsW d r).toNat))
  rw [Nat.or_assoc, Nat.or_comm (cutsW d r).toNat]

theorem uChild_exists {m tn k1 : ℕ} {ws : List W} {a : W} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hs : ws.toFinset = insert a U)
    (hfresh : negW a ∉ insert a U) (tail : Live m tn (insert (negW a) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m tn cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsU (decide (0 < tn)) (k1 + 1 - tn) (ws.map BitVec.toNat) := by
  have ha : a ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨xs, zs, hsplit⟩ := List.append_of_mem ha
  have perm : ws.Perm (a :: (xs ++ zs)) := hsplit ▸ List.perm_middle
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept1 perm hn hs
  have hznew : negW a ∉ kept := fun hu =>
    hfresh (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
  have hnd : (negW a :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : Live m tn (negW a :: kept).toFinset := by simpa [hfin] using tail
  have hsz := live_size hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hsz
  have hcut := live_cover hl2 rfl
  have hlen1 := perm.length_eq
  simp only [List.length_cons] at hlen1
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++ a.toNat :: zs.map BitVec.toNat := by
    rw [hsplit]; simp
  have ht := mem_uSplitAux a.toNat (zs.map BitVec.toNat) (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hfr : isFresh (nneg a.toNat) (ws.map BitVec.toNat) = true := by
    rw [nneg_toNat]
    exact isFresh_true (live_proper tail _ (Finset.mem_insert_self _ _))
      (fun h => hfresh (hs ▸ List.mem_toFinset.mpr h))
  have hr : rOfU (xs.map BitVec.toNat).reverse (zs.map BitVec.toNat) = (xs ++ zs).map BitVec.toNat := by
    simp [rOfU]
  have hbase := baseOfU_map (decide (0 < tn)) xs zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (negW a :: kept)) : cW.Nodup ∧ Live m tn cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp]; exact hl2
  simp only [keepChoices1, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · refine ⟨insW (negW a) (xs ++ zs), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2, ?_⟩
    rw [insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, ?_⟩
    unfold kidsUOne
    dsimp only
    rw [if_pos hfr]
    refine List.mem_append_left _ ?_
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - tn) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
    rw [if_pos hle, hr, hbase, nneg_toNat, if_pos (guard1 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW (negW a) (insW a (xs ++ zs))).Perm (negW a :: a :: (xs ++ zs)) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons _)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, ?_⟩
    unfold kidsUOne
    dsimp only
    rw [if_pos hfr]
    refine List.mem_append_right _ ?_
    have hle : Nat.ble (Nat.succ (len (ws.map BitVec.toNat))) (k1 + 1 - tn) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, nneg_toNat, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl

theorem bChild_of_split {m t k1 : ℕ} {ws xs ys zs : List W} {a b : W} {op : Bool} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hsplit : ws = xs ++ a :: (ys ++ b :: zs))
    (hs : ws.toFinset = insert a (insert b U))
    (hfresh : binW op a b ∉ insert a (insert b U)) (tail : Live m t (insert (binW op a b) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m t cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsB (decide (0 < t)) (k1 + 1 - t) (ws.map BitVec.toNat) := by
  have p1 : (xs ++ a :: (ys ++ b :: zs)).Perm (a :: (xs ++ (ys ++ b :: zs))) := List.perm_middle
  have p2 : (xs ++ (ys ++ b :: zs)).Perm (b :: (xs ++ (ys ++ zs))) := by
    rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_middle
  have perm : ws.Perm (a :: b :: (xs ++ (ys ++ zs))) := hsplit ▸ p1.trans (p2.cons a)
  obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept2 perm hn hs
  let z := binW op a b
  have hznew : z ∉ kept := fun hu =>
    hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu)))
  have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
  have hl2 : Live m t (z :: kept).toFinset := by simpa [z, hfin] using tail
  have hsz := live_size hl2
  rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hsz
  have hcut := live_cover hl2 rfl
  have hlen2 := perm.length_eq
  simp only [List.length_cons] at hlen2
  have hmap : ws.map BitVec.toNat = xs.map BitVec.toNat ++
      a.toNat :: (ys.map BitVec.toNat ++ b.toNat :: zs.map BitVec.toNat) := by
    rw [hsplit]; simp
  have ht := mem_outerS a.toNat b.toNat (ys.map BitVec.toNat) (zs.map BitVec.toNat)
    (xs.map BitVec.toNat) []
  rw [List.append_nil, ← hmap] at ht
  have hzN : z.toNat ∈ opsN a.toNat b.toNat := opsN_map op a b
  have hfr : isFresh z.toNat (ws.map BitVec.toNat) = true :=
    isFresh_true (live_proper tail _ (Finset.mem_insert_self _ _))
      (fun h => hfresh (hs ▸ List.mem_toFinset.mpr h))
  have hr : rOfB (xs.map BitVec.toNat).reverse (ys.map BitVec.toNat).reverse (zs.map BitVec.toNat) =
      (xs ++ (ys ++ zs)).map BitVec.toNat := by simp [rOfB]
  have hbase := baseOfB_map (decide (0 < t)) xs ys zs
  have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
  have live_of (cW : List W) (hp : cW.Perm (z :: kept)) : cW.Nodup ∧ Live m t cW.toFinset := by
    refine ⟨hp.nodup_iff.mpr hnd, ?_⟩
    rw [List.toFinset_eq_of_perm _ _ hp]; exact hl2
  simp only [keepChoices2, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · refine ⟨insW z (xs ++ (ys ++ zs)), (live_of _ (insW_perm _ _)).1, (live_of _ (insW_perm _ _)).2, ?_⟩
    rw [insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_left _ ?_
    have hle : Nat.ble (Nat.sub (len (ws.map BitVec.toNat)) 1) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; change ws.length - 1 ≤ k1 + 1 - t; omega
    rw [if_pos hle, hr, hbase, if_pos (guard1 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW a (xs ++ (ys ++ zs)))).Perm (z :: a :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_left _ ?_)
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW b (xs ++ (ys ++ zs)))).Perm (z :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans ((insW_perm _ _).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
    have hle : Nat.ble (len (ws.map BitVec.toNat)) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr, hbase, if_pos (guard2 hcut)]
    exact List.mem_singleton.mpr rfl
  · have hp : (insW z (insW a (insW b (xs ++ (ys ++ zs))))).Perm
        (z :: a :: b :: (xs ++ (ys ++ zs))) :=
      (insW_perm _ _).trans (((insW_perm _ _).trans ((insW_perm _ _).cons a)).cons z)
    refine ⟨_, (live_of _ hp).1, (live_of _ hp).2, ?_⟩
    rw [insW_map, insW_map, insW_map]
    refine List.mem_flatMap.mpr ⟨_, ht, List.mem_flatMap.mpr ⟨z.toNat, hzN, ?_⟩⟩
    unfold kidsBOne
    rw [if_pos hfr]
    refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
    have hle : Nat.ble (Nat.succ (len (ws.map BitVec.toNat))) (k1 + 1 - t) = true := by
      rw [hlenN]; apply Nat.ble_eq_true_of_le; simp only [List.length_cons] at hsz; omega
    rw [if_pos hle, hr]
    exact List.mem_singleton.mpr rfl

theorem bChild_exists {m t k1 : ℕ} {ws : List W} {a b : W} {op : Bool} {U : Finset W}
    (hm : m ≤ k1) (hn : ws.Nodup) (hab : a ≠ b) (hs : ws.toFinset = insert a (insert b U))
    (hfresh : binW op a b ∉ insert a (insert b U)) (tail : Live m t (insert (binW op a b) U)) :
    ∃ cW : List W, cW.Nodup ∧ Live m t cW.toFinset ∧
      cW.map BitVec.toNat ∈ kidsB (decide (0 < t)) (k1 + 1 - t) (ws.map BitVec.toNat) := by
  have ha : a ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self _ _)
  have hb : b ∈ ws := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  rcases split_two ha hb hab with ⟨xs, ys, zs, e⟩ | ⟨xs, ys, zs, e⟩
  · exact bChild_of_split hm hn e hs hfresh tail
  · exact bChild_of_split (a := b) (b := a) (U := U) hm hn e (by rw [hs, Finset.insert_comm])
      (by rwa [binW_comm op b a, Finset.insert_comm])
      (by rwa [binW_comm op b a])

theorem noptT_complete : ∀ (k : ℕ) (m t : ℕ) (S : Finset W) (ws : List W),
    m ≤ k → ws.Nodup → ws.toFinset = S → Live m t S → noptT t k (ws.map BitVec.toNat) = true := by
  intro k
  induction k with
  | zero =>
    intro m t S ws hm hn hs hl
    have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨rfl, hS⟩ := hl
    rw [singleton_list hn (hs.trans hS)]
    exact nisGoal_target
  | succ k ih =>
    intro m t S ws hm hn hs hl
    have hsz := live_size hl
    rw [← hs, List.toFinset_card_of_nodup hn] at hsz
    have hlenN : len (ws.map BitVec.toNat) = ws.length := by rw [len_eq, List.length_map]
    induction hl using liveCases with
    | stop =>
      rw [noptT_zero_succ, singleton_list hn hs]
      simp [nisGoal_target]
    | @unary m' tn U a _ hf tail =>
      rw [noptT_succ_succ]
      have htk : Nat.ble tn k = true := Nat.ble_eq_true_of_le (by omega)
      have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 1 - tn) = true := by
        rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
      obtain ⟨cW, hcn, hcl, hmem⟩ := uChild_exists (by omega : m' ≤ k) hn hs hf tail
      have hrec := ih m' tn cW.toFinset cW (by omega) hcn rfl hcl
      simp only [htk, hlk, Bool.true_and, Bool.or_eq_true]
      exact Or.inl (List.any_eq_true.mpr ⟨_, hmem, hrec⟩)
    | @binary m' t U a b op _ _ hab hf tail =>
      obtain ⟨cW, hcn, hcl, hmem⟩ := bChild_exists (by omega : m' ≤ k) hn hab hs hf tail
      have hrec := ih m' t cW.toFinset cW (by omega) hcn rfl hcl
      cases t with
      | zero =>
        rw [noptT_zero_succ]
        have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 2) = true := by
          rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
        rw [hlk, Bool.true_and, Bool.or_eq_true]
        exact Or.inr (List.any_eq_true.mpr ⟨_, by simpa using hmem, hrec⟩)
      | succ tn =>
        rw [noptT_succ_succ]
        have htk : Nat.ble tn k = true := Nat.ble_eq_true_of_le (by omega)
        have hlk : Nat.ble (len (ws.map BitVec.toNat)) (k + 1 - tn) = true := by
          rw [hlenN]; apply Nat.ble_eq_true_of_le; omega
        simp only [htk, hlk, Bool.true_and, Bool.or_eq_true]
        refine Or.inr (List.any_eq_true.mpr ⟨_, ?_, hrec⟩)
        have : k + 1 - (tn + 1) = k - tn := by omega
        simpa [this] using hmem

def pickBitsN : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: l, m => if m % 2 = 1 then a :: pickBitsN l (m / 2) else pickBitsN l (m / 2)

def pickBitsW : List W → ℕ → List W
  | [], _ => []
  | a :: l, m => if m % 2 = 1 then a :: pickBitsW l (m / 2) else pickBitsW l (m / 2)

theorem pickBitsW_map (l : List W) (m : ℕ) :
    (pickBitsW l m).map BitVec.toNat = pickBitsN (l.map BitVec.toNat) m := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih =>
    simp only [pickBitsW, pickBitsN, List.map_cons]
    split_ifs <;> simp [ih]

theorem filter_eq_pickBitsW (p : W → Bool) (l : List W) :
    ∃ m < 2 ^ l.length, l.filter p = pickBitsW l m := by
  induction l with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons a l ih =>
    obtain ⟨m, hm, heq⟩ := ih
    cases hp : p a
    · refine ⟨2 * m, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBitsW, heq]
    · refine ⟨2 * m + 1, by simp [Nat.pow_succ]; omega, ?_⟩
      simp [List.filter_cons, hp, pickBitsW, heq, Nat.mul_add_div]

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
    rw [e, ih, frc_eq, insK_eq]; rfl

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

def rootsA (k t : ℕ) (insN : List ℕ) : List (List ℕ) :=
  ((List.range 64).map (pickBitsN insN)).filter
    (fun ws => Nat.ble ws.length (k + 1 - t) && Nat.beq (ncuts (decide (0 < t)) ws) M60)

def kidsA (k1 t : ℕ) (ws : List ℕ) : List (Bool × List ℕ) :=
  (if 0 < t then (kidsU (decide (0 < t - 1)) (k1 + 1 - (t - 1)) ws).map (fun c => (true, c)) else []) ++
  (kidsB (decide (0 < t)) (k1 + 1 - t) ws).map (fun c => (false, c))

def allKidsA (k1 t : ℕ) (insN : List ℕ) : List (Bool × List ℕ) :=
  (rootsA (k1 + 1) t insN).flatMap (fun ws => kidsA k1 t (isort ws))

def deadA (k1 t : ℕ) (p : Bool × List ℕ) : Bool :=
  sortK p.2 (fun c2 => Bool.rec true false (Bool.rec (noptT t k1 c2) (noptT (t - 1) k1 c2) p.1))

theorem deadA_eq (k1 t : ℕ) (isU : Bool) (c : List ℕ) :
    deadA k1 t (isU, c) = !(if isU then noptT (t - 1) k1 (isort c) else noptT t k1 (isort c)) := by
  unfold deadA
  rw [sortK_eq, brec, brec]
  cases isU
  · cases noptT t k1 (isort c) <;> rfl
  · cases noptT (t - 1) k1 (isort c) <;> rfl

theorem all_chunk {α : Type} (p : α → Bool) (l : List α) (i n : ℕ)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop (i + n)).all p = true) :
    (l.drop i).all p = true := by
  have e : (l.drop i).take n ++ l.drop (i + n) = l.drop i := by
    rw [← List.drop_drop]; exact List.take_append_drop n (l.drop i)
  rw [← e, List.all_append, h1, h2]; rfl

theorem all_first {α : Type} (p : α → Bool) (l : List α) (n : ℕ)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  have e : l.take n ++ l.drop n = l := List.take_append_drop n l
  rw [← e, List.all_append, h1, h2]; rfl

theorem all_next {α : Type} (p : α → Bool) (l : List α) (i n j : ℕ) (hj : i + n = j)
    (h1 : ((l.drop i).take n).all p = true) (h2 : (l.drop j).all p = true) :
    (l.drop i).all p = true := by
  subst hj; exact all_chunk p l i n h1 h2

end Bridge

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bit (k : Fin 256) (z : W) : Bool := z[k.val]

def gv (w : List W) (g : Gate) : W :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (binW false) one
  | .or => xs.foldr (binW true) zero
  | .not => negW (xs.headD zero)
  | _ => zero

def execute (gs : List Gate) (w : List W) : List W :=
  gs.foldl (fun l g => l ++ [gv l g]) w

def represented (w : List W) (v : W) : Prop := v ∈ w ∨ ¬proper v

theorem get_rep (w : List W) (i : ℕ) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr (fun h => h.1 rfl)
  | some a => exact Or.inl (List.mem_of_getElem? h)

theorem or_one (x : W) : x ||| one = one := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [BitVec.getElem_or, one, BitVec.getElem_allOnes, Bool.or_true]

theorem binW_laws (a : W) :
    binW false a one = a ∧ binW true a zero = a ∧
    binW false a zero = zero ∧ binW true a one = one ∧
    binW false a a = a ∧ binW true a a = a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BitVec.and_allOnes
  · exact BitVec.or_zero
  · exact BitVec.and_zero
  · exact or_one a
  · exact BitVec.and_self
  · exact BitVec.or_self

theorem negW_laws : negW zero = one ∧ negW one = zero := by
  constructor
  · apply BitVec.eq_of_getElem_eq; intro i hi; simp [negW, zero, one]
  · apply BitVec.eq_of_getElem_eq; intro i hi; simp [negW, zero, one]

theorem operand_cases {w : List W} {a : W} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def isNot (op : GateOp) : Bool := match op with | .not => true | _ => false

def witness (allow : Bool) (w : List W) (z : W) : Prop :=
  (allow = true ∧ ∃ a ∈ w, proper a ∧ z = negW a) ∨
  (∃ d a b, a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = binW d a b)

theorem bin_rep {w a b} (d : Bool) (ha : represented w a) (hb : represented w b) :
    represented w (binW d a b) ∨ witness false w (binW d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a0, az, ao, aa, aa'⟩ := binW_laws a
  obtain ⟨b1, b0, bz, bo, bb, bb'⟩ := binW_laws b
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · rw [binW_comm]; cases d <;> simp_all
  · rw [binW_comm]; cases d <;> simp_all
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · cases d <;> simp_all
  · cases d <;> simp_all
  by_cases he : a = b
  · subst b; cases d <;> simp_all
  exact Or.inr (Or.inr ⟨d, a, b, ham, hbm, hap, hbp, he, rfl⟩)

theorem gate_rep (w : List W) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witness (isNot g.op) w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  have nx (a : W) (ha : represented w a) : represented w (negW a) ∨ witness true w (negW a) := by
    rcases operand_cases ha with rfl | rfl | ⟨hm, hp⟩
    · exact Or.inl (negW_laws.1 ▸ ro)
    · exact Or.inl (negW_laws.2 ▸ rz)
    · exact Or.inr (Or.inl ⟨rfl, a, hm, hp, rfl⟩)
  cases l with
  | nil =>
    rcases ho with rfl | rfl | rfl
    · exact Or.inl ro
    · exact Or.inl rz
    · exact nx _ rz
  | cons i l =>
    cases l with
    | nil =>
      rcases ho with rfl | rfl | rfl
      · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (binW_laws _).1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          (binW_laws _).2.1] using Or.inl (b := witness false w (w.getD i zero)) (get_rep w i)
      · exact nx _ (get_rep w i)
    | cons j l =>
      cases l with
      | cons _ _ => simp at hl
      | nil =>
        rcases ho with rfl | rfl | rfl
        · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (binW_laws _).1] using bin_rep false (get_rep w i) (get_rep w j)
        · simpa only [gv, isNot, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
            (binW_laws _).2.1] using bin_rep true (get_rep w i) (get_rep w j)
        · exact nx _ (get_rep w i)

theorem pull_gate {flag : Bool} {w : List W} {z : W} {k t S} (h : Live k t S)
    (hz : represented w z ∨ witness flag w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' t' S', k' ≤ k + 1 ∧ t' ≤ t + flag.toNat ∧ Live k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | (⟨flagOn, a, ha, hp', eq⟩ | ⟨d, a, b, ha, hb, pa, pb, hab, eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (negW a)
        have ht : Live k t (insert (negW a) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : negW a ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, by simp [flagOn], Live.unary hp' hf ht,
          by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binW d a b)
        have ht : Live k t (insert (binW d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binW d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, _, Nat.le_refl _, by omega, Live.binary pa pb hab hf ht,
          by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, t, S, by omega, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extract (gs : List Gate) (w : List W)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hout : target ∈ execute gs w) :
    ∃ k t S, k ≤ gs.length ∧ t ≤ gs.countP (fun g => isNot g.op) ∧ Live k t S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, {target}, by simp, by simp, Live.stop, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, hcount, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha])) hout
    obtain ⟨l, u, T, hl, hcnt, hu, hT⟩ := pull_gate ht (gate_rep w g (legal g (by simp))) hs
    refine ⟨l, u, T, by simp; omega, ?_, hu, hT⟩
    cases hf : isNot g.op <;> simp [List.countP_cons, hf] at hcnt ⊢ <;> omega

theorem bit_zero (k : Fin 256) : bit k zero = false := by
  change (0#256)[k.val] = false; simp
theorem bit_one (k : Fin 256) : bit k one = true := by
  change (BitVec.allOnes 256)[k.val] = true; rw [BitVec.getElem_allOnes]
theorem bit_negW (k : Fin 256) (a : W) : bit k (negW a) = !(bit k a) := by
  simp [bit, negW]
theorem bit_binW (k : Fin 256) (d : Bool) (a b : W) :
    bit k (binW d a b) = if d then bit k a || bit k b else bit k a && bit k b := by
  cases d <;> simp [bit, binW]

theorem b_read (k : Fin 256) (w : List W) (j : ℕ) :
    (w.map (bit k)).getD j false = bit k (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero k).symm
  | some _ => rfl

theorem run_bit (k : Fin 256) (g : Gate) (w : List W)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit k (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit k)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one k
    | cons a l ih =>
      change bit k (binW false _ _) = (_ && _)
      rw [bit_binW]; exact congrArg (fun x => bit k (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero k
    | cons a l ih =>
      change bit k (binW true _ _) = (_ || _)
      rw [bit_binW]; exact congrArg (fun x => bit k (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit k (negW zero) = !false
      rw [bit_negW, bit_zero]
    | cons _ _ => exact bit_negW k _

theorem execute_bits (gs : List Gate) (k : Fin 256) (w : List W)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit k) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
      (w.map (bit k)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit k g w (hg g (by simp))]

def inputs : List W := [(BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0x47a3d1e8f47a3d1e) : ℕ) <<< 64 ||| 0x8f47a3d1e8f47a3d) : ℕ) <<< 64 ||| 0x3ffff007ffffffff) : ℕ) <<< 64 ||| 0x803ffff007ffffff) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0x98cc6633198cc663) : ℕ) <<< 64 ||| 0x3198cc6633198cc6) : ℕ) <<< 64 ||| 0xc01ffff803ffff00) : ℕ) <<< 64 ||| 0x7fc01ffff803ffff) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0xea753a9d4ea753a9) : ℕ) <<< 64 ||| 0xd4ea753a9d4ea753) : ℕ) <<< 64 ||| 0xffe00ffffc01ff00) : ℕ) <<< 64 ||| 0x7fffe00ffffc01ff) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0xf57abd5eaf57abd5) : ℕ) <<< 64 ||| 0xeaf57abd5eaf57ab) : ℕ) <<< 64 ||| 0xffe00ff803fe0000) : ℕ) <<< 64 ||| 0x7fffe00ff803fe00) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0x399cce673399cce6) : ℕ) <<< 64 ||| 0x73399cce673399cc) : ℕ) <<< 64 ||| 0xffffc0000ff) : ℕ) <<< 64 ||| 0x8000000ffffc0000) : ℕ)), (BitVec.ofNat 256 (((((((((0 : ℕ) <<< 64 ||| 0x3e1f0f87c3e1f0f8) : ℕ) <<< 64 ||| 0x7c3e1f0f87c3e1f0) : ℕ) <<< 64 ||| 0xfffff000000000ff) : ℕ) <<< 64 ||| 0xfffffff000000000) : ℕ))]
def edgeTest (x : Fin 6 → Bool) := Nat.testBit 16909583425631979648 (PEqualNP.MetaComplexity.tableIndex x)
def codes : List Nat := [7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 21, 21, 21, 21, 21, 21, 21, 21, 21, 30, 30, 30, 30, 30, 30, 30, 30, 30, 35, 35, 35, 35, 35, 35, 35, 35, 35, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 49, 49, 49, 49, 49, 49, 49, 49, 49, 7, 7, 7, 7, 7, 7, 7, 7, 7, 11, 11, 11, 11, 11, 11, 11, 11, 11, 21, 21, 21, 21, 21, 21, 21, 21, 21, 30, 30, 30, 30, 30, 30, 30, 30, 30, 35, 35, 35, 35, 35, 35, 35, 35, 35, 45, 45, 45, 45, 45, 45, 45, 45, 45, 46, 46, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14, 19, 25, 37, 41, 54, 58, 60, 13, 14]
def sample (k : Fin 256) (i : Fin 6) : Bool := (codes.getD k.val 0).testBit i.val
theorem inputs_nodup : inputs.Nodup := by decide +kernel

theorem inputs_len : inputs.length = 6 := rfl

set_option maxRecDepth 32000 in
theorem sample_inputs : ∀ k : Fin 256,
    inputs.map (bit k) = List.ofFn (sample k) := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem sample_target : ∀ k : Fin 256, edgeTest (sample k) = bit k target := by
  decide +kernel

theorem circuit_target (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = edgeTest x) :
    target ∈ execute C.gates inputs := by
  let w := execute C.gates inputs
  have project (k : Fin 256) : bit k (w.getD C.output zero) = bit k target := by
    rw [← b_read]
    change ((execute C.gates inputs).map (bit k)).getD C.output false = _
    rw [execute_bits _ _ _ (fun g hg => (h g hg).1), sample_inputs k]
    exact (hrep (sample k)).trans (sample_target k)
  have et : w.getD C.output zero = target := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    exact project ⟨i, hi⟩
  have rep := get_rep w C.output
  rw [et] at rep
  exact rep.resolve_right (fun hn => hn target_proper)

theorem refuteA_t (k1 t : ℕ)
    (h0 : t = 0 → (rootsA (k1 + 1) 0 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true)
    (hk : (allKidsA k1 t (inputs.map BitVec.toNat)).all (deadA k1 t) = true)
    (m : ℕ) (hm : m ≤ k1 + 1) (S : Finset W) (hl : Live m t S) (hsub : ∀ a ∈ S, a ∈ inputs) :
    False := by
  classical
  let v := inputs.filter (fun a => decide (a ∈ S))
  have hv_nd : v.Nodup := inputs_nodup.filter _
  have hv_eq : v.toFinset = S := by
    ext a
    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  obtain ⟨idx, hidx, hvm⟩ := filter_eq_pickBitsW (fun a => decide (a ∈ S)) inputs
  have hidx_lt : idx < 64 := by simpa [inputs_len] using hidx
  have hsz := live_size hl
  rw [← hv_eq, List.toFinset_card_of_nodup hv_nd] at hsz
  have hcov := live_cover hl hv_eq
  have hroot : v.map BitVec.toNat ∈ rootsA (k1 + 1) t (inputs.map BitVec.toNat) := by
    unfold rootsA
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩, ?_⟩
    · rw [← pickBitsW_map, ← hvm]
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply Nat.ble_eq_true_of_le
        rw [List.length_map]; omega
      · rw [ncuts_map, hcov, negOneP]
        exact Nat.beq_refl _
  let vs := isortW v
  have hvp : vs.Perm v := isortW_perm v
  have hvs_nd : vs.Nodup := hvp.nodup_iff.mpr hv_nd
  have hvs_eq : vs.toFinset = S := (List.toFinset_eq_of_perm _ _ hvp).trans hv_eq
  have hvs_map : vs.map BitVec.toNat = isort (v.map BitVec.toNat) := isortW_map v
  induction hl using liveCases with
  | stop =>
    have h1 := List.all_eq_true.mp (h0 rfl) _ hroot
    have hv_sing : v = [target] := singleton_list hv_nd hv_eq
    rw [hv_sing] at h1
    simp only [List.map_cons, List.map_nil, nisGoal_target] at h1
    exact absurd h1 (by decide)
  | @unary m' tn U a _ hf tail =>
    obtain ⟨cW, hcn, hcl, hmem⟩ := uChild_exists (by omega : m' ≤ k1) hvs_nd hvs_eq hf tail
    have hmem_a : (true, cW.map BitVec.toNat) ∈ kidsA k1 (tn + 1) (isort (v.map BitVec.toNat)) := by
      unfold kidsA
      refine List.mem_append_left _ ?_
      rw [if_pos (Nat.zero_lt_succ tn)]
      refine List.mem_map.mpr ⟨cW.map BitVec.toNat, ?_, rfl⟩
      simpa [hvs_map] using hmem
    have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem_a⟩)
    have hcp := isortW_perm cW
    have hce : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hcp
    have run := noptT_complete k1 m' tn cW.toFinset (isortW cW) (by omega) (hcp.nodup_iff.mpr hcn) hce hcl
    rw [isortW_map] at run
    rw [deadA_eq] at hd
    simp [run] at hd
  | @binary m' t U a b op _ _ hab hf tail =>
    obtain ⟨cW, hcn, hcl, hmem⟩ := bChild_exists (by omega : m' ≤ k1) hvs_nd hab hvs_eq hf tail
    have hmem_a : (false, cW.map BitVec.toNat) ∈ kidsA k1 t (isort (v.map BitVec.toNat)) := by
      unfold kidsA
      refine List.mem_append_right _ ?_
      refine List.mem_map.mpr ⟨cW.map BitVec.toNat, ?_, rfl⟩
      simpa [hvs_map] using hmem
    have hd := List.all_eq_true.mp hk _ (List.mem_flatMap.mpr ⟨_, hroot, hmem_a⟩)
    have hcp := isortW_perm cW
    have hce : (isortW cW).toFinset = cW.toFinset := List.toFinset_eq_of_perm _ _ hcp
    have run := noptT_complete k1 m' t cW.toFinset (isortW cW) (by omega) (hcp.nodup_iff.mpr hcn) hce hcl
    rw [isortW_map] at run
    rw [deadA_eq] at hd
    simp [run] at hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem roots_ok : (rootsA 10 0 (inputs.map BitVec.toNat)).all (fun ws => !nisGoal ws) = true := by decide +kernel

end PEqualNP.Outside.V_meta_78743__k11_aux.Mono

namespace PEqualNP.Outside.V_meta_78743__k11_aux.Mono

def possible (k : ℕ) (xs : List ℕ) : Prop :=
  ∃ (m : ℕ) (w : List W), m ≤ k ∧ w.Nodup ∧ w.map BitVec.toNat = xs ∧ Live m 0 w.toFinset

def childrenOf (k : ℕ) (xs : List ℕ) := (kidsB false (k+1) xs).map isort

theorem nextPossible {k : ℕ} {xs : List ℕ} (hp : possible (k+1) xs) :
    nisGoal xs = true ∨ ∃ y ∈ childrenOf k xs, possible k y := by
  obtain ⟨m,w,hm,hn,rfl,hl⟩ := hp
  cases m with
  | zero =>
    obtain ⟨_,hs⟩ := hl
    rw [singleton_list hn hs]
    exact Or.inl nisGoal_target
  | succ m =>
    rcases hl with ⟨t,U,a,ht,_⟩ | ⟨U,a,b,op,he,_,_,hab,hf,tail⟩
    · omega
    · obtain ⟨v,vn,vl,vm⟩ := bChild_exists (by omega : m ≤ k) hn hab he hf tail
      have pp := isortW_perm v
      refine Or.inr ⟨isort (v.map BitVec.toNat), List.mem_map.mpr ⟨_,vm,rfl⟩, m,isortW v,by omega,pp.nodup_iff.mpr vn,isortW_map _,?_⟩
      rwa [List.toFinset_eq_of_perm _ _ pp]

theorem deadOf {k : ℕ} {xs : List ℕ} (hn : noptT 0 k xs = false) : ¬ possible k xs := by
  rintro ⟨m,v,hm,hv,rfl,hl⟩
  have yes := noptT_complete k m 0 v.toFinset v hm hv rfl hl
  simp [hn] at yes

theorem nodeDead {k : ℕ} {xs : List ℕ} (hn : nisGoal xs = false)
    (hs : ∀ y ∈ childrenOf k xs, ¬ possible k y) : ¬ possible (k+1) xs := by
  intro hp
  rcases nextPossible hp with h | ⟨y,hm,h⟩
  · simp [hn] at h
  · exact hs y hm h

end PEqualNP.Outside.V_meta_78743__k11_aux.Mono

namespace PEqualNP.Outside.V_meta_78743__k11_aux.Mono
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def allDead (k : ℕ) (xs : List (List ℕ)) := ∀ y ∈ xs, ¬ possible k y
theorem noneDead (k : ℕ) : allDead k [] := by simp [allDead]
theorem addDead {k : ℕ} {x : List ℕ} {xs : List (List ℕ)} (h : ¬ possible k x) (hs : allDead k xs) :
    allDead k (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hs y hy
theorem branchDead {k : ℕ} {xs : List ℕ} (L : List (List ℕ)) (h0 : nisGoal xs = false)
    (he : childrenOf k xs = L) (h : allDead k L) : ¬ possible (k+1) xs :=
  nodeDead h0 (he ▸ h)
def word0 : ℕ := (0x8000000000000000 + 0xff * 2^64)
def word1 : ℕ := (0x1ff + 0x1ff00 * 2^64)
def word2 : ℕ := (0x3fe00 + 0x3fe0000 * 2^64)
def word3 : ℕ := (0x7fc0000 + 0x7fc000000 * 2^64)
def word4 : ℕ := (0x7fc01ff + 0x7fc01ff00 * 2^64)
def word5 : ℕ := (0x1ff000000000 + 0x1ff00000000000 * 2^64)
def word6 : ℕ := (0x80001ff000000000 + 0x1ff000000000ff * 2^64)
def word7 : ℕ := (0x100804020100804 * 2^128 + 0x80402010080402 * 2^192)
def word8 : ℕ := (0x1ff00003ffff + 0x1ff00003ffff00 * 2^64 + 0x100804020100804 * 2^128 + 0x80402010080402 * 2^192)
def word9 : ℕ := (0x201008040201008 * 2^128 + 0x100804020100804 * 2^192)
def word10 : ℕ := (0x3fe00 + 0x3fe0000 * 2^64 + 0x201008040201008 * 2^128 + 0x100804020100804 * 2^192)
def word11 : ℕ := (0x8000000007fc0000 + 0x7fc0000ff * 2^64 + 0x30180c06030180c * 2^128 + 0x180c06030180c06 * 2^192)
def word12 : ℕ := (0x80001ff007ffffff + 0x1ff007ffffffff * 2^64 + 0x30180c06030180c * 2^128 + 0x180c06030180c06 * 2^192)
def word13 : ℕ := (0x3fe00000000000 + 0x3fe0000000000000 * 2^64 + 0x402010080402010 * 2^128 + 0x201008040201008 * 2^192)
def word14 : ℕ := (0x3fe00007fc0000 + 0x3fe00007fc000000 * 2^64 + 0x402010080402010 * 2^128 + 0x201008040201008 * 2^192)
def word15 : ℕ := (0x3fe00000000000 + 0x3fe0000000000000 * 2^64 + 0x804020100804020 * 2^128 + 0x402010080402010 * 2^192)
def word16 : ℕ := (0x803ffff000000000 + 0x3ffff000000000ff * 2^64 + 0xc06030180c06030 * 2^128 + 0x6030180c0603018 * 2^192)
def word17 : ℕ := (0x803ffff007fc0000 + 0x3ffff007fc0000ff * 2^64 + 0xc06030180c06030 * 2^128 + 0x6030180c0603018 * 2^192)
def word18 : ℕ := (0x803ffff00003ffff + 0x3ffff00003ffffff * 2^64 + 0xd068341a0d06834 * 2^128 + 0x68341a0d068341a * 2^192)
def word19 : ℕ := (0x803ffff007fc0000 + 0x3ffff007fc0000ff * 2^64 + 0xf0783c1e0f0783c * 2^128 + 0x783c1e0f0783c1e * 2^192)
def word20 : ℕ := (0xff8000000 + 0xff800000000 * 2^64 + 0x1008040201008040 * 2^128 + 0x804020100804020 * 2^192)
def word21 : ℕ := (0x7fc0000000000000 + 0xc000000000000000 * 2^64 + 0x1008040201008040 * 2^128 + 0x804020100804020 * 2^192)
def word22 : ℕ := (0x7fc0000ff8000000 + 0xc0000ff800000000 * 2^64 + 0x1008040201008040 * 2^128 + 0x804020100804020 * 2^192)
def word23 : ℕ := (0xff8000000 + 0xff800000000 * 2^64 + 0x2010080402010080 * 2^128 + 0x1008040201008040 * 2^192)
def word24 : ℕ := (0x7fc0000000000000 + 0xc000000000000000 * 2^64 + 0x2010080402010080 * 2^128 + 0x1008040201008040 * 2^192)
def word25 : ℕ := (0x30180c06030180c0 * 2^128 + 0x180c06030180c060 * 2^192)
def word26 : ℕ := (0x7fc01ff000000000 + 0xc01ff00000000000 * 2^64 + 0x30180c06030180c0 * 2^128 + 0x180c06030180c060 * 2^192)
def word27 : ℕ := (0x7fc01ffff8000000 + 0xc01ffff800000000 * 2^64 + 0x30180c06030180c0 * 2^128 + 0x180c06030180c060 * 2^192)
def word28 : ℕ := (0xff8000000 + 0xff800000000 * 2^64 + 0x31188c46231188c4 * 2^128 + 0x188c46231188c462 * 2^192)
def word29 : ℕ := (0x1ffff803ffff + 0x1ffff803ffff00 * 2^64 + 0x31188c46231188c4 * 2^128 + 0x188c46231188c462 * 2^192)
def word30 : ℕ := (0x7fc01ff00003ffff + 0xc01ff00003ffff00 * 2^64 + 0x31188c46231188c4 * 2^128 + 0x188c46231188c462 * 2^192)
def word31 : ℕ := (0x7fc01ffff8000000 + 0xc01ffff800000000 * 2^64 + 0x31188c46231188c4 * 2^128 + 0x188c46231188c462 * 2^192)
def word32 : ℕ := (0x8000000ffffc0000 + 0xffffc0000ff * 2^64 + 0x33198cc6633198cc * 2^128 + 0x198cc6633198cc66 * 2^192)
def word33 : ℕ := (0xfffffff000000000 + 0xfffff000000000ff * 2^64 + 0x3c1e0f0783c1e0f0 * 2^128 + 0x1e0f0783c1e0f078 * 2^192)
def word34 : ℕ := (0xff8000000 + 0xff800000000 * 2^64 + 0x4020100804020100 * 2^128 + 0x2010080402010080 * 2^192)
def word35 : ℕ := (0x7fffe00000000000 + 0xffe0000000000000 * 2^64 + 0x4020100804020100 * 2^128 + 0x2010080402010080 * 2^192)
def word36 : ℕ := (0x7fffe00ff8000000 + 0xffe00ff800000000 * 2^64 + 0x4020100804020100 * 2^128 + 0x2010080402010080 * 2^192)
def word37 : ℕ := (0x5028140a05028140 * 2^128 + 0x28140a05028140a0 * 2^192)
def word38 : ℕ := (0xffffc0000 + 0xffffc000000 * 2^64 + 0x5028140a05028140 * 2^128 + 0x28140a05028140a0 * 2^192)
def word39 : ℕ := (0x8000000ffffc0000 + 0xffffc0000ff * 2^64 + 0x532994ca6532994c * 2^128 + 0x2994ca6532994ca6 * 2^192)
def word40 : ℕ := (0x7fffe00000000000 + 0xffe0000000000000 * 2^64 + 0x542a150a8542a150 * 2^128 + 0x2a150a8542a150a8 * 2^192)
def word41 : ℕ := (0x7fffe00ffffc0000 + 0xffe00ffffc000000 * 2^64 + 0x542a150a8542a150 * 2^128 + 0x2a150a8542a150a8 * 2^192)
def word42 : ℕ := (0xfffffff000000000 + 0xfffff000000000ff * 2^64 + 0x5c2e170b85c2e170 * 2^128 + 0x2e170b85c2e170b8 * 2^192)
def word43 : ℕ := (0x6030180c06030180 * 2^128 + 0x30180c06030180c0 * 2^192)
def word44 : ℕ := (0xff8000000 + 0xff800000000 * 2^64 + 0x6231188c46231188 * 2^128 + 0x31188c46231188c4 * 2^192)
def word45 : ℕ := (0x8000000ffffc0000 + 0xffffc0000ff * 2^64 + 0x633198cc6633198c * 2^128 + 0x3198cc6633198cc6 * 2^192)
def word46 : ℕ := (0x7fffe00000000000 + 0xffe0000000000000 * 2^64 + 0x68341a0d068341a0 * 2^128 + 0x341a0d068341a0d0 * 2^192)
def word47 : ℕ := (0x7fffe00ff8000000 + 0xffe00ff800000000 * 2^64 + 0x68341a0d068341a0 * 2^128 + 0x341a0d068341a0d0 * 2^192)
def word48 : ℕ := (0x7fffe00ff8000000 + 0xffe00ff800000000 * 2^64 + 0x6a351a8d46a351a8 * 2^128 + 0x351a8d46a351a8d4 * 2^192)
def word49 : ℕ := (0xfffffff000000000 + 0xfffff000000000ff * 2^64 + 0x6c361b0d86c361b0 * 2^128 + 0x361b0d86c361b0d8 * 2^192)
def word50 : ℕ := (0x8000000000000000 + 0xff * 2^64 + 0x70381c0e070381c0 * 2^128 + 0x381c0e070381c0e0 * 2^192)
def word51 : ℕ := (0x8000000ffffc0000 + 0xffffc0000ff * 2^64 + 0x70381c0e070381c0 * 2^128 + 0x381c0e070381c0e0 * 2^192)
def word52 : ℕ := (0xffc01ff000000000 + 0xc01ff000000000ff * 2^64 + 0x70381c0e070381c0 * 2^128 + 0x381c0e070381c0e0 * 2^192)
def word53 : ℕ := (0x8000000ff8000000 + 0xff8000000ff * 2^64 + 0x71389c4e271389c4 * 2^128 + 0x389c4e271389c4e2 * 2^192)
def word54 : ℕ := (0xffffc0000 + 0xffffc000000 * 2^64 + 0x71389c4e271389c4 * 2^128 + 0x389c4e271389c4e2 * 2^192)
def word55 : ℕ := (0x8000000ff8000000 + 0xff8000000ff * 2^64 + 0x72391c8e472391c8 * 2^128 + 0x391c8e472391c8e4 * 2^192)
def word56 : ℕ := (0xffffc0000 + 0xffffc000000 * 2^64 + 0x72391c8e472391c8 * 2^128 + 0x391c8e472391c8e4 * 2^192)
def word57 : ℕ := (0x8000000007fc0000 + 0x7fc0000ff * 2^64 + 0x73399cce673399cc * 2^128 + 0x399cce673399cce6 * 2^192)
def word58 : ℕ := (0xff8000000 + 0xff800000000 * 2^64 + 0x73399cce673399cc * 2^128 + 0x399cce673399cce6 * 2^192)
def word59 : ℕ := (0x8000000ffffc0000 + 0xffffc0000ff * 2^64 + 0x73399cce673399cc * 2^128 + 0x399cce673399cce6 * 2^192)
def word60 : ℕ := (0x80001fffffffffff + 0x1fffffffffffff * 2^64 + 0x73399cce673399cc * 2^128 + 0x399cce673399cce6 * 2^192)
def word61 : ℕ := (0xffc01ffffffc0000 + 0xc01ffffffc0000ff * 2^64 + 0x73399cce673399cc * 2^128 + 0x399cce673399cce6 * 2^192)
def word62 : ℕ := (0xffffe00000000000 + 0xffe00000000000ff * 2^64 + 0x743a1d0e8743a1d0 * 2^128 + 0x3a1d0e8743a1d0e8 * 2^192)
def word63 : ℕ := (0x7ffffff000000000 + 0xfffff00000000000 * 2^64 + 0x743a1d0e8743a1d0 * 2^128 + 0x3a1d0e8743a1d0e8 * 2^192)
def word64 : ℕ := (0xffffe00ffffc0000 + 0xffe00ffffc0000ff * 2^64 + 0x773b9dcee773b9dc * 2^128 + 0x3b9dcee773b9dcee * 2^192)
def word65 : ℕ := (0xffffe00000000000 + 0xffe00000000000ff * 2^64 + 0x783c1e0f0783c1e0 * 2^128 + 0x3c1e0f0783c1e0f0 * 2^192)
def word66 : ℕ := (0x7ffffff000000000 + 0xfffff00000000000 * 2^64 + 0x783c1e0f0783c1e0 * 2^128 + 0x3c1e0f0783c1e0f0 * 2^192)
def word67 : ℕ := (0xffffe00ffffc0000 + 0xffe00ffffc0000ff * 2^64 + 0x7b3d9ecf67b3d9ec * 2^128 + 0x3d9ecf67b3d9ecf6 * 2^192)
def word68 : ℕ := (0x803ffff000000000 + 0x3ffff000000000ff * 2^64 + 0x7c3e1f0f87c3e1f0 * 2^128 + 0x3e1f0f87c3e1f0f8 * 2^192)
def word69 : ℕ := (0x7fffe00000000000 + 0xffe0000000000000 * 2^64 + 0x7c3e1f0f87c3e1f0 * 2^128 + 0x3e1f0f87c3e1f0f8 * 2^192)
def word70 : ℕ := (0xfffffff000000000 + 0xfffff000000000ff * 2^64 + 0x7c3e1f0f87c3e1f0 * 2^128 + 0x3e1f0f87c3e1f0f8 * 2^192)
def word71 : ℕ := (0xfffffffffffc0000 + 0xfffffffffc0000ff * 2^64 + 0x7c3e1f0f87c3e1f0 * 2^128 + 0x3e1f0f87c3e1f0f8 * 2^192)
def word72 : ℕ := (0xfffffff00003ffff + 0xfffff00003ffffff * 2^64 + 0x7d3e9f4fa7d3e9f4 * 2^128 + 0x3e9f4fa7d3e9f4fa * 2^192)
def word73 : ℕ := (0xfffffffff8000000 + 0xfffffff8000000ff * 2^64 + 0x7d3e9f4fa7d3e9f4 * 2^128 + 0x3e9f4fa7d3e9f4fa * 2^192)
def word74 : ℕ := (0xfffffffff8000000 + 0xfffffff8000000ff * 2^64 + 0x7e3f1f8fc7e3f1f8 * 2^128 + 0x3f1f8fc7e3f1f8fc * 2^192)
def word75 : ℕ := (0x803ffffffffc0000 + 0x3ffffffffc0000ff * 2^64 + 0x7f3f9fcfe7f3f9fc * 2^128 + 0x3f9fcfe7f3f9fcfe * 2^192)
def word76 : ℕ := (0xfffffff007fc0000 + 0xfffff007fc0000ff * 2^64 + 0x7f3f9fcfe7f3f9fc * 2^128 + 0x3f9fcfe7f3f9fcfe * 2^192)
def word77 : ℕ := (0xfffffff007ffffff + 0xfffff007ffffffff * 2^64 + 0x7f3f9fcfe7f3f9fc * 2^128 + 0x3f9fcfe7f3f9fcfe * 2^192)
def word78 : ℕ := (0xfffffffffffc0000 + 0xfffffffffc0000ff * 2^64 + 0x7f3f9fcfe7f3f9fc * 2^128 + 0x3f9fcfe7f3f9fcfe * 2^192)
def word79 : ℕ := (0x3fe00000000000 + 0x3fe0000000000000 * 2^64 + 0x8040201008040201 * 2^128 + 0x4020100804020100 * 2^192)
def word80 : ℕ := (0x3fe00007fc01ff + 0x3fe00007fc01ff00 * 2^64 + 0x8442211088442211 * 2^128 + 0x4221108844221108 * 2^192)
def word81 : ℕ := (0x3ffff007ffffff + 0x3ffff007ffffff00 * 2^64 + 0x8542a150a8542a15 * 2^128 + 0x42a150a8542a150a * 2^192)
def word82 : ℕ := (0x803fe00007fc01ff + 0x3fe00007fc01ffff * 2^64 + 0x8743a1d0e8743a1d * 2^128 + 0x43a1d0e8743a1d0e * 2^192)
def word83 : ℕ := (0x3fe0000003fe00 + 0x3fe0000003fe0000 * 2^64 + 0x8a45229148a45229 * 2^128 + 0x45229148a4522914 * 2^192)
def word84 : ℕ := (0x803fe00007fffe00 + 0x3fe00007fffe00ff * 2^64 + 0x8b45a2d168b45a2d * 2^128 + 0x45a2d168b45a2d16 * 2^192)
def word85 : ℕ := (0x3ffff00003ffff + 0x3ffff00003ffff00 * 2^64 + 0x8b45a2d168b45a2d * 2^128 + 0x45a2d168b45a2d16 * 2^192)
def word86 : ℕ := (0x803ffff007fc01ff + 0x3ffff007fc01ffff * 2^64 + 0x8c46231188c46231 * 2^128 + 0x46231188c4623118 * 2^192)
def word87 : ℕ := (0x3fe00007ffffff + 0x3fe00007ffffff00 * 2^64 + 0x8e472391c8e47239 * 2^128 + 0x472391c8e472391c * 2^192)
def word88 : ℕ := (0x803ffff00003fe00 + 0x3ffff00003fe00ff * 2^64 + 0x8e472391c8e47239 * 2^128 + 0x472391c8e472391c * 2^192)
def word89 : ℕ := (0x803ffff007ffffff + 0x3ffff007ffffffff * 2^64 + 0x8f47a3d1e8f47a3d * 2^128 + 0x47a3d1e8f47a3d1e * 2^192)
def word90 : ℕ := (0x803fffffffffffff + 0x3fffffffffffffff * 2^64 + 0xbf5fafd7ebf5fafd * 2^128 + 0x5fafd7ebf5fafd7e * 2^192)
def word91 : ℕ := (0xfffffff007ffffff + 0xfffff007ffffffff * 2^64 + 0xbf5fafd7ebf5fafd * 2^128 + 0x5fafd7ebf5fafd7e * 2^192)
def word92 : ℕ := (0x3fe00ffffc01ff + 0x3fe00ffffc01ff00 * 2^64 + 0xd46a351a8d46a351 * 2^128 + 0x6a351a8d46a351a8 * 2^192)
def word93 : ℕ := (0x7fffe00007fc01ff + 0xffe00007fc01ff00 * 2^64 + 0xd46a351a8d46a351 * 2^128 + 0x6a351a8d46a351a8 * 2^192)
def word94 : ℕ := (0x803fffffffffffff + 0x3fffffffffffffff * 2^64 + 0xdf6fb7dbedf6fb7d * 2^128 + 0x6fb7dbedf6fb7dbe * 2^192)
def word95 : ℕ := (0xfffffff007ffffff + 0xfffff007ffffffff * 2^64 + 0xdf6fb7dbedf6fb7d * 2^128 + 0x6fb7dbedf6fb7dbe * 2^192)
def word96 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xdf6fb7dbedf6fb7d * 2^128 + 0x6fb7dbedf6fb7dbe * 2^192)
def word97 : ℕ := (0x3fe00ff803fe00 + 0x3fe00ff803fe0000 * 2^64 + 0xea753a9d4ea753a9 * 2^128 + 0x753a9d4ea753a9d4 * 2^192)
def word98 : ℕ := (0x7fffe0000003fe00 + 0xffe0000003fe0000 * 2^64 + 0xea753a9d4ea753a9 * 2^128 + 0x753a9d4ea753a9d4 * 2^192)
def word99 : ℕ := (0x803fffffffffffff + 0x3fffffffffffffff * 2^64 + 0xef77bbddeef77bbd * 2^128 + 0x77bbddeef77bbdde * 2^192)
def word100 : ℕ := (0xfffffff007ffffff + 0xfffff007ffffffff * 2^64 + 0xef77bbddeef77bbd * 2^128 + 0x77bbddeef77bbdde * 2^192)
def word101 : ℕ := (0x803fe00ffffc01ff + 0x3fe00ffffc01ffff * 2^64 + 0xf77bbddeef77bbdd * 2^128 + 0x7bbddeef77bbddee * 2^192)
def word102 : ℕ := (0x803fe00ffffffe00 + 0x3fe00ffffffe00ff * 2^64 + 0xfb7dbedf6fb7dbed * 2^128 + 0x7dbedf6fb7dbedf6 * 2^192)
def word103 : ℕ := (0xfffffff007fc01ff + 0xfffff007fc01ffff * 2^64 + 0xfc7e3f1f8fc7e3f1 * 2^128 + 0x7e3f1f8fc7e3f1f8 * 2^192)
def word104 : ℕ := (0xfffffff00003fe00 + 0xfffff00003fe00ff * 2^64 + 0xfe7f3f9fcfe7f3f9 * 2^128 + 0x7f3f9fcfe7f3f9fc * 2^192)
def word105 : ℕ := (0x803ffff007ffffff + 0x3ffff007ffffffff * 2^64 + 0xff7fbfdfeff7fbfd * 2^128 + 0x7fbfdfeff7fbfdfe * 2^192)
def word106 : ℕ := (0x803fffffffffffff + 0x3fffffffffffffff * 2^64 + 0xff7fbfdfeff7fbfd * 2^128 + 0x7fbfdfeff7fbfdfe * 2^192)
def word107 : ℕ := (0xfffffff007ffffff + 0xfffff007ffffffff * 2^64 + 0xff7fbfdfeff7fbfd * 2^128 + 0x7fbfdfeff7fbfdfe * 2^192)
def word108 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xff7fbfdfeff7fbfd * 2^128 + 0x7fbfdfeff7fbfdfe * 2^192)
def word109 : ℕ := (0x7fc0000ff8000000 + 0xc0000ff800000000 * 2^64 + 0x80402010080402 * 2^128 + 0x8040201008040201 * 2^192)
def word110 : ℕ := (0x7fc0000ff80001ff + 0xc0000ff80001ff00 * 2^64 + 0x1088442211088442 * 2^128 + 0x8844221108844221 * 2^192)
def word111 : ℕ := (0x7fc01ffff803ffff + 0xc01ffff803ffff00 * 2^64 + 0x1188c46231188c46 * 2^128 + 0x88c46231188c4623 * 2^192)
def word112 : ℕ := (0x7fc0000ff803fe00 + 0xc0000ff803fe0000 * 2^64 + 0x2090482412090482 * 2^128 + 0x9048241209048241 * 2^192)
def word113 : ℕ := (0x7fc01ffff803ffff + 0xc01ffff803ffff00 * 2^64 + 0x2190c86432190c86 * 2^128 + 0x90c86432190c8643 * 2^192)
def word114 : ℕ := (0x7fc0000ff803ffff + 0xc0000ff803ffff00 * 2^64 + 0x30984c26130984c2 * 2^128 + 0x984c26130984c261 * 2^192)
def word115 : ℕ := (0x7fc01ffff80001ff + 0xc01ffff80001ff00 * 2^64 + 0x30984c26130984c2 * 2^128 + 0x984c26130984c261 * 2^192)
def word116 : ℕ := (0x7fc01ffff803fe00 + 0xc01ffff803fe0000 * 2^64 + 0x30984c26130984c2 * 2^128 + 0x984c26130984c261 * 2^192)
def word117 : ℕ := (0x7fc0000ff80001ff + 0xc0000ff80001ff00 * 2^64 + 0x3198cc6633198cc6 * 2^128 + 0x98cc6633198cc663 * 2^192)
def word118 : ℕ := (0x7fc0000ff803fe00 + 0xc0000ff803fe0000 * 2^64 + 0x3198cc6633198cc6 * 2^128 + 0x98cc6633198cc663 * 2^192)
def word119 : ℕ := (0x7fc01ffff803ffff + 0xc01ffff803ffff00 * 2^64 + 0x3198cc6633198cc6 * 2^128 + 0x98cc6633198cc663 * 2^192)
def word120 : ℕ := (0xffc01fffffffffff + 0xc01fffffffffffff * 2^64 + 0x3399cce673399cce * 2^128 + 0x99cce673399cce67 * 2^192)
def word121 : ℕ := (0xfffffffff803ffff + 0xfffffff803ffffff * 2^64 + 0x3d9ecf67b3d9ecf6 * 2^128 + 0x9ecf67b3d9ecf67b * 2^192)
def word122 : ℕ := (0x7fc0000ffffc01ff + 0xc0000ffffc01ff00 * 2^64 + 0x50a8542a150a8542 * 2^128 + 0xa8542a150a8542a1 * 2^192)
def word123 : ℕ := (0x7fffe00ff80001ff + 0xffe00ff80001ff00 * 2^64 + 0x54aa552a954aa552 * 2^128 + 0xaa552a954aa552a9 * 2^192)
def word124 : ℕ := (0x7fc0000ff803fe00 + 0xc0000ff803fe0000 * 2^64 + 0x62b158ac562b158a * 2^128 + 0xb158ac562b158ac5 * 2^192)
def word125 : ℕ := (0x7fffe00ff803fe00 + 0xffe00ff803fe0000 * 2^64 + 0x68b45a2d168b45a2 * 2^128 + 0xb45a2d168b45a2d1 * 2^192)
def word126 : ℕ := (0xffc01ffff803ffff + 0xc01ffff803ffffff * 2^64 + 0x71b8dc6e371b8dc6 * 2^128 + 0xb8dc6e371b8dc6e3 * 2^192)
def word127 : ℕ := (0x7fc01fffffffffff + 0xc01fffffffffff00 * 2^64 + 0x71b8dc6e371b8dc6 * 2^128 + 0xb8dc6e371b8dc6e3 * 2^192)
def word128 : ℕ := (0xffc0000ffffc01ff + 0xc0000ffffc01ffff * 2^64 + 0x73b9dcee773b9dce * 2^128 + 0xb9dcee773b9dcee7 * 2^192)
def word129 : ℕ := (0xffc0000ffffffe00 + 0xc0000ffffffe00ff * 2^64 + 0x73b9dcee773b9dce * 2^128 + 0xb9dcee773b9dcee7 * 2^192)
def word130 : ℕ := (0x7fc01ffff803ffff + 0xc01ffff803ffff00 * 2^64 + 0x73b9dcee773b9dce * 2^128 + 0xb9dcee773b9dcee7 * 2^192)
def word131 : ℕ := (0xffc01fffffffffff + 0xc01fffffffffffff * 2^64 + 0x73b9dcee773b9dce * 2^128 + 0xb9dcee773b9dcee7 * 2^192)
def word132 : ℕ := (0x7ffffffff803ffff + 0xfffffff803ffff00 * 2^64 + 0x75badd6eb75badd6 * 2^128 + 0xbadd6eb75badd6eb * 2^192)
def word133 : ℕ := (0x7fffffffffffffff + 0xffffffffffffff00 * 2^64 + 0x75badd6eb75badd6 * 2^128 + 0xbadd6eb75badd6eb * 2^192)
def word134 : ℕ := (0x7ffffffff803ffff + 0xfffffff803ffff00 * 2^64 + 0x79bcde6f379bcde6 * 2^128 + 0xbcde6f379bcde6f3 * 2^192)
def word135 : ℕ := (0xfffffffff80001ff + 0xfffffff80001ffff * 2^64 + 0x7cbe5f2f97cbe5f2 * 2^128 + 0xbe5f2f97cbe5f2f9 * 2^192)
def word136 : ℕ := (0xfffffffff803fe00 + 0xfffffff803fe00ff * 2^64 + 0x7cbe5f2f97cbe5f2 * 2^128 + 0xbe5f2f97cbe5f2f9 * 2^192)
def word137 : ℕ := (0xfffffffff803ffff + 0xfffffff803ffffff * 2^64 + 0x7dbedf6fb7dbedf6 * 2^128 + 0xbedf6fb7dbedf6fb * 2^192)
def word138 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0x7dbedf6fb7dbedf6 * 2^128 + 0xbedf6fb7dbedf6fb * 2^192)
def word139 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0x7fbfdfeff7fbfdfe * 2^128 + 0xbfdfeff7fbfdfeff * 2^192)
def word140 : ℕ := (0x7fffe00ffffc01ff + 0xffe00ffffc01ff00 * 2^64 + 0x94ca6532994ca653 * 2^128 + 0xca6532994ca65329 * 2^192)
def word141 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0x9fcfe7f3f9fcfe7f * 2^128 + 0xcfe7f3f9fcfe7f3f * 2^192)
def word142 : ℕ := (0x7fffe00ff803fe00 + 0xffe00ff803fe0000 * 2^64 + 0xaad56ab55aad56ab * 2^128 + 0xd56ab55aad56ab55 * 2^192)
def word143 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xafd7ebf5fafd7ebf * 2^128 + 0xd7ebf5fafd7ebf5f * 2^192)
def word144 : ℕ := (0x7fffffffffffffff + 0xffffffffffffff00 * 2^64 + 0xb5daed76bb5daed7 * 2^128 + 0xdaed76bb5daed76b * 2^192)
def word145 : ℕ := (0x7ffffffff803ffff + 0xfffffff803ffff00 * 2^64 + 0xbbddeef77bbddeef * 2^128 + 0xddeef77bbddeef77 * 2^192)
def word146 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xbfdfeff7fbfdfeff * 2^128 + 0xdfeff7fbfdfeff7f * 2^192)
def word147 : ℕ := (0x7fffe00ff8000000 + 0xffe00ff800000000 * 2^64 + 0xc0e070381c0e0703 * 2^128 + 0xe070381c0e070381 * 2^192)
def word148 : ℕ := (0x7fffe00ffffc01ff + 0xffe00ffffc01ff00 * 2^64 + 0xc4e271389c4e2713 * 2^128 + 0xe271389c4e271389 * 2^192)
def word149 : ℕ := (0x7fffe00ff803fe00 + 0xffe00ff803fe0000 * 2^64 + 0xcae572b95cae572b * 2^128 + 0xe572b95cae572b95 * 2^192)
def word150 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xcfe7f3f9fcfe7f3f * 2^128 + 0xe7f3f9fcfe7f3f9f * 2^192)
def word151 : ℕ := (0x7fffe00ff80001ff + 0xffe00ff80001ff00 * 2^64 + 0xd0e8743a1d0e8743 * 2^128 + 0xe8743a1d0e8743a1 * 2^192)
def word152 : ℕ := (0x7fffe00ffffc0000 + 0xffe00ffffc000000 * 2^64 + 0xd0e8743a1d0e8743 * 2^128 + 0xe8743a1d0e8743a1 * 2^192)
def word153 : ℕ := (0x7fffe00ff8000000 + 0xffe00ff800000000 * 2^64 + 0xd4ea753a9d4ea753 * 2^128 + 0xea753a9d4ea753a9 * 2^192)
def word154 : ℕ := (0x7fffe00ffffc01ff + 0xffe00ffffc01ff00 * 2^64 + 0xd4ea753a9d4ea753 * 2^128 + 0xea753a9d4ea753a9 * 2^192)
def word155 : ℕ := (0x7fffffffffffffff + 0xffffffffffffff00 * 2^64 + 0xd5eaf57abd5eaf57 * 2^128 + 0xeaf57abd5eaf57ab * 2^192)
def word156 : ℕ := (0xffffe00ffffc01ff + 0xffe00ffffc01ffff * 2^64 + 0xd7ebf5fafd7ebf5f * 2^128 + 0xebf5fafd7ebf5faf * 2^192)
def word157 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xd7ebf5fafd7ebf5f * 2^128 + 0xebf5fafd7ebf5faf * 2^192)
def word158 : ℕ := (0xfffffffffffc01ff + 0xfffffffffc01ffff * 2^64 + 0xdcee773b9dcee773 * 2^128 + 0xee773b9dcee773b9 * 2^192)
def word159 : ℕ := (0x7fffe00fffffffff + 0xffe00fffffffff00 * 2^64 + 0xdeef77bbddeef77b * 2^128 + 0xef77bbddeef77bbd * 2^192)
def word160 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xdfeff7fbfdfeff7f * 2^128 + 0xeff7fbfdfeff7fbf * 2^192)
def word161 : ℕ := (0x7fffe00ff803fe00 + 0xffe00ff803fe0000 * 2^64 + 0xe0f0783c1e0f0783 * 2^128 + 0xf0783c1e0f0783c1 * 2^192)
def word162 : ℕ := (0x7fffe00ff8000000 + 0xffe00ff800000000 * 2^64 + 0xe2f178bc5e2f178b * 2^128 + 0xf178bc5e2f178bc5 * 2^192)
def word163 : ℕ := (0x7fffe00ff8000000 + 0xffe00ff800000000 * 2^64 + 0xe8f47a3d1e8f47a3 * 2^128 + 0xf47a3d1e8f47a3d1 * 2^192)
def word164 : ℕ := (0x7fffe00ff803fe00 + 0xffe00ff803fe0000 * 2^64 + 0xeaf57abd5eaf57ab * 2^128 + 0xf57abd5eaf57abd5 * 2^192)
def word165 : ℕ := (0xffffe00ffffffe00 + 0xffe00ffffffe00ff * 2^64 + 0xebf5fafd7ebf5faf * 2^128 + 0xf5fafd7ebf5fafd7 * 2^192)
def word166 : ℕ := (0x7ffffffff803ffff + 0xfffffff803ffff00 * 2^64 + 0xebf5fafd7ebf5faf * 2^128 + 0xf5fafd7ebf5fafd7 * 2^192)
def word167 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xebf5fafd7ebf5faf * 2^128 + 0xf5fafd7ebf5fafd7 * 2^192)
def word168 : ℕ := (0x7fffe00fffffffff + 0xffe00fffffffff00 * 2^64 + 0xeef77bbddeef77bb * 2^128 + 0xf77bbddeef77bbdd * 2^192)
def word169 : ℕ := (0xfffffffff803fe00 + 0xfffffff803fe00ff * 2^64 + 0xeef77bbddeef77bb * 2^128 + 0xf77bbddeef77bbdd * 2^192)
def word170 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xeff7fbfdfeff7fbf * 2^128 + 0xf7fbfdfeff7fbfdf * 2^192)
def word171 : ℕ := (0x7ffffffff803ffff + 0xfffffff803ffff00 * 2^64 + 0xf1f8fc7e3f1f8fc7 * 2^128 + 0xf8fc7e3f1f8fc7e3 * 2^192)
def word172 : ℕ := (0xffffe00ffffc0000 + 0xffe00ffffc0000ff * 2^64 + 0xf3f9fcfe7f3f9fcf * 2^128 + 0xf9fcfe7f3f9fcfe7 * 2^192)
def word173 : ℕ := (0xffffe00ffffc01ff + 0xffe00ffffc01ffff * 2^64 + 0xf4fa7d3e9f4fa7d3 * 2^128 + 0xfa7d3e9f4fa7d3e9 * 2^192)
def word174 : ℕ := (0x7fffe00fffffffff + 0xffe00fffffffff00 * 2^64 + 0xf4fa7d3e9f4fa7d3 * 2^128 + 0xfa7d3e9f4fa7d3e9 * 2^192)
def word175 : ℕ := (0x7ffffffffffc01ff + 0xfffffffffc01ff00 * 2^64 + 0xf4fa7d3e9f4fa7d3 * 2^128 + 0xfa7d3e9f4fa7d3e9 * 2^192)
def word176 : ℕ := (0x7fffe00ffffc01ff + 0xffe00ffffc01ff00 * 2^64 + 0xf5fafd7ebf5fafd7 * 2^128 + 0xfafd7ebf5fafd7eb * 2^192)
def word177 : ℕ := (0x7fffffffffffffff + 0xffffffffffffff00 * 2^64 + 0xf5fafd7ebf5fafd7 * 2^128 + 0xfafd7ebf5fafd7eb * 2^192)
def word178 : ℕ := (0x7fffe00ffffc01ff + 0xffe00ffffc01ff00 * 2^64 + 0xf6fb7dbedf6fb7db * 2^128 + 0xfb7dbedf6fb7dbed * 2^192)
def word179 : ℕ := (0xffffe00ffffc01ff + 0xffe00ffffc01ffff * 2^64 + 0xf7fbfdfeff7fbfdf * 2^128 + 0xfbfdfeff7fbfdfef * 2^192)
def word180 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xf7fbfdfeff7fbfdf * 2^128 + 0xfbfdfeff7fbfdfef * 2^192)
def word181 : ℕ := (0xffffe00ff803fe00 + 0xffe00ff803fe00ff * 2^64 + 0xfafd7ebf5fafd7eb * 2^128 + 0xfd7ebf5fafd7ebf5 * 2^192)
def word182 : ℕ := (0x7fffe00ff803ffff + 0xffe00ff803ffff00 * 2^64 + 0xfafd7ebf5fafd7eb * 2^128 + 0xfd7ebf5fafd7ebf5 * 2^192)
def word183 : ℕ := (0x7fffe00ffffffe00 + 0xffe00ffffffe0000 * 2^64 + 0xfafd7ebf5fafd7eb * 2^128 + 0xfd7ebf5fafd7ebf5 * 2^192)
def word184 : ℕ := (0x7ffffffff803fe00 + 0xfffffff803fe0000 * 2^64 + 0xfafd7ebf5fafd7eb * 2^128 + 0xfd7ebf5fafd7ebf5 * 2^192)
def word185 : ℕ := (0x7fffe00ff803fe00 + 0xffe00ff803fe0000 * 2^64 + 0xfbfdfeff7fbfdfef * 2^128 + 0xfdfeff7fbfdfeff7 * 2^192)
def word186 : ℕ := (0xffffe00ffffffe00 + 0xffe00ffffffe00ff * 2^64 + 0xfbfdfeff7fbfdfef * 2^128 + 0xfdfeff7fbfdfeff7 * 2^192)
def word187 : ℕ := (0x7ffffffff803ffff + 0xfffffff803ffff00 * 2^64 + 0xfbfdfeff7fbfdfef * 2^128 + 0xfdfeff7fbfdfeff7 * 2^192)
def word188 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xfbfdfeff7fbfdfef * 2^128 + 0xfdfeff7fbfdfeff7 * 2^192)
def word189 : ℕ := (0x7fffe00ffffc01ff + 0xffe00ffffc01ff00 * 2^64 + 0xfcfe7f3f9fcfe7f3 * 2^128 + 0xfe7f3f9fcfe7f3f9 * 2^192)
def word190 : ℕ := (0xfffffffff8000000 + 0xfffffff8000000ff * 2^64 + 0xfcfe7f3f9fcfe7f3 * 2^128 + 0xfe7f3f9fcfe7f3f9 * 2^192)
def word191 : ℕ := (0xfffffffffffc01ff + 0xfffffffffc01ffff * 2^64 + 0xfcfe7f3f9fcfe7f3 * 2^128 + 0xfe7f3f9fcfe7f3f9 * 2^192)
def word192 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xfdfeff7fbfdfeff7 * 2^128 + 0xfeff7fbfdfeff7fb * 2^192)
def word193 : ℕ := (0x7fffe00ff803fe00 + 0xffe00ff803fe0000 * 2^64 + 0xfeff7fbfdfeff7fb * 2^128 + 0xff7fbfdfeff7fbfd * 2^192)
def word194 : ℕ := (0x7fffe00ffffffe00 + 0xffe00ffffffe0000 * 2^64 + 0xfeff7fbfdfeff7fb * 2^128 + 0xff7fbfdfeff7fbfd * 2^192)
def word195 : ℕ := (0x7fffe00fffffffff + 0xffe00fffffffff00 * 2^64 + 0xfeff7fbfdfeff7fb * 2^128 + 0xff7fbfdfeff7fbfd * 2^192)
def word196 : ℕ := (0xfffffffff803fe00 + 0xfffffff803fe00ff * 2^64 + 0xfeff7fbfdfeff7fb * 2^128 + 0xff7fbfdfeff7fbfd * 2^192)
def word197 : ℕ := (0xfffffffffffffe00 + 0xfffffffffffe00ff * 2^64 + 0xfeff7fbfdfeff7fb * 2^128 + 0xff7fbfdfeff7fbfd * 2^192)
def word198 : ℕ := (0xffffffffffffffff + 0xffffffffffffffff * 2^64 + 0xfeff7fbfdfeff7fb * 2^128 + 0xff7fbfdfeff7fbfd * 2^192)
def word199 : ℕ := (0xffffe00fffffffff + 0xffe00fffffffffff * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)
def word200 : ℕ := (0xfffffffff803ffff + 0xfffffff803ffffff * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)
def word201 : ℕ := (0xfffffffffffc01ff + 0xfffffffffc01ffff * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)
def word202 : ℕ := (0xfffffffffffffe00 + 0xfffffffffffe00ff * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)
def word203 : ℕ := (0x7fffffffffffffff + 0xffffffffffffff00 * 2^64 + 0xffffffffffffffff * 2^128 + 0xffffffffffffffff * 2^192)

def state0 := [word0, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed0 : ¬ possible 8 state0 := deadOf (by decide +kernel)

def state1 := [word0, word50, word59, word70, word89, word119, word154, word164]
theorem closed1 : ¬ possible 8 state1 := deadOf (by decide +kernel)

def state2 := [word59, word70, word89, word105, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed2 : ¬ possible 8 state2 := deadOf (by decide +kernel)

def state3 := [word50, word59, word70, word89, word105, word119, word154, word164]
theorem closed3 : ¬ possible 8 state3 := deadOf (by decide +kernel)

def state4 := [word25, word59, word70, word89, word119, word154, word164]
theorem closed4 : ¬ possible 8 state4 := deadOf (by decide +kernel)

def state5 := [word25, word50, word59, word70, word89, word119, word154, word164]
theorem closed5 : ¬ possible 8 state5 := deadOf (by decide +kernel)

def state6 := [word59, word70, word89, word119, word126, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed6 : ¬ possible 8 state6 := deadOf (by decide +kernel)

def state7 := [word50, word59, word70, word89, word119, word126, word154, word164]
theorem closed7 : ¬ possible 8 state7 := deadOf (by decide +kernel)

def state8 := [word37, word59, word70, word89, word119, word154, word164]
theorem closed8 : ¬ possible 8 state8 := deadOf (by decide +kernel)

def state9 := [word37, word50, word59, word70, word89, word119, word154, word164]
theorem closed9 : ¬ possible 8 state9 := deadOf (by decide +kernel)

def state10 := [word59, word70, word89, word119, word154, word164, word173]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed10 : ¬ possible 8 state10 := deadOf (by decide +kernel)

def state11 := [word50, word59, word70, word89, word119, word154, word164, word173]
theorem closed11 : ¬ possible 8 state11 := deadOf (by decide +kernel)

def state12 := [word43, word59, word70, word89, word119, word154, word164]
theorem closed12 : ¬ possible 8 state12 := deadOf (by decide +kernel)

def state13 := [word43, word50, word59, word70, word89, word119, word154, word164]
theorem closed13 : ¬ possible 8 state13 := deadOf (by decide +kernel)

def state14 := [word59, word70, word89, word119, word154, word164, word181]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed14 : ¬ possible 8 state14 := deadOf (by decide +kernel)

def state15 := [word50, word59, word70, word89, word119, word154, word164, word181]
theorem closed15 : ¬ possible 8 state15 := deadOf (by decide +kernel)

def state16 := [word50, word59, word70, word78, word89, word119, word154, word164]
theorem closed16 : ¬ possible 8 state16 := deadOf (by decide +kernel)

def state17 := [word11, word50, word59, word70, word89, word119, word154, word164]
theorem closed17 : ¬ possible 8 state17 := deadOf (by decide +kernel)

def state18 := [word50, word59, word70, word89, word106, word119, word154, word164]
theorem closed18 : ¬ possible 8 state18 := deadOf (by decide +kernel)

def state19 := [word28, word50, word59, word70, word89, word119, word154, word164]
theorem closed19 : ¬ possible 8 state19 := deadOf (by decide +kernel)

def state20 := [word50, word59, word70, word89, word119, word131, word154, word164]
theorem closed20 : ¬ possible 8 state20 := deadOf (by decide +kernel)

def state21 := [word38, word50, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed21 : ¬ possible 8 state21 := deadOf (by decide +kernel)

def state22 := [word38, word50, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed22 : ¬ possible 8 state22 := deadOf (by decide +kernel)

def state23 := [word50, word59, word70, word89, word119, word154, word164, word179]
theorem closed23 : ¬ possible 8 state23 := deadOf (by decide +kernel)

def state24 := [word44, word50, word59, word70, word89, word119, word154, word164]
theorem closed24 : ¬ possible 8 state24 := deadOf (by decide +kernel)

def state25 := [word50, word59, word70, word89, word119, word154, word164, word186]
theorem closed25 : ¬ possible 8 state25 := deadOf (by decide +kernel)

def state26 := [word16, word50, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed26 : ¬ possible 8 state26 := deadOf (by decide +kernel)

def state27 := [word50, word59, word70, word89, word107, word119, word154, word164]
theorem closed27 : ¬ possible 8 state27 := deadOf (by decide +kernel)

def state28 := [word26, word50, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed28 : ¬ possible 8 state28 := deadOf (by decide +kernel)

def state29 := [word50, word59, word70, word89, word119, word137, word154, word164]
theorem closed29 : ¬ possible 8 state29 := deadOf (by decide +kernel)

def state30 := [word40, word50, word59, word70, word89, word119, word154, word164]
theorem closed30 : ¬ possible 8 state30 := deadOf (by decide +kernel)

def state31 := [word50, word59, word70, word89, word119, word154, word164, word191]
theorem closed31 : ¬ possible 8 state31 := deadOf (by decide +kernel)

def state32 := [word46, word50, word59, word70, word89, word119, word154, word164]
theorem closed32 : ¬ possible 8 state32 := deadOf (by decide +kernel)

def state33 := [word50, word59, word70, word89, word119, word154, word164, word196]
theorem closed33 : ¬ possible 8 state33 := deadOf (by decide +kernel)

def state34 := [word8, word50, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed34 : ¬ possible 8 state34 := deadOf (by decide +kernel)

def state35 := [word50, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed35 : ¬ possible 8 state35 := deadOf (by decide +kernel)

def state36 := [word50, word59, word70, word80, word89, word119, word154, word164]
theorem closed36 : ¬ possible 8 state36 := deadOf (by decide +kernel)

def state37 := [word50, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed37 : ¬ possible 8 state37 := deadOf (by decide +kernel)

def state38 := [word50, word59, word70, word83, word89, word119, word154, word164]
theorem closed38 : ¬ possible 8 state38 := deadOf (by decide +kernel)

def state39 := [word50, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed39 : ¬ possible 8 state39 := deadOf (by decide +kernel)

def state40 := [word50, word59, word70, word89, word110, word119, word154, word164]
theorem closed40 : ¬ possible 8 state40 := deadOf (by decide +kernel)

def state41 := [word50, word59, word70, word89, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed41 : ¬ possible 8 state41 := deadOf (by decide +kernel)

def state42 := [word50, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed42 : ¬ possible 8 state42 := deadOf (by decide +kernel)

def state43 := [word50, word59, word70, word89, word119, word154, word164, word187]
theorem closed43 : ¬ possible 8 state43 := deadOf (by decide +kernel)

def state44 := [word50, word59, word70, word89, word119, word147, word154, word164]
theorem closed44 : ¬ possible 8 state44 := deadOf (by decide +kernel)

def state45 := [word50, word59, word70, word89, word119, word154, word164, word195]
theorem closed45 : ¬ possible 8 state45 := deadOf (by decide +kernel)

def state46 := [word50, word59, word70, word89, word119, word154, word164]
theorem closed46 : ¬ possible 9 state46 := by
  apply branchDead [state0, state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22, state23, state24, state25, state26, state27, state28, state29, state30, state31, state32, state33, state34, state35, state36, state37, state38, state39, state40, state41, state42, state43, state44, state45] (by decide +kernel) (by decide +kernel)
  exact (addDead closed0 (addDead closed1 (addDead closed2 (addDead closed3 (addDead closed4 (addDead closed5 (addDead closed6 (addDead closed7 (addDead closed8 (addDead closed9 (addDead closed10 (addDead closed11 (addDead closed12 (addDead closed13 (addDead closed14 (addDead closed15 (addDead closed16 (addDead closed17 (addDead closed18 (addDead closed19 (addDead closed20 (addDead closed21 (addDead closed22 (addDead closed23 (addDead closed24 (addDead closed25 (addDead closed26 (addDead closed27 (addDead closed28 (addDead closed29 (addDead closed30 (addDead closed31 (addDead closed32 (addDead closed33 (addDead closed34 (addDead closed35 (addDead closed36 (addDead closed37 (addDead closed38 (addDead closed39 (addDead closed40 (addDead closed41 (addDead closed42 (addDead closed43 (addDead closed44 (addDead closed45 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))

def state47 := [word11, word70, word78, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed47 : ¬ possible 8 state47 := deadOf (by decide +kernel)

def state48 := [word11, word59, word70, word78, word89, word119, word154, word164]
theorem closed48 : ¬ possible 8 state48 := deadOf (by decide +kernel)

def state49 := [word59, word70, word78, word89, word106, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed49 : ¬ possible 8 state49 := deadOf (by decide +kernel)

def state50 := [word28, word59, word70, word78, word89, word119, word154, word164]
theorem closed50 : ¬ possible 8 state50 := deadOf (by decide +kernel)

def state51 := [word70, word78, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed51 : ¬ possible 8 state51 := deadOf (by decide +kernel)

def state52 := [word59, word70, word78, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed52 : ¬ possible 8 state52 := deadOf (by decide +kernel)

def state53 := [word38, word59, word70, word78, word89, word119, word154, word164]
theorem closed53 : ¬ possible 8 state53 := deadOf (by decide +kernel)

def state54 := [word59, word70, word78, word89, word119, word154, word164, word179]
theorem closed54 : ¬ possible 8 state54 := deadOf (by decide +kernel)

def state55 := [word44, word59, word70, word78, word89, word119, word154, word164]
theorem closed55 : ¬ possible 8 state55 := deadOf (by decide +kernel)

def state56 := [word59, word70, word78, word89, word119, word154, word164, word186]
theorem closed56 : ¬ possible 8 state56 := deadOf (by decide +kernel)

def state57 := [word16, word59, word78, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed57 : ¬ possible 8 state57 := deadOf (by decide +kernel)

def state58 := [word16, word59, word70, word78, word89, word119, word154, word164]
theorem closed58 : ¬ possible 8 state58 := deadOf (by decide +kernel)

def state59 := [word59, word70, word78, word89, word107, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed59 : ¬ possible 8 state59 := deadOf (by decide +kernel)

def state60 := [word26, word59, word70, word78, word89, word119, word154, word164]
theorem closed60 : ¬ possible 8 state60 := deadOf (by decide +kernel)

def state61 := [word59, word70, word78, word89, word119, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed61 : ¬ possible 8 state61 := deadOf (by decide +kernel)

def state62 := [word40, word59, word70, word78, word89, word119, word154, word164]
theorem closed62 : ¬ possible 8 state62 := deadOf (by decide +kernel)

def state63 := [word11, word78, word89, word119, word154, word164, word191]
theorem closed63 : ¬ possible 7 state63 := deadOf (by decide +kernel)

def state64 := [word11, word59, word78, word89, word119, word154, word164, word191]
theorem closed64 : ¬ possible 7 state64 := deadOf (by decide +kernel)

def state65 := [word59, word78, word89, word106, word119, word154, word164, word191]
theorem closed65 : ¬ possible 7 state65 := deadOf (by decide +kernel)

def state66 := [word28, word59, word78, word89, word119, word154, word164, word191]
theorem closed66 : ¬ possible 7 state66 := deadOf (by decide +kernel)

def state67 := [word78, word89, word119, word131, word154, word164, word191]
theorem closed67 : ¬ possible 7 state67 := deadOf (by decide +kernel)

def state68 := [word59, word78, word89, word119, word131, word154, word164, word191]
theorem closed68 : ¬ possible 7 state68 := deadOf (by decide +kernel)

def state69 := [word38, word59, word78, word89, word119, word154, word164, word191]
theorem closed69 : ¬ possible 7 state69 := deadOf (by decide +kernel)

def state70 := [word59, word78, word89, word119, word154, word164, word179, word191]
theorem closed70 : ¬ possible 7 state70 := deadOf (by decide +kernel)

def state71 := [word44, word59, word78, word89, word119, word154, word164, word191]
theorem closed71 : ¬ possible 7 state71 := deadOf (by decide +kernel)

def state72 := [word59, word78, word89, word119, word154, word164, word186, word191]
theorem closed72 : ¬ possible 7 state72 := deadOf (by decide +kernel)

def state73 := [word51, word78, word89, word119, word154, word164, word191]
theorem closed73 : ¬ possible 7 state73 := deadOf (by decide +kernel)

def state74 := [word51, word59, word78, word89, word119, word154, word164, word191]
theorem closed74 : ¬ possible 7 state74 := deadOf (by decide +kernel)

def state75 := [word59, word78, word89, word119, word154, word164, word191, word201]
theorem closed75 : ¬ possible 7 state75 := deadOf (by decide +kernel)

def state76 := [word19, word59, word78, word89, word119, word154, word164, word191]
theorem closed76 : ¬ possible 7 state76 := deadOf (by decide +kernel)

def state77 := [word59, word78, word89, word108, word119, word154, word164, word191]
theorem closed77 : ¬ possible 7 state77 := deadOf (by decide +kernel)

def state78 := [word31, word59, word78, word89, word119, word154, word164, word191]
theorem closed78 : ¬ possible 7 state78 := deadOf (by decide +kernel)

def state79 := [word59, word78, word89, word119, word139, word154, word164, word191]
theorem closed79 : ¬ possible 7 state79 := deadOf (by decide +kernel)

def state80 := [word41, word59, word89, word119, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed80 : ¬ possible 7 state80 := deadOf (by decide +kernel)

def state81 := [word41, word59, word78, word89, word119, word164, word191]
theorem closed81 : ¬ possible 7 state81 := deadOf (by decide +kernel)

def state82 := [word41, word59, word89, word119, word154, word164, word191]
theorem closed82 : ¬ possible 7 state82 := deadOf (by decide +kernel)

def state83 := [word41, word59, word78, word89, word119, word154, word164, word191]
theorem closed83 : ¬ possible 7 state83 := deadOf (by decide +kernel)

def state84 := [word48, word59, word89, word119, word154, word164, word191]
theorem closed84 : ¬ possible 7 state84 := deadOf (by decide +kernel)

def state85 := [word48, word59, word78, word89, word119, word154, word164, word191]
theorem closed85 : ¬ possible 7 state85 := deadOf (by decide +kernel)

def state86 := [word59, word78, word89, word119, word154, word164, word191, word202]
theorem closed86 : ¬ possible 7 state86 := deadOf (by decide +kernel)

def state87 := [word59, word71, word89, word119, word154, word164]
theorem closed87 : ¬ possible 7 state87 := deadOf (by decide +kernel)

def state88 := [word59, word71, word78, word89, word119, word154, word164]
theorem closed88 : ¬ possible 7 state88 := deadOf (by decide +kernel)

def state89 := [word59, word71, word89, word119, word154, word164, word191]
theorem closed89 : ¬ possible 7 state89 := deadOf (by decide +kernel)

def state90 := [word59, word71, word78, word89, word119, word154, word164, word191]
theorem closed90 : ¬ possible 7 state90 := deadOf (by decide +kernel)

def state91 := [word8, word59, word78, word89, word119, word154, word164, word191]
theorem closed91 : ¬ possible 7 state91 := deadOf (by decide +kernel)

def state92 := [word59, word78, word89, word119, word146, word154, word164, word191]
theorem closed92 : ¬ possible 7 state92 := deadOf (by decide +kernel)

def state93 := [word59, word78, word80, word89, word119, word154, word164, word191]
theorem closed93 : ¬ possible 7 state93 := deadOf (by decide +kernel)

def state94 := [word59, word78, word89, word119, word154, word160, word164, word191]
theorem closed94 : ¬ possible 7 state94 := deadOf (by decide +kernel)

def state95 := [word59, word78, word83, word89, word119, word154, word164, word191]
theorem closed95 : ¬ possible 7 state95 := deadOf (by decide +kernel)

def state96 := [word59, word78, word89, word119, word154, word164, word170, word191]
theorem closed96 : ¬ possible 7 state96 := deadOf (by decide +kernel)

def state97 := [word59, word78, word86, word89, word119, word154, word164]
theorem closed97 : ¬ possible 7 state97 := deadOf (by decide +kernel)

def state98 := [word59, word78, word86, word89, word119, word154, word164, word191]
theorem closed98 : ¬ possible 7 state98 := deadOf (by decide +kernel)

def state99 := [word59, word78, word89, word110, word119, word154, word164, word191]
theorem closed99 : ¬ possible 7 state99 := deadOf (by decide +kernel)

def state100 := [word59, word78, word89, word119, word154, word164, word177, word191]
theorem closed100 : ¬ possible 7 state100 := deadOf (by decide +kernel)

def state101 := [word59, word78, word89, word112, word119, word154, word164, word191]
theorem closed101 : ¬ possible 7 state101 := deadOf (by decide +kernel)

def state102 := [word59, word78, word89, word119, word154, word164, word187, word191]
theorem closed102 : ¬ possible 7 state102 := deadOf (by decide +kernel)

def state103 := [word59, word78, word89, word115, word119, word154, word164, word191]
theorem closed103 : ¬ possible 7 state103 := deadOf (by decide +kernel)

def state104 := [word59, word78, word89, word119, word154, word164, word191, word192]
theorem closed104 : ¬ possible 7 state104 := deadOf (by decide +kernel)

def state105 := [word59, word78, word89, word119, word147, word164, word191]
theorem closed105 : ¬ possible 7 state105 := deadOf (by decide +kernel)

def state106 := [word59, word78, word89, word119, word147, word154, word164, word191]
theorem closed106 : ¬ possible 7 state106 := deadOf (by decide +kernel)

def state107 := [word59, word78, word89, word119, word154, word164, word191, word195]
theorem closed107 : ¬ possible 7 state107 := deadOf (by decide +kernel)

def state108 := [word59, word78, word89, word119, word154, word163, word164, word191]
theorem closed108 : ¬ possible 7 state108 := deadOf (by decide +kernel)

def state109 := [word59, word78, word89, word119, word154, word164, word191, word198]
theorem closed109 : ¬ possible 7 state109 := deadOf (by decide +kernel)

def state110 := [word59, word78, word89, word119, word154, word164, word191]
theorem closed110 : ¬ possible 8 state110 := by
  apply branchDead [state63, state64, state65, state66, state67, state68, state69, state70, state71, state72, state73, state74, state75, state76, state77, state78, state79, state80, state81, state82, state83, state75, state84, state85, state86, state87, state88, state89, state90, state75, state91, state92, state93, state94, state95, state96, state97, state98, state99, state100, state101, state102, state103, state104, state105, state106, state107, state108, state109] (by decide +kernel) (by decide +kernel)
  exact (addDead closed63 (addDead closed64 (addDead closed65 (addDead closed66 (addDead closed67 (addDead closed68 (addDead closed69 (addDead closed70 (addDead closed71 (addDead closed72 (addDead closed73 (addDead closed74 (addDead closed75 (addDead closed76 (addDead closed77 (addDead closed78 (addDead closed79 (addDead closed80 (addDead closed81 (addDead closed82 (addDead closed83 (addDead closed75 (addDead closed84 (addDead closed85 (addDead closed86 (addDead closed87 (addDead closed88 (addDead closed89 (addDead closed90 (addDead closed75 (addDead closed91 (addDead closed92 (addDead closed93 (addDead closed94 (addDead closed95 (addDead closed96 (addDead closed97 (addDead closed98 (addDead closed99 (addDead closed100 (addDead closed101 (addDead closed102 (addDead closed103 (addDead closed104 (addDead closed105 (addDead closed106 (addDead closed107 (addDead closed108 (addDead closed109 (noneDead 7))))))))))))))))))))))))))))))))))))))))))))))))))

def state111 := [word59, word70, word78, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed111 : ¬ possible 8 state111 := deadOf (by decide +kernel)

def state112 := [word46, word59, word70, word78, word89, word119, word154, word164]
theorem closed112 : ¬ possible 8 state112 := deadOf (by decide +kernel)

def state113 := [word59, word70, word78, word89, word119, word154, word164, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed113 : ¬ possible 8 state113 := deadOf (by decide +kernel)

def state114 := [word19, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed114 : ¬ possible 8 state114 := deadOf (by decide +kernel)

def state115 := [word19, word59, word70, word78, word89, word119, word154, word164]
theorem closed115 : ¬ possible 8 state115 := deadOf (by decide +kernel)

def state116 := [word59, word70, word89, word108, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed116 : ¬ possible 8 state116 := deadOf (by decide +kernel)

def state117 := [word59, word70, word78, word89, word108, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed117 : ¬ possible 8 state117 := deadOf (by decide +kernel)

def state118 := [word31, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed118 : ¬ possible 8 state118 := deadOf (by decide +kernel)

def state119 := [word31, word59, word70, word78, word89, word119, word154, word164]
theorem closed119 : ¬ possible 8 state119 := deadOf (by decide +kernel)

def state120 := [word59, word70, word89, word119, word139, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed120 : ¬ possible 8 state120 := deadOf (by decide +kernel)

def state121 := [word59, word70, word78, word89, word119, word139, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed121 : ¬ possible 8 state121 := deadOf (by decide +kernel)

def state122 := [word38, word59, word70, word89, word119, word154, word164]
theorem closed122 : ¬ possible 7 state122 := deadOf (by decide +kernel)

def state123 := [word38, word41, word59, word70, word89, word119, word154, word164]
theorem closed123 : ¬ possible 7 state123 := deadOf (by decide +kernel)

def state124 := [word59, word64, word70, word89, word119, word154, word164]
theorem closed124 : ¬ possible 7 state124 := deadOf (by decide +kernel)

def state125 := [word41, word59, word64, word70, word89, word119, word154, word164]
theorem closed125 : ¬ possible 7 state125 := deadOf (by decide +kernel)

def state126 := [word40, word59, word70, word89, word119, word154, word164]
theorem closed126 : ¬ possible 7 state126 := deadOf (by decide +kernel)

def state127 := [word40, word41, word59, word70, word89, word119, word154, word164]
theorem closed127 : ¬ possible 7 state127 := deadOf (by decide +kernel)

def state128 := [word41, word59, word71, word89, word119, word154, word164]
theorem closed128 : ¬ possible 7 state128 := deadOf (by decide +kernel)

def state129 := [word59, word70, word71, word89, word119, word154, word164]
theorem closed129 : ¬ possible 7 state129 := deadOf (by decide +kernel)

def state130 := [word41, word59, word70, word71, word89, word119, word154, word164]
theorem closed130 : ¬ possible 7 state130 := deadOf (by decide +kernel)

def state131 := [word14, word59, word70, word89, word119, word154, word164]
theorem closed131 : ¬ possible 7 state131 := deadOf (by decide +kernel)

def state132 := [word14, word41, word59, word70, word89, word119, word154, word164]
theorem closed132 : ¬ possible 7 state132 := deadOf (by decide +kernel)

def state133 := [word59, word70, word89, word96, word119, word154, word164]
theorem closed133 : ¬ possible 7 state133 := deadOf (by decide +kernel)

def state134 := [word41, word59, word70, word89, word96, word119, word154, word164]
theorem closed134 : ¬ possible 7 state134 := deadOf (by decide +kernel)

def state135 := [word22, word59, word70, word89, word119, word154, word164]
theorem closed135 : ¬ possible 7 state135 := deadOf (by decide +kernel)

def state136 := [word22, word41, word59, word70, word89, word119, word154, word164]
theorem closed136 : ¬ possible 7 state136 := deadOf (by decide +kernel)

def state137 := [word59, word70, word89, word119, word133, word154, word164]
theorem closed137 : ¬ possible 7 state137 := deadOf (by decide +kernel)

def state138 := [word41, word59, word70, word89, word119, word133, word154, word164]
theorem closed138 : ¬ possible 7 state138 := deadOf (by decide +kernel)

def state139 := [word36, word59, word70, word89, word119, word154, word164]
theorem closed139 : ¬ possible 7 state139 := deadOf (by decide +kernel)

def state140 := [word36, word41, word59, word70, word89, word119, word154, word164]
theorem closed140 : ¬ possible 7 state140 := deadOf (by decide +kernel)

def state141 := [word59, word70, word89, word119, word154, word164, word194]
theorem closed141 : ¬ possible 7 state141 := deadOf (by decide +kernel)

def state142 := [word41, word59, word70, word89, word119, word154, word164, word194]
theorem closed142 : ¬ possible 7 state142 := deadOf (by decide +kernel)

def state143 := [word41, word50, word59, word70, word89, word119, word154, word164]
theorem closed143 : ¬ possible 7 state143 := deadOf (by decide +kernel)

def state144 := [word41, word59, word70, word78, word89, word119, word154, word164]
theorem closed144 : ¬ possible 7 state144 := deadOf (by decide +kernel)

def state145 := [word11, word41, word70, word89, word119, word154, word164]
theorem closed145 : ¬ possible 7 state145 := deadOf (by decide +kernel)

def state146 := [word11, word41, word59, word70, word89, word119, word154, word164]
theorem closed146 : ¬ possible 7 state146 := deadOf (by decide +kernel)

def state147 := [word41, word59, word70, word89, word106, word119, word154, word164]
theorem closed147 : ¬ possible 7 state147 := deadOf (by decide +kernel)

def state148 := [word28, word41, word59, word70, word89, word119, word154, word164]
theorem closed148 : ¬ possible 7 state148 := deadOf (by decide +kernel)

def state149 := [word41, word70, word89, word119, word131, word154, word164]
theorem closed149 : ¬ possible 7 state149 := deadOf (by decide +kernel)

def state150 := [word41, word59, word70, word89, word119, word131, word154, word164]
theorem closed150 : ¬ possible 7 state150 := deadOf (by decide +kernel)

def state151 := [word41, word59, word70, word89, word119, word154, word164, word179]
theorem closed151 : ¬ possible 7 state151 := deadOf (by decide +kernel)

def state152 := [word41, word44, word59, word70, word89, word119, word154, word164]
theorem closed152 : ¬ possible 7 state152 := deadOf (by decide +kernel)

def state153 := [word41, word59, word70, word89, word119, word154, word164, word186]
theorem closed153 : ¬ possible 7 state153 := deadOf (by decide +kernel)

def state154 := [word16, word41, word59, word89, word119, word154, word164]
theorem closed154 : ¬ possible 7 state154 := deadOf (by decide +kernel)

def state155 := [word16, word41, word59, word70, word89, word119, word154, word164]
theorem closed155 : ¬ possible 7 state155 := deadOf (by decide +kernel)

def state156 := [word41, word59, word70, word89, word107, word119, word154, word164]
theorem closed156 : ¬ possible 7 state156 := deadOf (by decide +kernel)

def state157 := [word26, word41, word59, word70, word89, word119, word154, word164]
theorem closed157 : ¬ possible 7 state157 := deadOf (by decide +kernel)

def state158 := [word41, word59, word70, word89, word119, word137, word154, word164]
theorem closed158 : ¬ possible 7 state158 := deadOf (by decide +kernel)

def state159 := [word41, word59, word70, word89, word119, word164, word191]
theorem closed159 : ¬ possible 7 state159 := deadOf (by decide +kernel)

def state160 := [word41, word59, word70, word89, word119, word154, word164, word191]
theorem closed160 : ¬ possible 7 state160 := deadOf (by decide +kernel)

def state161 := [word41, word46, word59, word70, word89, word119, word154, word164]
theorem closed161 : ¬ possible 7 state161 := deadOf (by decide +kernel)

def state162 := [word41, word59, word70, word89, word119, word154, word164, word196]
theorem closed162 : ¬ possible 7 state162 := deadOf (by decide +kernel)

def state163 := [word8, word41, word59, word70, word89, word119, word154, word164]
theorem closed163 : ¬ possible 7 state163 := deadOf (by decide +kernel)

def state164 := [word41, word59, word70, word89, word119, word146, word154, word164]
theorem closed164 : ¬ possible 7 state164 := deadOf (by decide +kernel)

def state165 := [word41, word59, word70, word80, word89, word119, word164]
theorem closed165 : ¬ possible 7 state165 := deadOf (by decide +kernel)

def state166 := [word41, word59, word70, word80, word89, word119, word154, word164]
theorem closed166 : ¬ possible 7 state166 := deadOf (by decide +kernel)

def state167 := [word41, word59, word70, word89, word119, word154, word160, word164]
theorem closed167 : ¬ possible 7 state167 := deadOf (by decide +kernel)

def state168 := [word41, word59, word70, word83, word89, word119, word154, word164]
theorem closed168 : ¬ possible 7 state168 := deadOf (by decide +kernel)

def state169 := [word41, word59, word70, word89, word119, word154, word164, word170]
theorem closed169 : ¬ possible 7 state169 := deadOf (by decide +kernel)

def state170 := [word41, word59, word70, word89, word110, word119, word164]
theorem closed170 : ¬ possible 7 state170 := deadOf (by decide +kernel)

def state171 := [word41, word59, word70, word89, word110, word119, word154, word164]
theorem closed171 : ¬ possible 7 state171 := deadOf (by decide +kernel)

def state172 := [word41, word59, word70, word89, word119, word154, word164, word177]
theorem closed172 : ¬ possible 7 state172 := deadOf (by decide +kernel)

def state173 := [word41, word59, word70, word89, word112, word119, word154, word164]
theorem closed173 : ¬ possible 7 state173 := deadOf (by decide +kernel)

def state174 := [word41, word59, word70, word89, word119, word154, word164, word187]
theorem closed174 : ¬ possible 7 state174 := deadOf (by decide +kernel)

def state175 := [word41, word59, word70, word89, word119, word147, word154, word164]
theorem closed175 : ¬ possible 7 state175 := deadOf (by decide +kernel)

def state176 := [word41, word59, word70, word89, word119, word164, word195]
theorem closed176 : ¬ possible 7 state176 := deadOf (by decide +kernel)

def state177 := [word41, word59, word70, word89, word119, word154, word164, word195]
theorem closed177 : ¬ possible 7 state177 := deadOf (by decide +kernel)

def state178 := [word41, word59, word70, word89, word119, word154, word164]
theorem closed178 : ¬ possible 8 state178 := by
  apply branchDead [state122, state123, state124, state125, state126, state127, state87, state128, state129, state130, state131, state132, state133, state134, state135, state136, state137, state138, state139, state140, state141, state142, state143, state144, state145, state146, state147, state148, state149, state150, state123, state151, state152, state153, state154, state155, state156, state157, state158, state127, state80, state159, state82, state160, state161, state162, state163, state164, state165, state166, state167, state168, state169, state170, state171, state172, state173, state174, state175, state176, state177] (by decide +kernel) (by decide +kernel)
  exact (addDead closed122 (addDead closed123 (addDead closed124 (addDead closed125 (addDead closed126 (addDead closed127 (addDead closed87 (addDead closed128 (addDead closed129 (addDead closed130 (addDead closed131 (addDead closed132 (addDead closed133 (addDead closed134 (addDead closed135 (addDead closed136 (addDead closed137 (addDead closed138 (addDead closed139 (addDead closed140 (addDead closed141 (addDead closed142 (addDead closed143 (addDead closed144 (addDead closed145 (addDead closed146 (addDead closed147 (addDead closed148 (addDead closed149 (addDead closed150 (addDead closed123 (addDead closed151 (addDead closed152 (addDead closed153 (addDead closed154 (addDead closed155 (addDead closed156 (addDead closed157 (addDead closed158 (addDead closed127 (addDead closed80 (addDead closed159 (addDead closed82 (addDead closed160 (addDead closed161 (addDead closed162 (addDead closed163 (addDead closed164 (addDead closed165 (addDead closed166 (addDead closed167 (addDead closed168 (addDead closed169 (addDead closed170 (addDead closed171 (addDead closed172 (addDead closed173 (addDead closed174 (addDead closed175 (addDead closed176 (addDead closed177 (noneDead 7))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def state179 := [word41, word59, word70, word78, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed179 : ¬ possible 8 state179 := deadOf (by decide +kernel)

def state180 := [word59, word70, word89, word119, word154, word164, word201]
theorem closed180 : ¬ possible 8 state180 := deadOf (by decide +kernel)

def state181 := [word59, word70, word78, word89, word119, word154, word164, word201]
theorem closed181 : ¬ possible 8 state181 := deadOf (by decide +kernel)

def state182 := [word48, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed182 : ¬ possible 8 state182 := deadOf (by decide +kernel)

def state183 := [word48, word59, word70, word78, word89, word119, word154, word164]
theorem closed183 : ¬ possible 8 state183 := deadOf (by decide +kernel)

def state184 := [word59, word70, word89, word119, word154, word164, word202]
theorem closed184 : ¬ possible 8 state184 := deadOf (by decide +kernel)

def state185 := [word59, word70, word78, word89, word119, word154, word164, word202]
theorem closed185 : ¬ possible 8 state185 := deadOf (by decide +kernel)

def state186 := [word8, word59, word70, word78, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed186 : ¬ possible 8 state186 := deadOf (by decide +kernel)

def state187 := [word59, word70, word78, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed187 : ¬ possible 8 state187 := deadOf (by decide +kernel)

def state188 := [word59, word70, word78, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed188 : ¬ possible 8 state188 := deadOf (by decide +kernel)

def state189 := [word59, word70, word78, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed189 : ¬ possible 8 state189 := deadOf (by decide +kernel)

def state190 := [word59, word70, word78, word83, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed190 : ¬ possible 8 state190 := deadOf (by decide +kernel)

def state191 := [word59, word70, word78, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed191 : ¬ possible 8 state191 := deadOf (by decide +kernel)

def state192 := [word59, word70, word78, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed192 : ¬ possible 8 state192 := deadOf (by decide +kernel)

def state193 := [word59, word70, word78, word89, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed193 : ¬ possible 8 state193 := deadOf (by decide +kernel)

def state194 := [word59, word70, word78, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed194 : ¬ possible 8 state194 := deadOf (by decide +kernel)

def state195 := [word59, word70, word78, word89, word119, word154, word164, word187]
theorem closed195 : ¬ possible 8 state195 := deadOf (by decide +kernel)

def state196 := [word59, word70, word78, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed196 : ¬ possible 8 state196 := deadOf (by decide +kernel)

def state197 := [word59, word70, word78, word89, word119, word154, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed197 : ¬ possible 8 state197 := deadOf (by decide +kernel)

def state198 := [word59, word70, word78, word89, word119, word154, word164]
theorem closed198 : ¬ possible 9 state198 := by
  apply branchDead [state16, state47, state48, state49, state50, state51, state52, state53, state54, state55, state56, state57, state58, state59, state60, state61, state62, state110, state111, state112, state113, state114, state115, state116, state117, state118, state119, state120, state121, state178, state179, state180, state181, state182, state183, state184, state185, state186, state187, state188, state189, state190, state191, state192, state193, state194, state195, state196, state197] (by decide +kernel) (by decide +kernel)
  exact (addDead closed16 (addDead closed47 (addDead closed48 (addDead closed49 (addDead closed50 (addDead closed51 (addDead closed52 (addDead closed53 (addDead closed54 (addDead closed55 (addDead closed56 (addDead closed57 (addDead closed58 (addDead closed59 (addDead closed60 (addDead closed61 (addDead closed62 (addDead closed110 (addDead closed111 (addDead closed112 (addDead closed113 (addDead closed114 (addDead closed115 (addDead closed116 (addDead closed117 (addDead closed118 (addDead closed119 (addDead closed120 (addDead closed121 (addDead closed178 (addDead closed179 (addDead closed180 (addDead closed181 (addDead closed182 (addDead closed183 (addDead closed184 (addDead closed185 (addDead closed186 (addDead closed187 (addDead closed188 (addDead closed189 (addDead closed190 (addDead closed191 (addDead closed192 (addDead closed193 (addDead closed194 (addDead closed195 (addDead closed196 (addDead closed197 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))))))

def state199 := [word0, word11, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed199 : ¬ possible 8 state199 := deadOf (by decide +kernel)

def state200 := [word59, word70, word76, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed200 : ¬ possible 8 state200 := deadOf (by decide +kernel)

def state201 := [word11, word59, word70, word76, word89, word119, word154, word164]
theorem closed201 : ¬ possible 8 state201 := deadOf (by decide +kernel)

def state202 := [word7, word59, word70, word89, word119, word154, word164]
theorem closed202 : ¬ possible 8 state202 := deadOf (by decide +kernel)

def state203 := [word7, word11, word59, word70, word89, word119, word154, word164]
theorem closed203 : ¬ possible 8 state203 := deadOf (by decide +kernel)

def state204 := [word59, word70, word89, word119, word120, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed204 : ¬ possible 8 state204 := deadOf (by decide +kernel)

def state205 := [word11, word59, word70, word89, word119, word120, word154, word164]
theorem closed205 : ¬ possible 8 state205 := deadOf (by decide +kernel)

def state206 := [word3, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed206 : ¬ possible 8 state206 := deadOf (by decide +kernel)

def state207 := [word3, word11, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed207 : ¬ possible 8 state207 := deadOf (by decide +kernel)

def state208 := [word59, word70, word89, word119, word154, word156, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed208 : ¬ possible 8 state208 := deadOf (by decide +kernel)

def state209 := [word11, word59, word70, word89, word119, word154, word156, word164]
theorem closed209 : ¬ possible 8 state209 := deadOf (by decide +kernel)

def state210 := [word9, word59, word70, word89, word119, word154, word164]
theorem closed210 : ¬ possible 8 state210 := deadOf (by decide +kernel)

def state211 := [word9, word11, word59, word70, word89, word119, word154, word164]
theorem closed211 : ¬ possible 8 state211 := deadOf (by decide +kernel)

def state212 := [word59, word70, word89, word119, word154, word164, word165]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed212 : ¬ possible 8 state212 := deadOf (by decide +kernel)

def state213 := [word11, word59, word70, word89, word119, word154, word164, word165]
theorem closed213 : ¬ possible 8 state213 := deadOf (by decide +kernel)

def state214 := [word11, word70, word89, word106, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed214 : ¬ possible 8 state214 := deadOf (by decide +kernel)

def state215 := [word11, word59, word70, word89, word106, word119, word154, word164]
theorem closed215 : ¬ possible 8 state215 := deadOf (by decide +kernel)

def state216 := [word11, word28, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed216 : ¬ possible 8 state216 := deadOf (by decide +kernel)

def state217 := [word11, word28, word59, word70, word89, word119, word154, word164]
theorem closed217 : ¬ possible 8 state217 := deadOf (by decide +kernel)

def state218 := [word11, word59, word70, word89, word119, word131, word154, word164]
theorem closed218 : ¬ possible 8 state218 := deadOf (by decide +kernel)

def state219 := [word11, word38, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed219 : ¬ possible 8 state219 := deadOf (by decide +kernel)

def state220 := [word11, word38, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed220 : ¬ possible 8 state220 := deadOf (by decide +kernel)

def state221 := [word11, word59, word70, word89, word119, word154, word164, word179]
theorem closed221 : ¬ possible 8 state221 := deadOf (by decide +kernel)

def state222 := [word11, word44, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed222 : ¬ possible 8 state222 := deadOf (by decide +kernel)

def state223 := [word11, word44, word59, word70, word89, word119, word154, word164]
theorem closed223 : ¬ possible 8 state223 := deadOf (by decide +kernel)

def state224 := [word11, word59, word70, word89, word119, word154, word164, word186]
theorem closed224 : ¬ possible 8 state224 := deadOf (by decide +kernel)

def state225 := [word11, word16, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed225 : ¬ possible 8 state225 := deadOf (by decide +kernel)

def state226 := [word11, word59, word70, word89, word107, word119, word154, word164]
theorem closed226 : ¬ possible 8 state226 := deadOf (by decide +kernel)

def state227 := [word11, word26, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed227 : ¬ possible 8 state227 := deadOf (by decide +kernel)

def state228 := [word11, word59, word70, word89, word119, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed228 : ¬ possible 8 state228 := deadOf (by decide +kernel)

def state229 := [word11, word40, word59, word70, word89, word119, word154, word164]
theorem closed229 : ¬ possible 8 state229 := deadOf (by decide +kernel)

def state230 := [word11, word59, word70, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed230 : ¬ possible 8 state230 := deadOf (by decide +kernel)

def state231 := [word11, word46, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed231 : ¬ possible 8 state231 := deadOf (by decide +kernel)

def state232 := [word11, word59, word70, word89, word119, word154, word164, word196]
theorem closed232 : ¬ possible 8 state232 := deadOf (by decide +kernel)

def state233 := [word8, word11, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed233 : ¬ possible 8 state233 := deadOf (by decide +kernel)

def state234 := [word11, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed234 : ¬ possible 8 state234 := deadOf (by decide +kernel)

def state235 := [word11, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed235 : ¬ possible 8 state235 := deadOf (by decide +kernel)

def state236 := [word11, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed236 : ¬ possible 8 state236 := deadOf (by decide +kernel)

def state237 := [word11, word59, word70, word83, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed237 : ¬ possible 8 state237 := deadOf (by decide +kernel)

def state238 := [word11, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed238 : ¬ possible 8 state238 := deadOf (by decide +kernel)

def state239 := [word11, word59, word70, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed239 : ¬ possible 8 state239 := deadOf (by decide +kernel)

def state240 := [word11, word59, word70, word89, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed240 : ¬ possible 8 state240 := deadOf (by decide +kernel)

def state241 := [word11, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed241 : ¬ possible 8 state241 := deadOf (by decide +kernel)

def state242 := [word11, word59, word70, word89, word119, word154, word164, word187]
theorem closed242 : ¬ possible 8 state242 := deadOf (by decide +kernel)

def state243 := [word11, word59, word70, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed243 : ¬ possible 8 state243 := deadOf (by decide +kernel)

def state244 := [word11, word59, word70, word89, word119, word154, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed244 : ¬ possible 8 state244 := deadOf (by decide +kernel)

def state245 := [word11, word59, word70, word89, word119, word154, word164]
theorem closed245 : ¬ possible 9 state245 := by
  apply branchDead [state0, state199, state200, state201, state202, state203, state204, state205, state206, state207, state208, state209, state210, state211, state212, state213, state17, state47, state48, state214, state215, state216, state217, state218, state219, state220, state221, state222, state223, state224, state225, state226, state227, state228, state229, state230, state231, state232, state233, state234, state235, state236, state237, state238, state239, state240, state241, state242, state243, state244] (by decide +kernel) (by decide +kernel)
  exact (addDead closed0 (addDead closed199 (addDead closed200 (addDead closed201 (addDead closed202 (addDead closed203 (addDead closed204 (addDead closed205 (addDead closed206 (addDead closed207 (addDead closed208 (addDead closed209 (addDead closed210 (addDead closed211 (addDead closed212 (addDead closed213 (addDead closed17 (addDead closed47 (addDead closed48 (addDead closed214 (addDead closed215 (addDead closed216 (addDead closed217 (addDead closed218 (addDead closed219 (addDead closed220 (addDead closed221 (addDead closed222 (addDead closed223 (addDead closed224 (addDead closed225 (addDead closed226 (addDead closed227 (addDead closed228 (addDead closed229 (addDead closed230 (addDead closed231 (addDead closed232 (addDead closed233 (addDead closed234 (addDead closed235 (addDead closed236 (addDead closed237 (addDead closed238 (addDead closed239 (addDead closed240 (addDead closed241 (addDead closed242 (addDead closed243 (addDead closed244 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))))

def state246 := [word28, word59, word70, word89, word106, word119, word154, word164]
theorem closed246 : ¬ possible 8 state246 := deadOf (by decide +kernel)

def state247 := [word70, word89, word106, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed247 : ¬ possible 8 state247 := deadOf (by decide +kernel)

def state248 := [word59, word70, word89, word106, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed248 : ¬ possible 8 state248 := deadOf (by decide +kernel)

def state249 := [word38, word59, word70, word89, word106, word119, word154, word164]
theorem closed249 : ¬ possible 8 state249 := deadOf (by decide +kernel)

def state250 := [word59, word70, word89, word106, word119, word154, word164, word179]
theorem closed250 : ¬ possible 8 state250 := deadOf (by decide +kernel)

def state251 := [word44, word59, word70, word89, word106, word119, word154, word164]
theorem closed251 : ¬ possible 8 state251 := deadOf (by decide +kernel)

def state252 := [word59, word70, word89, word106, word119, word154, word164, word186]
theorem closed252 : ¬ possible 8 state252 := deadOf (by decide +kernel)

def state253 := [word16, word59, word70, word89, word106, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed253 : ¬ possible 8 state253 := deadOf (by decide +kernel)

def state254 := [word59, word70, word89, word106, word107, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed254 : ¬ possible 8 state254 := deadOf (by decide +kernel)

def state255 := [word59, word68, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed255 : ¬ possible 8 state255 := deadOf (by decide +kernel)

def state256 := [word59, word68, word70, word89, word106, word119, word154, word164]
theorem closed256 : ¬ possible 8 state256 := deadOf (by decide +kernel)

def state257 := [word59, word70, word89, word106, word108, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed257 : ¬ possible 8 state257 := deadOf (by decide +kernel)

def state258 := [word26, word59, word70, word89, word106, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed258 : ¬ possible 8 state258 := deadOf (by decide +kernel)

def state259 := [word59, word70, word89, word106, word119, word137, word154, word164]
theorem closed259 : ¬ possible 8 state259 := deadOf (by decide +kernel)

def state260 := [word40, word59, word70, word89, word106, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed260 : ¬ possible 8 state260 := deadOf (by decide +kernel)

def state261 := [word59, word70, word89, word106, word119, word154, word164, word191]
theorem closed261 : ¬ possible 8 state261 := deadOf (by decide +kernel)

def state262 := [word46, word59, word70, word89, word106, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed262 : ¬ possible 8 state262 := deadOf (by decide +kernel)

def state263 := [word59, word70, word89, word106, word119, word154, word164, word196]
theorem closed263 : ¬ possible 8 state263 := deadOf (by decide +kernel)

def state264 := [word8, word59, word70, word89, word106, word119, word154, word164]
theorem closed264 : ¬ possible 8 state264 := deadOf (by decide +kernel)

def state265 := [word59, word70, word89, word106, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed265 : ¬ possible 8 state265 := deadOf (by decide +kernel)

def state266 := [word59, word70, word80, word89, word106, word119, word154, word164]
theorem closed266 : ¬ possible 8 state266 := deadOf (by decide +kernel)

def state267 := [word59, word70, word89, word106, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed267 : ¬ possible 8 state267 := deadOf (by decide +kernel)

def state268 := [word59, word70, word83, word89, word106, word119, word154, word164]
theorem closed268 : ¬ possible 8 state268 := deadOf (by decide +kernel)

def state269 := [word59, word70, word89, word106, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed269 : ¬ possible 8 state269 := deadOf (by decide +kernel)

def state270 := [word29, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed270 : ¬ possible 8 state270 := deadOf (by decide +kernel)

def state271 := [word29, word59, word70, word89, word106, word119, word154, word164]
theorem closed271 : ¬ possible 8 state271 := deadOf (by decide +kernel)

def state272 := [word59, word70, word89, word92, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed272 : ¬ possible 8 state272 := deadOf (by decide +kernel)

def state273 := [word59, word70, word89, word92, word106, word119, word154, word164]
theorem closed273 : ¬ possible 8 state273 := deadOf (by decide +kernel)

def state274 := [word59, word70, word89, word97, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed274 : ¬ possible 8 state274 := deadOf (by decide +kernel)

def state275 := [word59, word70, word89, word97, word106, word119, word154, word164]
theorem closed275 : ¬ possible 8 state275 := deadOf (by decide +kernel)

def state276 := [word59, word70, word89, word106, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed276 : ¬ possible 8 state276 := deadOf (by decide +kernel)

def state277 := [word59, word70, word89, word106, word119, word154, word164, word177]
theorem closed277 : ¬ possible 8 state277 := deadOf (by decide +kernel)

def state278 := [word59, word70, word89, word106, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed278 : ¬ possible 8 state278 := deadOf (by decide +kernel)

def state279 := [word59, word70, word89, word106, word119, word154, word164, word187]
theorem closed279 : ¬ possible 8 state279 := deadOf (by decide +kernel)

def state280 := [word59, word70, word89, word106, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed280 : ¬ possible 8 state280 := deadOf (by decide +kernel)

def state281 := [word59, word70, word89, word106, word119, word154, word164, word195]
theorem closed281 : ¬ possible 8 state281 := deadOf (by decide +kernel)

def state282 := [word59, word70, word89, word106, word119, word154, word164]
theorem closed282 : ¬ possible 9 state282 := by
  apply branchDead [state18, state49, state214, state215, state246, state247, state248, state249, state250, state251, state252, state253, state254, state255, state256, state116, state257, state258, state259, state260, state261, state262, state263, state264, state265, state266, state267, state268, state269, state270, state271, state272, state273, state274, state275, state276, state277, state278, state279, state280, state281] (by decide +kernel) (by decide +kernel)
  exact (addDead closed18 (addDead closed49 (addDead closed214 (addDead closed215 (addDead closed246 (addDead closed247 (addDead closed248 (addDead closed249 (addDead closed250 (addDead closed251 (addDead closed252 (addDead closed253 (addDead closed254 (addDead closed255 (addDead closed256 (addDead closed116 (addDead closed257 (addDead closed258 (addDead closed259 (addDead closed260 (addDead closed261 (addDead closed262 (addDead closed263 (addDead closed264 (addDead closed265 (addDead closed266 (addDead closed267 (addDead closed268 (addDead closed269 (addDead closed270 (addDead closed271 (addDead closed272 (addDead closed273 (addDead closed274 (addDead closed275 (addDead closed276 (addDead closed277 (addDead closed278 (addDead closed279 (addDead closed280 (addDead closed281 (noneDead 8))))))))))))))))))))))))))))))))))))))))))

def state283 := [word25, word28, word59, word70, word89, word119, word154, word164]
theorem closed283 : ¬ possible 8 state283 := deadOf (by decide +kernel)

def state284 := [word59, word70, word73, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed284 : ¬ possible 8 state284 := deadOf (by decide +kernel)

def state285 := [word28, word59, word70, word73, word89, word119, word154, word164]
theorem closed285 : ¬ possible 8 state285 := deadOf (by decide +kernel)

def state286 := [word7, word28, word59, word70, word89, word119, word154, word164]
theorem closed286 : ¬ possible 8 state286 := deadOf (by decide +kernel)

def state287 := [word59, word70, word89, word90, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed287 : ¬ possible 8 state287 := deadOf (by decide +kernel)

def state288 := [word28, word59, word70, word89, word90, word119, word154, word164]
theorem closed288 : ¬ possible 8 state288 := deadOf (by decide +kernel)

def state289 := [word20, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed289 : ¬ possible 8 state289 := deadOf (by decide +kernel)

def state290 := [word20, word28, word59, word70, word89, word119, word154, word164]
theorem closed290 : ¬ possible 8 state290 := deadOf (by decide +kernel)

def state291 := [word59, word70, word89, word119, word154, word164, word176]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed291 : ¬ possible 8 state291 := deadOf (by decide +kernel)

def state292 := [word28, word59, word70, word89, word119, word154, word164, word176]
theorem closed292 : ¬ possible 8 state292 := deadOf (by decide +kernel)

def state293 := [word23, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed293 : ¬ possible 8 state293 := deadOf (by decide +kernel)

def state294 := [word23, word28, word59, word70, word89, word119, word154, word164]
theorem closed294 : ¬ possible 8 state294 := deadOf (by decide +kernel)

def state295 := [word59, word70, word89, word119, word154, word164, word185]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed295 : ¬ possible 8 state295 := deadOf (by decide +kernel)

def state296 := [word28, word59, word70, word89, word119, word154, word164, word185]
theorem closed296 : ¬ possible 8 state296 := deadOf (by decide +kernel)

def state297 := [word28, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed297 : ¬ possible 8 state297 := deadOf (by decide +kernel)

def state298 := [word28, word59, word70, word89, word119, word131, word154, word164]
theorem closed298 : ¬ possible 8 state298 := deadOf (by decide +kernel)

def state299 := [word28, word38, word59, word70, word89, word119, word154, word164]
theorem closed299 : ¬ possible 8 state299 := deadOf (by decide +kernel)

def state300 := [word28, word59, word70, word89, word119, word154, word164, word179]
theorem closed300 : ¬ possible 8 state300 := deadOf (by decide +kernel)

def state301 := [word28, word44, word59, word70, word89, word119, word154, word164]
theorem closed301 : ¬ possible 8 state301 := deadOf (by decide +kernel)

def state302 := [word28, word59, word70, word89, word119, word154, word164, word186]
theorem closed302 : ¬ possible 8 state302 := deadOf (by decide +kernel)

def state303 := [word16, word28, word59, word70, word89, word119, word154, word164]
theorem closed303 : ¬ possible 8 state303 := deadOf (by decide +kernel)

def state304 := [word28, word59, word70, word89, word107, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed304 : ¬ possible 8 state304 := deadOf (by decide +kernel)

def state305 := [word26, word28, word59, word70, word89, word119, word154, word164]
theorem closed305 : ¬ possible 8 state305 := deadOf (by decide +kernel)

def state306 := [word28, word59, word70, word89, word119, word137, word154, word164]
theorem closed306 : ¬ possible 8 state306 := deadOf (by decide +kernel)

def state307 := [word28, word40, word59, word70, word89, word119, word154, word164]
theorem closed307 : ¬ possible 8 state307 := deadOf (by decide +kernel)

def state308 := [word28, word59, word70, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed308 : ¬ possible 8 state308 := deadOf (by decide +kernel)

def state309 := [word28, word46, word59, word70, word89, word119, word154, word164]
theorem closed309 : ¬ possible 8 state309 := deadOf (by decide +kernel)

def state310 := [word28, word59, word70, word89, word119, word154, word164, word196]
theorem closed310 : ¬ possible 8 state310 := deadOf (by decide +kernel)

def state311 := [word8, word28, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed311 : ¬ possible 8 state311 := deadOf (by decide +kernel)

def state312 := [word28, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed312 : ¬ possible 8 state312 := deadOf (by decide +kernel)

def state313 := [word28, word59, word70, word80, word89, word119, word154, word164]
theorem closed313 : ¬ possible 8 state313 := deadOf (by decide +kernel)

def state314 := [word28, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed314 : ¬ possible 8 state314 := deadOf (by decide +kernel)

def state315 := [word28, word59, word70, word83, word89, word119, word154, word164]
theorem closed315 : ¬ possible 8 state315 := deadOf (by decide +kernel)

def state316 := [word28, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed316 : ¬ possible 8 state316 := deadOf (by decide +kernel)

def state317 := [word28, word59, word70, word89, word110, word119, word154, word164]
theorem closed317 : ¬ possible 8 state317 := deadOf (by decide +kernel)

def state318 := [word28, word59, word70, word89, word119, word154, word164, word177]
theorem closed318 : ¬ possible 8 state318 := deadOf (by decide +kernel)

def state319 := [word28, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed319 : ¬ possible 8 state319 := deadOf (by decide +kernel)

def state320 := [word28, word59, word70, word89, word119, word154, word164, word187]
theorem closed320 : ¬ possible 8 state320 := deadOf (by decide +kernel)

def state321 := [word28, word59, word70, word89, word119, word147, word154, word164]
theorem closed321 : ¬ possible 8 state321 := deadOf (by decide +kernel)

def state322 := [word28, word59, word70, word89, word119, word154, word164, word195]
theorem closed322 : ¬ possible 8 state322 := deadOf (by decide +kernel)

def state323 := [word28, word59, word70, word89, word119, word154, word164]
theorem closed323 : ¬ possible 9 state323 := by
  apply branchDead [state4, state283, state284, state285, state202, state286, state287, state288, state289, state290, state291, state292, state293, state294, state295, state296, state19, state50, state216, state217, state246, state297, state298, state299, state300, state301, state302, state303, state304, state305, state306, state307, state308, state309, state310, state311, state312, state313, state314, state315, state316, state317, state318, state319, state320, state321, state322] (by decide +kernel) (by decide +kernel)
  exact (addDead closed4 (addDead closed283 (addDead closed284 (addDead closed285 (addDead closed202 (addDead closed286 (addDead closed287 (addDead closed288 (addDead closed289 (addDead closed290 (addDead closed291 (addDead closed292 (addDead closed293 (addDead closed294 (addDead closed295 (addDead closed296 (addDead closed19 (addDead closed50 (addDead closed216 (addDead closed217 (addDead closed246 (addDead closed297 (addDead closed298 (addDead closed299 (addDead closed300 (addDead closed301 (addDead closed302 (addDead closed303 (addDead closed304 (addDead closed305 (addDead closed306 (addDead closed307 (addDead closed308 (addDead closed309 (addDead closed310 (addDead closed311 (addDead closed312 (addDead closed313 (addDead closed314 (addDead closed315 (addDead closed316 (addDead closed317 (addDead closed318 (addDead closed319 (addDead closed320 (addDead closed321 (addDead closed322 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))))

def state324 := [word38, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed324 : ¬ possible 8 state324 := deadOf (by decide +kernel)

def state325 := [word38, word59, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed325 : ¬ possible 8 state325 := deadOf (by decide +kernel)

def state326 := [word59, word70, word89, word119, word131, word154, word164, word179]
theorem closed326 : ¬ possible 8 state326 := deadOf (by decide +kernel)

def state327 := [word44, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed327 : ¬ possible 8 state327 := deadOf (by decide +kernel)

def state328 := [word44, word59, word70, word89, word119, word131, word154, word164]
theorem closed328 : ¬ possible 8 state328 := deadOf (by decide +kernel)

def state329 := [word59, word70, word89, word119, word131, word154, word164, word186]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed329 : ¬ possible 8 state329 := deadOf (by decide +kernel)

def state330 := [word16, word59, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed330 : ¬ possible 8 state330 := deadOf (by decide +kernel)

def state331 := [word59, word70, word89, word107, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed331 : ¬ possible 8 state331 := deadOf (by decide +kernel)

def state332 := [word26, word59, word70, word89, word119, word131, word154, word164]
theorem closed332 : ¬ possible 8 state332 := deadOf (by decide +kernel)

def state333 := [word59, word70, word89, word119, word131, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed333 : ¬ possible 8 state333 := deadOf (by decide +kernel)

def state334 := [word52, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed334 : ¬ possible 8 state334 := deadOf (by decide +kernel)

def state335 := [word52, word59, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed335 : ¬ possible 8 state335 := deadOf (by decide +kernel)

def state336 := [word59, word70, word89, word119, word131, word139, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed336 : ¬ possible 8 state336 := deadOf (by decide +kernel)

def state337 := [word40, word59, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed337 : ¬ possible 8 state337 := deadOf (by decide +kernel)

def state338 := [word59, word70, word89, word119, word131, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed338 : ¬ possible 8 state338 := deadOf (by decide +kernel)

def state339 := [word46, word59, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed339 : ¬ possible 8 state339 := deadOf (by decide +kernel)

def state340 := [word59, word70, word89, word119, word131, word154, word164, word196]
theorem closed340 : ¬ possible 8 state340 := deadOf (by decide +kernel)

def state341 := [word8, word59, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed341 : ¬ possible 8 state341 := deadOf (by decide +kernel)

def state342 := [word59, word70, word89, word119, word131, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed342 : ¬ possible 8 state342 := deadOf (by decide +kernel)

def state343 := [word11, word59, word70, word89, word119, word154, word164]
theorem closed343 : ¬ possible 7 state343 := deadOf (by decide +kernel)

def state344 := [word11, word12, word59, word70, word89, word119, word154, word164]
theorem closed344 : ¬ possible 7 state344 := deadOf (by decide +kernel)

def state345 := [word60, word70, word89, word119, word154, word164]
theorem closed345 : ¬ possible 7 state345 := deadOf (by decide +kernel)

def state346 := [word12, word60, word70, word89, word119, word154, word164]
theorem closed346 : ¬ possible 7 state346 := deadOf (by decide +kernel)

def state347 := [word59, word60, word70, word89, word119, word154, word164]
theorem closed347 : ¬ possible 7 state347 := deadOf (by decide +kernel)

def state348 := [word12, word59, word60, word70, word89, word119, word154, word164]
theorem closed348 : ¬ possible 7 state348 := deadOf (by decide +kernel)

def state349 := [word6, word59, word70, word89, word119, word154, word164]
theorem closed349 : ¬ possible 7 state349 := deadOf (by decide +kernel)

def state350 := [word6, word12, word59, word70, word89, word119, word154, word164]
theorem closed350 : ¬ possible 7 state350 := deadOf (by decide +kernel)

def state351 := [word59, word70, word77, word89, word119, word154, word164]
theorem closed351 : ¬ possible 7 state351 := deadOf (by decide +kernel)

def state352 := [word12, word59, word70, word77, word89, word119, word154, word164]
theorem closed352 : ¬ possible 7 state352 := deadOf (by decide +kernel)

def state353 := [word8, word59, word70, word89, word119, word154, word164]
theorem closed353 : ¬ possible 7 state353 := deadOf (by decide +kernel)

def state354 := [word8, word12, word59, word70, word89, word119, word154, word164]
theorem closed354 : ¬ possible 7 state354 := deadOf (by decide +kernel)

def state355 := [word59, word70, word89, word119, word120, word154, word164]
theorem closed355 : ¬ possible 7 state355 := deadOf (by decide +kernel)

def state356 := [word12, word59, word70, word89, word119, word120, word154, word164]
theorem closed356 : ¬ possible 7 state356 := deadOf (by decide +kernel)

def state357 := [word4, word59, word70, word89, word119, word154, word164]
theorem closed357 : ¬ possible 7 state357 := deadOf (by decide +kernel)

def state358 := [word4, word12, word59, word70, word89, word119, word154, word164]
theorem closed358 : ¬ possible 7 state358 := deadOf (by decide +kernel)

def state359 := [word59, word70, word89, word119, word154, word157, word164]
theorem closed359 : ¬ possible 7 state359 := deadOf (by decide +kernel)

def state360 := [word12, word59, word70, word89, word119, word154, word157, word164]
theorem closed360 : ¬ possible 7 state360 := deadOf (by decide +kernel)

def state361 := [word10, word59, word70, word89, word119, word154, word164]
theorem closed361 : ¬ possible 7 state361 := deadOf (by decide +kernel)

def state362 := [word10, word12, word59, word70, word89, word119, word154, word164]
theorem closed362 : ¬ possible 7 state362 := deadOf (by decide +kernel)

def state363 := [word59, word70, word89, word119, word154, word164, word167]
theorem closed363 : ¬ possible 7 state363 := deadOf (by decide +kernel)

def state364 := [word12, word59, word70, word89, word119, word154, word164, word167]
theorem closed364 : ¬ possible 7 state364 := deadOf (by decide +kernel)

def state365 := [word12, word50, word59, word70, word89, word119, word154, word164]
theorem closed365 : ¬ possible 7 state365 := deadOf (by decide +kernel)

def state366 := [word12, word70, word78, word89, word119, word154, word164]
theorem closed366 : ¬ possible 7 state366 := deadOf (by decide +kernel)

def state367 := [word12, word59, word70, word78, word89, word119, word154, word164]
theorem closed367 : ¬ possible 7 state367 := deadOf (by decide +kernel)

def state368 := [word12, word70, word89, word106, word119, word154, word164]
theorem closed368 : ¬ possible 7 state368 := deadOf (by decide +kernel)

def state369 := [word12, word59, word70, word89, word106, word119, word154, word164]
theorem closed369 : ¬ possible 7 state369 := deadOf (by decide +kernel)

def state370 := [word12, word28, word70, word89, word119, word154, word164]
theorem closed370 : ¬ possible 7 state370 := deadOf (by decide +kernel)

def state371 := [word12, word28, word59, word70, word89, word119, word154, word164]
theorem closed371 : ¬ possible 7 state371 := deadOf (by decide +kernel)

def state372 := [word12, word59, word70, word89, word119, word131, word154, word164]
theorem closed372 : ¬ possible 7 state372 := deadOf (by decide +kernel)

def state373 := [word12, word38, word70, word89, word119, word154, word164]
theorem closed373 : ¬ possible 7 state373 := deadOf (by decide +kernel)

def state374 := [word12, word38, word59, word70, word89, word119, word154, word164]
theorem closed374 : ¬ possible 7 state374 := deadOf (by decide +kernel)

def state375 := [word12, word59, word70, word89, word119, word154, word164, word179]
theorem closed375 : ¬ possible 7 state375 := deadOf (by decide +kernel)

def state376 := [word12, word44, word70, word89, word119, word154, word164]
theorem closed376 : ¬ possible 7 state376 := deadOf (by decide +kernel)

def state377 := [word12, word44, word59, word70, word89, word119, word154, word164]
theorem closed377 : ¬ possible 7 state377 := deadOf (by decide +kernel)

def state378 := [word12, word59, word70, word89, word119, word154, word164, word186]
theorem closed378 : ¬ possible 7 state378 := deadOf (by decide +kernel)

def state379 := [word12, word16, word59, word70, word119, word154, word164]
theorem closed379 : ¬ possible 7 state379 := deadOf (by decide +kernel)

def state380 := [word12, word16, word59, word70, word89, word119, word154, word164]
theorem closed380 : ¬ possible 7 state380 := deadOf (by decide +kernel)

def state381 := [word12, word59, word70, word89, word107, word119, word154, word164]
theorem closed381 : ¬ possible 7 state381 := deadOf (by decide +kernel)

def state382 := [word12, word26, word59, word70, word89, word119, word154, word164]
theorem closed382 : ¬ possible 7 state382 := deadOf (by decide +kernel)

def state383 := [word12, word59, word70, word89, word119, word137, word154, word164]
theorem closed383 : ¬ possible 7 state383 := deadOf (by decide +kernel)

def state384 := [word12, word40, word59, word70, word89, word119, word154, word164]
theorem closed384 : ¬ possible 7 state384 := deadOf (by decide +kernel)

def state385 := [word12, word59, word70, word89, word119, word154, word164, word191]
theorem closed385 : ¬ possible 7 state385 := deadOf (by decide +kernel)

def state386 := [word12, word46, word59, word70, word89, word119, word154, word164]
theorem closed386 : ¬ possible 7 state386 := deadOf (by decide +kernel)

def state387 := [word12, word59, word70, word89, word119, word154, word164, word196]
theorem closed387 : ¬ possible 7 state387 := deadOf (by decide +kernel)

def state388 := [word12, word59, word70, word119, word146, word154, word164]
theorem closed388 : ¬ possible 7 state388 := deadOf (by decide +kernel)

def state389 := [word12, word59, word70, word89, word119, word146, word154, word164]
theorem closed389 : ¬ possible 7 state389 := deadOf (by decide +kernel)

def state390 := [word12, word59, word70, word80, word119, word154, word164]
theorem closed390 : ¬ possible 7 state390 := deadOf (by decide +kernel)

def state391 := [word12, word59, word70, word80, word89, word119, word154, word164]
theorem closed391 : ¬ possible 7 state391 := deadOf (by decide +kernel)

def state392 := [word12, word59, word70, word89, word119, word154, word160, word164]
theorem closed392 : ¬ possible 7 state392 := deadOf (by decide +kernel)

def state393 := [word12, word59, word70, word83, word119, word154, word164]
theorem closed393 : ¬ possible 7 state393 := deadOf (by decide +kernel)

def state394 := [word12, word59, word70, word83, word89, word119, word154, word164]
theorem closed394 : ¬ possible 7 state394 := deadOf (by decide +kernel)

def state395 := [word12, word59, word70, word89, word119, word154, word164, word170]
theorem closed395 : ¬ possible 7 state395 := deadOf (by decide +kernel)

def state396 := [word12, word59, word70, word89, word110, word119, word154, word164]
theorem closed396 : ¬ possible 7 state396 := deadOf (by decide +kernel)

def state397 := [word12, word59, word70, word89, word119, word154, word164, word177]
theorem closed397 : ¬ possible 7 state397 := deadOf (by decide +kernel)

def state398 := [word12, word59, word70, word89, word112, word154, word164]
theorem closed398 : ¬ possible 7 state398 := deadOf (by decide +kernel)

def state399 := [word12, word59, word70, word89, word112, word119, word154, word164]
theorem closed399 : ¬ possible 7 state399 := deadOf (by decide +kernel)

def state400 := [word12, word59, word70, word89, word119, word154, word164, word187]
theorem closed400 : ¬ possible 7 state400 := deadOf (by decide +kernel)

def state401 := [word12, word59, word70, word89, word119, word147, word154, word164]
theorem closed401 : ¬ possible 7 state401 := deadOf (by decide +kernel)

def state402 := [word12, word59, word70, word89, word119, word154, word164, word195]
theorem closed402 : ¬ possible 7 state402 := deadOf (by decide +kernel)

def state403 := [word12, word59, word70, word89, word119, word154, word164]
theorem closed403 : ¬ possible 8 state403 := by
  apply branchDead [state343, state344, state345, state346, state347, state348, state349, state350, state351, state352, state353, state354, state355, state356, state357, state358, state359, state360, state361, state362, state363, state364, state365, state366, state367, state344, state368, state369, state370, state371, state372, state373, state374, state375, state376, state377, state378, state379, state380, state381, state382, state383, state384, state385, state386, state387, state354, state388, state389, state390, state391, state392, state393, state394, state395, state396, state397, state398, state399, state400, state401, state402] (by decide +kernel) (by decide +kernel)
  exact (addDead closed343 (addDead closed344 (addDead closed345 (addDead closed346 (addDead closed347 (addDead closed348 (addDead closed349 (addDead closed350 (addDead closed351 (addDead closed352 (addDead closed353 (addDead closed354 (addDead closed355 (addDead closed356 (addDead closed357 (addDead closed358 (addDead closed359 (addDead closed360 (addDead closed361 (addDead closed362 (addDead closed363 (addDead closed364 (addDead closed365 (addDead closed366 (addDead closed367 (addDead closed344 (addDead closed368 (addDead closed369 (addDead closed370 (addDead closed371 (addDead closed372 (addDead closed373 (addDead closed374 (addDead closed375 (addDead closed376 (addDead closed377 (addDead closed378 (addDead closed379 (addDead closed380 (addDead closed381 (addDead closed382 (addDead closed383 (addDead closed384 (addDead closed385 (addDead closed386 (addDead closed387 (addDead closed354 (addDead closed388 (addDead closed389 (addDead closed390 (addDead closed391 (addDead closed392 (addDead closed393 (addDead closed394 (addDead closed395 (addDead closed396 (addDead closed397 (addDead closed398 (addDead closed399 (addDead closed400 (addDead closed401 (addDead closed402 (noneDead 7)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def state404 := [word12, word59, word70, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed404 : ¬ possible 8 state404 := deadOf (by decide +kernel)

def state405 := [word59, word70, word80, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed405 : ¬ possible 8 state405 := deadOf (by decide +kernel)

def state406 := [word59, word70, word89, word119, word131, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed406 : ¬ possible 8 state406 := deadOf (by decide +kernel)

def state407 := [word59, word70, word83, word89, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed407 : ¬ possible 8 state407 := deadOf (by decide +kernel)

def state408 := [word59, word70, word89, word119, word131, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed408 : ¬ possible 8 state408 := deadOf (by decide +kernel)

def state409 := [word59, word70, word89, word110, word119, word131, word154, word164]
theorem closed409 : ¬ possible 8 state409 := deadOf (by decide +kernel)

def state410 := [word59, word70, word89, word119, word131, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed410 : ¬ possible 8 state410 := deadOf (by decide +kernel)

def state411 := [word59, word70, word89, word112, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed411 : ¬ possible 8 state411 := deadOf (by decide +kernel)

def state412 := [word59, word70, word89, word112, word119, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed412 : ¬ possible 8 state412 := deadOf (by decide +kernel)

def state413 := [word59, word70, word89, word119, word131, word154, word164, word187]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed413 : ¬ possible 8 state413 := deadOf (by decide +kernel)

def state414 := [word59, word70, word89, word119, word122, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed414 : ¬ possible 8 state414 := deadOf (by decide +kernel)

def state415 := [word59, word70, word89, word119, word122, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed415 : ¬ possible 8 state415 := deadOf (by decide +kernel)

def state416 := [word59, word70, word89, word119, word154, word164, word180]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed416 : ¬ possible 8 state416 := deadOf (by decide +kernel)

def state417 := [word59, word70, word89, word119, word131, word154, word164, word180]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed417 : ¬ possible 8 state417 := deadOf (by decide +kernel)

def state418 := [word59, word70, word89, word119, word124, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed418 : ¬ possible 8 state418 := deadOf (by decide +kernel)

def state419 := [word59, word70, word89, word119, word124, word131, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed419 : ¬ possible 8 state419 := deadOf (by decide +kernel)

def state420 := [word59, word70, word89, word119, word154, word164, word188]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed420 : ¬ possible 8 state420 := deadOf (by decide +kernel)

def state421 := [word59, word70, word89, word119, word131, word154, word164, word188]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed421 : ¬ possible 8 state421 := deadOf (by decide +kernel)

def state422 := [word59, word70, word89, word119, word131, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed422 : ¬ possible 8 state422 := deadOf (by decide +kernel)

def state423 := [word59, word70, word89, word119, word131, word154, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed423 : ¬ possible 8 state423 := deadOf (by decide +kernel)

def state424 := [word59, word70, word89, word119, word131, word154, word164]
theorem closed424 : ¬ possible 9 state424 := by
  apply branchDead [state20, state51, state52, state218, state247, state248, state297, state298, state324, state325, state326, state327, state328, state329, state330, state331, state332, state333, state334, state335, state120, state336, state337, state338, state339, state340, state341, state342, state403, state404, state405, state406, state407, state408, state409, state410, state411, state412, state413, state414, state415, state416, state417, state418, state419, state420, state421, state422, state423] (by decide +kernel) (by decide +kernel)
  exact (addDead closed20 (addDead closed51 (addDead closed52 (addDead closed218 (addDead closed247 (addDead closed248 (addDead closed297 (addDead closed298 (addDead closed324 (addDead closed325 (addDead closed326 (addDead closed327 (addDead closed328 (addDead closed329 (addDead closed330 (addDead closed331 (addDead closed332 (addDead closed333 (addDead closed334 (addDead closed335 (addDead closed120 (addDead closed336 (addDead closed337 (addDead closed338 (addDead closed339 (addDead closed340 (addDead closed341 (addDead closed342 (addDead closed403 (addDead closed404 (addDead closed405 (addDead closed406 (addDead closed407 (addDead closed408 (addDead closed409 (addDead closed410 (addDead closed411 (addDead closed412 (addDead closed413 (addDead closed414 (addDead closed415 (addDead closed416 (addDead closed417 (addDead closed418 (addDead closed419 (addDead closed420 (addDead closed421 (addDead closed422 (addDead closed423 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))))))

def state425 := [word37, word38, word59, word70, word89, word119, word154, word164]
theorem closed425 : ¬ possible 8 state425 := deadOf (by decide +kernel)

def state426 := [word51, word71, word89, word119, word154, word164]
theorem closed426 : ¬ possible 7 state426 := deadOf (by decide +kernel)

def state427 := [word51, word59, word71, word89, word119, word154, word164]
theorem closed427 : ¬ possible 7 state427 := deadOf (by decide +kernel)

def state428 := [word11, word71, word89, word119, word154, word164]
theorem closed428 : ¬ possible 7 state428 := deadOf (by decide +kernel)

def state429 := [word11, word59, word71, word89, word119, word154, word164]
theorem closed429 : ¬ possible 7 state429 := deadOf (by decide +kernel)

def state430 := [word59, word71, word89, word106, word119, word154, word164]
theorem closed430 : ¬ possible 7 state430 := deadOf (by decide +kernel)

def state431 := [word28, word59, word71, word89, word119, word154, word164]
theorem closed431 : ¬ possible 7 state431 := deadOf (by decide +kernel)

def state432 := [word71, word89, word119, word131, word154, word164]
theorem closed432 : ¬ possible 7 state432 := deadOf (by decide +kernel)

def state433 := [word59, word71, word89, word119, word131, word154, word164]
theorem closed433 : ¬ possible 7 state433 := deadOf (by decide +kernel)

def state434 := [word38, word59, word71, word89, word119, word154, word164]
theorem closed434 : ¬ possible 7 state434 := deadOf (by decide +kernel)

def state435 := [word59, word71, word89, word119, word154, word164, word179]
theorem closed435 : ¬ possible 7 state435 := deadOf (by decide +kernel)

def state436 := [word44, word59, word71, word89, word119, word154, word164]
theorem closed436 : ¬ possible 7 state436 := deadOf (by decide +kernel)

def state437 := [word59, word71, word89, word119, word154, word164, word186]
theorem closed437 : ¬ possible 7 state437 := deadOf (by decide +kernel)

def state438 := [word17, word59, word71, word89, word119, word154, word164]
theorem closed438 : ¬ possible 7 state438 := deadOf (by decide +kernel)

def state439 := [word59, word71, word89, word108, word119, word154, word164]
theorem closed439 : ¬ possible 7 state439 := deadOf (by decide +kernel)

def state440 := [word27, word59, word71, word89, word119, word154, word164]
theorem closed440 : ¬ possible 7 state440 := deadOf (by decide +kernel)

def state441 := [word59, word71, word89, word119, word138, word154, word164]
theorem closed441 : ¬ possible 7 state441 := deadOf (by decide +kernel)

def state442 := [word47, word59, word71, word89, word119, word154, word164]
theorem closed442 : ¬ possible 7 state442 := deadOf (by decide +kernel)

def state443 := [word59, word71, word89, word119, word154, word164, word197]
theorem closed443 : ¬ possible 7 state443 := deadOf (by decide +kernel)

def state444 := [word8, word59, word71, word89, word119, word154, word164]
theorem closed444 : ¬ possible 7 state444 := deadOf (by decide +kernel)

def state445 := [word59, word71, word89, word119, word146, word154, word164]
theorem closed445 : ¬ possible 7 state445 := deadOf (by decide +kernel)

def state446 := [word59, word71, word80, word89, word119, word154, word164]
theorem closed446 : ¬ possible 7 state446 := deadOf (by decide +kernel)

def state447 := [word59, word71, word89, word119, word154, word160, word164]
theorem closed447 : ¬ possible 7 state447 := deadOf (by decide +kernel)

def state448 := [word59, word71, word83, word89, word119, word154, word164]
theorem closed448 : ¬ possible 7 state448 := deadOf (by decide +kernel)

def state449 := [word59, word71, word89, word119, word154, word164, word170]
theorem closed449 : ¬ possible 7 state449 := deadOf (by decide +kernel)

def state450 := [word59, word71, word89, word110, word119, word154, word164]
theorem closed450 : ¬ possible 7 state450 := deadOf (by decide +kernel)

def state451 := [word59, word71, word89, word119, word154, word164, word177]
theorem closed451 : ¬ possible 7 state451 := deadOf (by decide +kernel)

def state452 := [word59, word71, word89, word112, word119, word154, word164]
theorem closed452 : ¬ possible 7 state452 := deadOf (by decide +kernel)

def state453 := [word59, word71, word89, word119, word154, word164, word187]
theorem closed453 : ¬ possible 7 state453 := deadOf (by decide +kernel)

def state454 := [word59, word71, word89, word119, word147, word154, word164]
theorem closed454 : ¬ possible 7 state454 := deadOf (by decide +kernel)

def state455 := [word59, word71, word89, word119, word154, word164, word195]
theorem closed455 : ¬ possible 7 state455 := deadOf (by decide +kernel)

def state456 := [word59, word71, word89, word119, word154, word164]
theorem closed456 : ¬ possible 8 state456 := by
  apply branchDead [state426, state427, state88, state428, state429, state430, state431, state432, state433, state434, state435, state436, state437, state438, state439, state440, state441, state128, state89, state442, state443, state444, state445, state446, state447, state448, state449, state450, state451, state452, state453, state454, state455] (by decide +kernel) (by decide +kernel)
  exact (addDead closed426 (addDead closed427 (addDead closed88 (addDead closed428 (addDead closed429 (addDead closed430 (addDead closed431 (addDead closed432 (addDead closed433 (addDead closed434 (addDead closed435 (addDead closed436 (addDead closed437 (addDead closed438 (addDead closed439 (addDead closed440 (addDead closed441 (addDead closed128 (addDead closed89 (addDead closed442 (addDead closed443 (addDead closed444 (addDead closed445 (addDead closed446 (addDead closed447 (addDead closed448 (addDead closed449 (addDead closed450 (addDead closed451 (addDead closed452 (addDead closed453 (addDead closed454 (addDead closed455 (noneDead 7))))))))))))))))))))))))))))))))))

def state457 := [word38, word59, word71, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed457 : ¬ possible 8 state457 := deadOf (by decide +kernel)

def state458 := [word59, word70, word71, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed458 : ¬ possible 8 state458 := deadOf (by decide +kernel)

def state459 := [word38, word59, word70, word71, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed459 : ¬ possible 8 state459 := deadOf (by decide +kernel)

def state460 := [word3, word38, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed460 : ¬ possible 8 state460 := deadOf (by decide +kernel)

def state461 := [word59, word70, word89, word94, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed461 : ¬ possible 8 state461 := deadOf (by decide +kernel)

def state462 := [word38, word59, word70, word89, word94, word119, word154, word164]
theorem closed462 : ¬ possible 8 state462 := deadOf (by decide +kernel)

def state463 := [word20, word38, word59, word70, word89, word119, word154, word164]
theorem closed463 : ¬ possible 8 state463 := deadOf (by decide +kernel)

def state464 := [word59, word70, word89, word119, word127, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed464 : ¬ possible 8 state464 := deadOf (by decide +kernel)

def state465 := [word38, word59, word70, word89, word119, word127, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed465 : ¬ possible 8 state465 := deadOf (by decide +kernel)

def state466 := [word34, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed466 : ¬ possible 8 state466 := deadOf (by decide +kernel)

def state467 := [word34, word38, word59, word70, word89, word119, word154, word164]
theorem closed467 : ¬ possible 8 state467 := deadOf (by decide +kernel)

def state468 := [word59, word70, word89, word119, word154, word164, word183]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed468 : ¬ possible 8 state468 := deadOf (by decide +kernel)

def state469 := [word38, word59, word70, word89, word119, word154, word164, word183]
theorem closed469 : ¬ possible 8 state469 := deadOf (by decide +kernel)

def state470 := [word38, word59, word70, word89, word119, word154, word164, word179]
theorem closed470 : ¬ possible 8 state470 := deadOf (by decide +kernel)

def state471 := [word38, word44, word59, word70, word89, word119, word154, word164]
theorem closed471 : ¬ possible 8 state471 := deadOf (by decide +kernel)

def state472 := [word38, word59, word70, word89, word119, word154, word164, word186]
theorem closed472 : ¬ possible 8 state472 := deadOf (by decide +kernel)

def state473 := [word16, word38, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed473 : ¬ possible 8 state473 := deadOf (by decide +kernel)

def state474 := [word38, word59, word70, word89, word107, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed474 : ¬ possible 8 state474 := deadOf (by decide +kernel)

def state475 := [word26, word38, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed475 : ¬ possible 8 state475 := deadOf (by decide +kernel)

def state476 := [word38, word59, word70, word89, word119, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed476 : ¬ possible 8 state476 := deadOf (by decide +kernel)

def state477 := [word38, word40, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed477 : ¬ possible 8 state477 := deadOf (by decide +kernel)

def state478 := [word38, word59, word70, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed478 : ¬ possible 8 state478 := deadOf (by decide +kernel)

def state479 := [word38, word46, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed479 : ¬ possible 8 state479 := deadOf (by decide +kernel)

def state480 := [word38, word59, word70, word89, word119, word154, word164, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed480 : ¬ possible 8 state480 := deadOf (by decide +kernel)

def state481 := [word8, word38, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed481 : ¬ possible 8 state481 := deadOf (by decide +kernel)

def state482 := [word38, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed482 : ¬ possible 8 state482 := deadOf (by decide +kernel)

def state483 := [word38, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed483 : ¬ possible 8 state483 := deadOf (by decide +kernel)

def state484 := [word38, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed484 : ¬ possible 8 state484 := deadOf (by decide +kernel)

def state485 := [word38, word59, word70, word83, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed485 : ¬ possible 8 state485 := deadOf (by decide +kernel)

def state486 := [word38, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed486 : ¬ possible 8 state486 := deadOf (by decide +kernel)

def state487 := [word38, word59, word70, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed487 : ¬ possible 8 state487 := deadOf (by decide +kernel)

def state488 := [word38, word59, word70, word89, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed488 : ¬ possible 8 state488 := deadOf (by decide +kernel)

def state489 := [word38, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed489 : ¬ possible 8 state489 := deadOf (by decide +kernel)

def state490 := [word38, word59, word70, word89, word119, word154, word164, word187]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed490 : ¬ possible 8 state490 := deadOf (by decide +kernel)

def state491 := [word38, word59, word70, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed491 : ¬ possible 8 state491 := deadOf (by decide +kernel)

def state492 := [word38, word59, word70, word89, word119, word154, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed492 : ¬ possible 8 state492 := deadOf (by decide +kernel)

def state493 := [word38, word59, word70, word89, word119, word154, word164]
theorem closed493 : ¬ possible 9 state493 := by
  apply branchDead [state8, state425, state456, state457, state458, state459, state206, state460, state461, state462, state289, state463, state464, state465, state466, state467, state468, state469, state21, state22, state53, state219, state220, state249, state299, state324, state325, state470, state471, state472, state473, state474, state475, state476, state477, state478, state479, state480, state481, state482, state483, state484, state485, state486, state487, state488, state489, state490, state491, state492] (by decide +kernel) (by decide +kernel)
  exact (addDead closed8 (addDead closed425 (addDead closed456 (addDead closed457 (addDead closed458 (addDead closed459 (addDead closed206 (addDead closed460 (addDead closed461 (addDead closed462 (addDead closed289 (addDead closed463 (addDead closed464 (addDead closed465 (addDead closed466 (addDead closed467 (addDead closed468 (addDead closed469 (addDead closed21 (addDead closed22 (addDead closed53 (addDead closed219 (addDead closed220 (addDead closed249 (addDead closed299 (addDead closed324 (addDead closed325 (addDead closed470 (addDead closed471 (addDead closed472 (addDead closed473 (addDead closed474 (addDead closed475 (addDead closed476 (addDead closed477 (addDead closed478 (addDead closed479 (addDead closed480 (addDead closed481 (addDead closed482 (addDead closed483 (addDead closed484 (addDead closed485 (addDead closed486 (addDead closed487 (addDead closed488 (addDead closed489 (addDead closed490 (addDead closed491 (addDead closed492 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))))

def state494 := [word44, word59, word70, word89, word119, word154, word164, word179]
theorem closed494 : ¬ possible 8 state494 := deadOf (by decide +kernel)

def state495 := [word59, word70, word89, word119, word154, word164, word179, word186]
theorem closed495 : ¬ possible 8 state495 := deadOf (by decide +kernel)

def state496 := [word16, word59, word70, word89, word119, word154, word164, word179]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed496 : ¬ possible 8 state496 := deadOf (by decide +kernel)

def state497 := [word59, word70, word89, word107, word119, word154, word164, word179]
theorem closed497 : ¬ possible 8 state497 := deadOf (by decide +kernel)

def state498 := [word26, word59, word70, word89, word119, word154, word164, word179]
theorem closed498 : ¬ possible 8 state498 := deadOf (by decide +kernel)

def state499 := [word59, word70, word89, word119, word137, word154, word164, word179]
theorem closed499 : ¬ possible 8 state499 := deadOf (by decide +kernel)

def state500 := [word40, word59, word70, word89, word119, word154, word164, word179]
theorem closed500 : ¬ possible 8 state500 := deadOf (by decide +kernel)

def state501 := [word59, word70, word89, word119, word154, word164, word179, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed501 : ¬ possible 8 state501 := deadOf (by decide +kernel)

def state502 := [word46, word59, word70, word89, word119, word154, word164, word179]
theorem closed502 : ¬ possible 8 state502 := deadOf (by decide +kernel)

def state503 := [word59, word70, word89, word119, word154, word164, word179, word196]
theorem closed503 : ¬ possible 8 state503 := deadOf (by decide +kernel)

def state504 := [word59, word62, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed504 : ¬ possible 8 state504 := deadOf (by decide +kernel)

def state505 := [word59, word62, word70, word89, word119, word154, word164, word179]
theorem closed505 : ¬ possible 8 state505 := deadOf (by decide +kernel)

def state506 := [word59, word70, word89, word119, word154, word164, word179, word201]
theorem closed506 : ¬ possible 8 state506 := deadOf (by decide +kernel)

def state507 := [word8, word59, word70, word89, word119, word154, word164, word179]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed507 : ¬ possible 8 state507 := deadOf (by decide +kernel)

def state508 := [word59, word70, word89, word119, word146, word154, word164, word179]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed508 : ¬ possible 8 state508 := deadOf (by decide +kernel)

def state509 := [word59, word70, word80, word89, word119, word154, word164, word179]
theorem closed509 : ¬ possible 8 state509 := deadOf (by decide +kernel)

def state510 := [word59, word70, word89, word119, word154, word160, word164, word179]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed510 : ¬ possible 8 state510 := deadOf (by decide +kernel)

def state511 := [word59, word70, word83, word89, word119, word154, word164, word179]
theorem closed511 : ¬ possible 8 state511 := deadOf (by decide +kernel)

def state512 := [word59, word70, word89, word119, word154, word164, word170, word179]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed512 : ¬ possible 8 state512 := deadOf (by decide +kernel)

def state513 := [word59, word70, word82, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed513 : ¬ possible 8 state513 := deadOf (by decide +kernel)

def state514 := [word59, word70, word82, word89, word119, word154, word164, word179]
theorem closed514 : ¬ possible 8 state514 := deadOf (by decide +kernel)

def state515 := [word59, word70, word89, word110, word119, word154, word164, word179]
theorem closed515 : ¬ possible 8 state515 := deadOf (by decide +kernel)

def state516 := [word59, word70, word89, word119, word154, word164, word177, word179]
theorem closed516 : ¬ possible 8 state516 := deadOf (by decide +kernel)

def state517 := [word59, word70, word89, word112, word119, word154, word164, word179]
theorem closed517 : ¬ possible 8 state517 := deadOf (by decide +kernel)

def state518 := [word59, word70, word89, word119, word154, word164, word179, word187]
theorem closed518 : ¬ possible 8 state518 := deadOf (by decide +kernel)

def state519 := [word59, word70, word89, word117, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed519 : ¬ possible 8 state519 := deadOf (by decide +kernel)

def state520 := [word59, word70, word89, word117, word119, word154, word164, word179]
theorem closed520 : ¬ possible 8 state520 := deadOf (by decide +kernel)

def state521 := [word59, word70, word89, word119, word154, word164, word179, word180]
theorem closed521 : ¬ possible 8 state521 := deadOf (by decide +kernel)

def state522 := [word59, word70, word89, word119, word147, word154, word164, word179]
theorem closed522 : ¬ possible 8 state522 := deadOf (by decide +kernel)

def state523 := [word59, word70, word89, word119, word154, word164, word179, word195]
theorem closed523 : ¬ possible 8 state523 := deadOf (by decide +kernel)

def state524 := [word59, word70, word89, word119, word154, word162, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed524 : ¬ possible 8 state524 := deadOf (by decide +kernel)

def state525 := [word59, word70, word89, word119, word154, word162, word164, word179]
theorem closed525 : ¬ possible 8 state525 := deadOf (by decide +kernel)

def state526 := [word59, word70, word89, word119, word154, word164, word199]
theorem closed526 : ¬ possible 8 state526 := deadOf (by decide +kernel)

def state527 := [word59, word70, word89, word119, word154, word164, word179, word199]
theorem closed527 : ¬ possible 8 state527 := deadOf (by decide +kernel)

def state528 := [word59, word70, word89, word119, word154, word164, word179]
theorem closed528 : ¬ possible 9 state528 := by
  apply branchDead [state23, state54, state221, state250, state300, state326, state470, state494, state495, state496, state497, state498, state499, state500, state501, state502, state503, state504, state505, state180, state506, state507, state508, state509, state510, state511, state512, state513, state514, state515, state516, state517, state518, state519, state520, state416, state521, state522, state523, state524, state525, state526, state527] (by decide +kernel) (by decide +kernel)
  exact (addDead closed23 (addDead closed54 (addDead closed221 (addDead closed250 (addDead closed300 (addDead closed326 (addDead closed470 (addDead closed494 (addDead closed495 (addDead closed496 (addDead closed497 (addDead closed498 (addDead closed499 (addDead closed500 (addDead closed501 (addDead closed502 (addDead closed503 (addDead closed504 (addDead closed505 (addDead closed180 (addDead closed506 (addDead closed507 (addDead closed508 (addDead closed509 (addDead closed510 (addDead closed511 (addDead closed512 (addDead closed513 (addDead closed514 (addDead closed515 (addDead closed516 (addDead closed517 (addDead closed518 (addDead closed519 (addDead closed520 (addDead closed416 (addDead closed521 (addDead closed522 (addDead closed523 (addDead closed524 (addDead closed525 (addDead closed526 (addDead closed527 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))

def state529 := [word43, word44, word59, word70, word89, word119, word154, word164]
theorem closed529 : ¬ possible 8 state529 := deadOf (by decide +kernel)

def state530 := [word59, word70, word74, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed530 : ¬ possible 8 state530 := deadOf (by decide +kernel)

def state531 := [word44, word59, word70, word74, word89, word119, word154, word164]
theorem closed531 : ¬ possible 8 state531 := deadOf (by decide +kernel)

def state532 := [word9, word44, word59, word70, word89, word119, word154, word164]
theorem closed532 : ¬ possible 8 state532 := deadOf (by decide +kernel)

def state533 := [word59, word70, word89, word99, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed533 : ¬ possible 8 state533 := deadOf (by decide +kernel)

def state534 := [word44, word59, word70, word89, word99, word119, word154, word164]
theorem closed534 : ¬ possible 8 state534 := deadOf (by decide +kernel)

def state535 := [word23, word44, word59, word70, word89, word119, word154, word164]
theorem closed535 : ¬ possible 8 state535 := deadOf (by decide +kernel)

def state536 := [word59, word70, word89, word119, word130, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed536 : ¬ possible 8 state536 := deadOf (by decide +kernel)

def state537 := [word44, word59, word70, word89, word119, word130, word154, word164]
theorem closed537 : ¬ possible 8 state537 := deadOf (by decide +kernel)

def state538 := [word34, word44, word59, word70, word89, word119, word154, word164]
theorem closed538 : ¬ possible 8 state538 := deadOf (by decide +kernel)

def state539 := [word59, word70, word89, word119, word154, word164, word178]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed539 : ¬ possible 8 state539 := deadOf (by decide +kernel)

def state540 := [word44, word59, word70, word89, word119, word154, word164, word178]
theorem closed540 : ¬ possible 8 state540 := deadOf (by decide +kernel)

def state541 := [word44, word59, word70, word89, word119, word154, word164, word186]
theorem closed541 : ¬ possible 8 state541 := deadOf (by decide +kernel)

def state542 := [word16, word44, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed542 : ¬ possible 8 state542 := deadOf (by decide +kernel)

def state543 := [word44, word59, word70, word89, word107, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed543 : ¬ possible 8 state543 := deadOf (by decide +kernel)

def state544 := [word26, word44, word59, word70, word89, word119, word154, word164]
theorem closed544 : ¬ possible 8 state544 := deadOf (by decide +kernel)

def state545 := [word44, word59, word70, word89, word119, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed545 : ¬ possible 8 state545 := deadOf (by decide +kernel)

def state546 := [word40, word44, word59, word70, word89, word119, word154, word164]
theorem closed546 : ¬ possible 8 state546 := deadOf (by decide +kernel)

def state547 := [word44, word59, word70, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed547 : ¬ possible 8 state547 := deadOf (by decide +kernel)

def state548 := [word44, word46, word59, word70, word89, word119, word154, word164]
theorem closed548 : ¬ possible 8 state548 := deadOf (by decide +kernel)

def state549 := [word44, word59, word70, word89, word119, word154, word164, word196]
theorem closed549 : ¬ possible 8 state549 := deadOf (by decide +kernel)

def state550 := [word8, word44, word59, word70, word89, word119, word154, word164]
theorem closed550 : ¬ possible 8 state550 := deadOf (by decide +kernel)

def state551 := [word44, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed551 : ¬ possible 8 state551 := deadOf (by decide +kernel)

def state552 := [word44, word59, word70, word80, word89, word119, word154, word164]
theorem closed552 : ¬ possible 8 state552 := deadOf (by decide +kernel)

def state553 := [word44, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed553 : ¬ possible 8 state553 := deadOf (by decide +kernel)

def state554 := [word44, word59, word70, word83, word89, word119, word154, word164]
theorem closed554 : ¬ possible 8 state554 := deadOf (by decide +kernel)

def state555 := [word44, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed555 : ¬ possible 8 state555 := deadOf (by decide +kernel)

def state556 := [word44, word59, word70, word89, word110, word119, word154, word164]
theorem closed556 : ¬ possible 8 state556 := deadOf (by decide +kernel)

def state557 := [word44, word59, word70, word89, word119, word154, word164, word177]
theorem closed557 : ¬ possible 8 state557 := deadOf (by decide +kernel)

def state558 := [word44, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed558 : ¬ possible 8 state558 := deadOf (by decide +kernel)

def state559 := [word44, word59, word70, word89, word119, word154, word164, word187]
theorem closed559 : ¬ possible 8 state559 := deadOf (by decide +kernel)

def state560 := [word44, word59, word70, word89, word119, word147, word154, word164]
theorem closed560 : ¬ possible 8 state560 := deadOf (by decide +kernel)

def state561 := [word44, word59, word70, word89, word119, word154, word164, word195]
theorem closed561 : ¬ possible 8 state561 := deadOf (by decide +kernel)

def state562 := [word44, word59, word70, word89, word119, word154, word164]
theorem closed562 : ¬ possible 9 state562 := by
  apply branchDead [state12, state529, state530, state531, state210, state532, state533, state534, state293, state535, state536, state537, state466, state538, state539, state540, state24, state55, state222, state223, state251, state301, state327, state328, state471, state494, state541, state542, state543, state544, state545, state546, state547, state548, state549, state550, state551, state552, state553, state554, state555, state556, state557, state558, state559, state560, state561] (by decide +kernel) (by decide +kernel)
  exact (addDead closed12 (addDead closed529 (addDead closed530 (addDead closed531 (addDead closed210 (addDead closed532 (addDead closed533 (addDead closed534 (addDead closed293 (addDead closed535 (addDead closed536 (addDead closed537 (addDead closed466 (addDead closed538 (addDead closed539 (addDead closed540 (addDead closed24 (addDead closed55 (addDead closed222 (addDead closed223 (addDead closed251 (addDead closed301 (addDead closed327 (addDead closed328 (addDead closed471 (addDead closed494 (addDead closed541 (addDead closed542 (addDead closed543 (addDead closed544 (addDead closed545 (addDead closed546 (addDead closed547 (addDead closed548 (addDead closed549 (addDead closed550 (addDead closed551 (addDead closed552 (addDead closed553 (addDead closed554 (addDead closed555 (addDead closed556 (addDead closed557 (addDead closed558 (addDead closed559 (addDead closed560 (addDead closed561 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))))

def state563 := [word16, word59, word70, word89, word119, word154, word164, word186]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed563 : ¬ possible 8 state563 := deadOf (by decide +kernel)

def state564 := [word59, word70, word89, word107, word119, word154, word164, word186]
theorem closed564 : ¬ possible 8 state564 := deadOf (by decide +kernel)

def state565 := [word26, word59, word70, word89, word119, word154, word164, word186]
theorem closed565 : ¬ possible 8 state565 := deadOf (by decide +kernel)

def state566 := [word59, word70, word89, word119, word137, word154, word164, word186]
theorem closed566 : ¬ possible 8 state566 := deadOf (by decide +kernel)

def state567 := [word40, word59, word70, word89, word119, word154, word164, word186]
theorem closed567 : ¬ possible 8 state567 := deadOf (by decide +kernel)

def state568 := [word59, word70, word89, word119, word154, word164, word186, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed568 : ¬ possible 8 state568 := deadOf (by decide +kernel)

def state569 := [word46, word59, word70, word89, word119, word154, word164, word186]
theorem closed569 : ¬ possible 8 state569 := deadOf (by decide +kernel)

def state570 := [word59, word70, word89, word119, word154, word164, word186, word196]
theorem closed570 : ¬ possible 8 state570 := deadOf (by decide +kernel)

def state571 := [word59, word65, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed571 : ¬ possible 8 state571 := deadOf (by decide +kernel)

def state572 := [word59, word65, word70, word89, word119, word154, word164, word186]
theorem closed572 : ¬ possible 8 state572 := deadOf (by decide +kernel)

def state573 := [word59, word70, word89, word119, word154, word164, word186, word202]
theorem closed573 : ¬ possible 8 state573 := deadOf (by decide +kernel)

def state574 := [word8, word59, word70, word89, word119, word154, word164, word186]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed574 : ¬ possible 8 state574 := deadOf (by decide +kernel)

def state575 := [word59, word70, word89, word119, word146, word154, word164, word186]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed575 : ¬ possible 8 state575 := deadOf (by decide +kernel)

def state576 := [word59, word70, word80, word89, word119, word154, word164, word186]
theorem closed576 : ¬ possible 8 state576 := deadOf (by decide +kernel)

def state577 := [word59, word70, word89, word119, word154, word160, word164, word186]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed577 : ¬ possible 8 state577 := deadOf (by decide +kernel)

def state578 := [word59, word70, word83, word89, word119, word154, word164, word186]
theorem closed578 : ¬ possible 8 state578 := deadOf (by decide +kernel)

def state579 := [word59, word70, word89, word119, word154, word164, word170, word186]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed579 : ¬ possible 8 state579 := deadOf (by decide +kernel)

def state580 := [word59, word70, word84, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed580 : ¬ possible 8 state580 := deadOf (by decide +kernel)

def state581 := [word59, word70, word84, word89, word119, word154, word164, word186]
theorem closed581 : ¬ possible 8 state581 := deadOf (by decide +kernel)

def state582 := [word59, word70, word89, word110, word119, word154, word164, word186]
theorem closed582 : ¬ possible 8 state582 := deadOf (by decide +kernel)

def state583 := [word59, word70, word89, word119, word154, word164, word177, word186]
theorem closed583 : ¬ possible 8 state583 := deadOf (by decide +kernel)

def state584 := [word59, word70, word89, word112, word119, word154, word186]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed584 : ¬ possible 8 state584 := deadOf (by decide +kernel)

def state585 := [word59, word70, word89, word112, word119, word154, word164, word186]
theorem closed585 : ¬ possible 8 state585 := deadOf (by decide +kernel)

def state586 := [word59, word70, word89, word119, word154, word164, word186, word187]
theorem closed586 : ¬ possible 8 state586 := deadOf (by decide +kernel)

def state587 := [word59, word70, word89, word118, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed587 : ¬ possible 8 state587 := deadOf (by decide +kernel)

def state588 := [word59, word70, word89, word118, word119, word154, word164, word186]
theorem closed588 : ¬ possible 8 state588 := deadOf (by decide +kernel)

def state589 := [word59, word70, word89, word119, word154, word164, word186, word188]
theorem closed589 : ¬ possible 8 state589 := deadOf (by decide +kernel)

def state590 := [word59, word70, word89, word119, word147, word154, word164, word186]
theorem closed590 : ¬ possible 8 state590 := deadOf (by decide +kernel)

def state591 := [word59, word70, word89, word119, word154, word164, word186, word195]
theorem closed591 : ¬ possible 8 state591 := deadOf (by decide +kernel)

def state592 := [word59, word70, word89, word119, word152, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed592 : ¬ possible 8 state592 := deadOf (by decide +kernel)

def state593 := [word59, word70, word89, word119, word152, word154, word164, word186]
theorem closed593 : ¬ possible 8 state593 := deadOf (by decide +kernel)

def state594 := [word59, word70, word89, word119, word154, word164, word186, word199]
theorem closed594 : ¬ possible 8 state594 := deadOf (by decide +kernel)

def state595 := [word59, word70, word89, word119, word154, word164, word186]
theorem closed595 : ¬ possible 9 state595 := by
  apply branchDead [state25, state56, state224, state252, state302, state329, state472, state495, state541, state563, state564, state565, state566, state567, state568, state569, state570, state571, state572, state184, state573, state574, state575, state576, state577, state578, state579, state580, state581, state582, state583, state584, state585, state586, state587, state588, state420, state589, state590, state591, state592, state593, state526, state594] (by decide +kernel) (by decide +kernel)
  exact (addDead closed25 (addDead closed56 (addDead closed224 (addDead closed252 (addDead closed302 (addDead closed329 (addDead closed472 (addDead closed495 (addDead closed541 (addDead closed563 (addDead closed564 (addDead closed565 (addDead closed566 (addDead closed567 (addDead closed568 (addDead closed569 (addDead closed570 (addDead closed571 (addDead closed572 (addDead closed184 (addDead closed573 (addDead closed574 (addDead closed575 (addDead closed576 (addDead closed577 (addDead closed578 (addDead closed579 (addDead closed580 (addDead closed581 (addDead closed582 (addDead closed583 (addDead closed584 (addDead closed585 (addDead closed586 (addDead closed587 (addDead closed588 (addDead closed420 (addDead closed589 (addDead closed590 (addDead closed591 (addDead closed592 (addDead closed593 (addDead closed526 (addDead closed594 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))

def state596 := [word0, word16, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed596 : ¬ possible 8 state596 := deadOf (by decide +kernel)

def state597 := [word59, word70, word75, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed597 : ¬ possible 8 state597 := deadOf (by decide +kernel)

def state598 := [word16, word59, word70, word75, word89, word119, word154, word164]
theorem closed598 : ¬ possible 8 state598 := deadOf (by decide +kernel)

def state599 := [word5, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed599 : ¬ possible 8 state599 := deadOf (by decide +kernel)

def state600 := [word5, word16, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed600 : ¬ possible 8 state600 := deadOf (by decide +kernel)

def state601 := [word59, word70, word89, word119, word121, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed601 : ¬ possible 8 state601 := deadOf (by decide +kernel)

def state602 := [word16, word59, word70, word89, word119, word121, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed602 : ¬ possible 8 state602 := deadOf (by decide +kernel)

def state603 := [word13, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed603 : ¬ possible 8 state603 := deadOf (by decide +kernel)

def state604 := [word13, word16, word59, word70, word89, word119, word154, word164]
theorem closed604 : ¬ possible 8 state604 := deadOf (by decide +kernel)

def state605 := [word59, word70, word89, word119, word154, word158, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed605 : ¬ possible 8 state605 := deadOf (by decide +kernel)

def state606 := [word16, word59, word70, word89, word119, word154, word158, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed606 : ¬ possible 8 state606 := deadOf (by decide +kernel)

def state607 := [word15, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed607 : ¬ possible 8 state607 := deadOf (by decide +kernel)

def state608 := [word15, word16, word59, word70, word89, word119, word154, word164]
theorem closed608 : ¬ possible 8 state608 := deadOf (by decide +kernel)

def state609 := [word59, word70, word89, word119, word154, word164, word169]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed609 : ¬ possible 8 state609 := deadOf (by decide +kernel)

def state610 := [word16, word59, word70, word89, word119, word154, word164, word169]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed610 : ¬ possible 8 state610 := deadOf (by decide +kernel)

def state611 := [word16, word59, word89, word107, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed611 : ¬ possible 8 state611 := deadOf (by decide +kernel)

def state612 := [word16, word59, word70, word89, word107, word119, word154, word164]
theorem closed612 : ¬ possible 8 state612 := deadOf (by decide +kernel)

def state613 := [word16, word26, word59, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed613 : ¬ possible 8 state613 := deadOf (by decide +kernel)

def state614 := [word16, word26, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed614 : ¬ possible 8 state614 := deadOf (by decide +kernel)

def state615 := [word16, word59, word70, word89, word119, word137, word154, word164]
theorem closed615 : ¬ possible 8 state615 := deadOf (by decide +kernel)

def state616 := [word16, word40, word59, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed616 : ¬ possible 8 state616 := deadOf (by decide +kernel)

def state617 := [word16, word40, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed617 : ¬ possible 8 state617 := deadOf (by decide +kernel)

def state618 := [word16, word59, word70, word89, word119, word154, word164, word191]
theorem closed618 : ¬ possible 8 state618 := deadOf (by decide +kernel)

def state619 := [word16, word46, word59, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed619 : ¬ possible 8 state619 := deadOf (by decide +kernel)

def state620 := [word16, word46, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed620 : ¬ possible 8 state620 := deadOf (by decide +kernel)

def state621 := [word16, word59, word70, word89, word119, word154, word164, word196]
theorem closed621 : ¬ possible 8 state621 := deadOf (by decide +kernel)

def state622 := [word8, word16, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed622 : ¬ possible 8 state622 := deadOf (by decide +kernel)

def state623 := [word16, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed623 : ¬ possible 8 state623 := deadOf (by decide +kernel)

def state624 := [word16, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed624 : ¬ possible 8 state624 := deadOf (by decide +kernel)

def state625 := [word16, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed625 : ¬ possible 8 state625 := deadOf (by decide +kernel)

def state626 := [word16, word59, word70, word83, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed626 : ¬ possible 8 state626 := deadOf (by decide +kernel)

def state627 := [word16, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed627 : ¬ possible 8 state627 := deadOf (by decide +kernel)

def state628 := [word16, word59, word70, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed628 : ¬ possible 8 state628 := deadOf (by decide +kernel)

def state629 := [word16, word59, word70, word89, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed629 : ¬ possible 8 state629 := deadOf (by decide +kernel)

def state630 := [word16, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed630 : ¬ possible 8 state630 := deadOf (by decide +kernel)

def state631 := [word16, word59, word70, word89, word119, word154, word164, word187]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed631 : ¬ possible 8 state631 := deadOf (by decide +kernel)

def state632 := [word16, word59, word70, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed632 : ¬ possible 8 state632 := deadOf (by decide +kernel)

def state633 := [word16, word59, word70, word89, word119, word154, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed633 : ¬ possible 8 state633 := deadOf (by decide +kernel)

def state634 := [word16, word59, word70, word89, word119, word154, word164]
theorem closed634 : ¬ possible 9 state634 := by
  apply branchDead [state0, state596, state597, state598, state599, state600, state601, state602, state603, state604, state605, state606, state607, state608, state609, state610, state26, state57, state58, state225, state253, state303, state330, state473, state496, state542, state563, state611, state612, state613, state614, state615, state616, state617, state618, state619, state620, state621, state622, state623, state624, state625, state626, state627, state628, state629, state630, state631, state632, state633] (by decide +kernel) (by decide +kernel)
  exact (addDead closed0 (addDead closed596 (addDead closed597 (addDead closed598 (addDead closed599 (addDead closed600 (addDead closed601 (addDead closed602 (addDead closed603 (addDead closed604 (addDead closed605 (addDead closed606 (addDead closed607 (addDead closed608 (addDead closed609 (addDead closed610 (addDead closed26 (addDead closed57 (addDead closed58 (addDead closed225 (addDead closed253 (addDead closed303 (addDead closed330 (addDead closed473 (addDead closed496 (addDead closed542 (addDead closed563 (addDead closed611 (addDead closed612 (addDead closed613 (addDead closed614 (addDead closed615 (addDead closed616 (addDead closed617 (addDead closed618 (addDead closed619 (addDead closed620 (addDead closed621 (addDead closed622 (addDead closed623 (addDead closed624 (addDead closed625 (addDead closed626 (addDead closed627 (addDead closed628 (addDead closed629 (addDead closed630 (addDead closed631 (addDead closed632 (addDead closed633 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))))

def state635 := [word57, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed635 : ¬ possible 8 state635 := deadOf (by decide +kernel)

def state636 := [word57, word59, word70, word89, word107, word119, word154, word164]
theorem closed636 : ¬ possible 8 state636 := deadOf (by decide +kernel)

def state637 := [word59, word70, word89, word107, word108, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed637 : ¬ possible 8 state637 := deadOf (by decide +kernel)

def state638 := [word26, word59, word70, word89, word107, word119, word154, word164]
theorem closed638 : ¬ possible 8 state638 := deadOf (by decide +kernel)

def state639 := [word59, word70, word89, word107, word119, word137, word154, word164]
theorem closed639 : ¬ possible 8 state639 := deadOf (by decide +kernel)

def state640 := [word40, word59, word70, word89, word107, word119, word154, word164]
theorem closed640 : ¬ possible 8 state640 := deadOf (by decide +kernel)

def state641 := [word59, word70, word89, word107, word119, word154, word164, word191]
theorem closed641 : ¬ possible 8 state641 := deadOf (by decide +kernel)

def state642 := [word46, word59, word70, word89, word107, word119, word154, word164]
theorem closed642 : ¬ possible 8 state642 := deadOf (by decide +kernel)

def state643 := [word59, word70, word89, word107, word119, word154, word164, word196]
theorem closed643 : ¬ possible 8 state643 := deadOf (by decide +kernel)

def state644 := [word8, word59, word70, word89, word107, word119, word154, word164]
theorem closed644 : ¬ possible 8 state644 := deadOf (by decide +kernel)

def state645 := [word59, word70, word89, word107, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed645 : ¬ possible 8 state645 := deadOf (by decide +kernel)

def state646 := [word59, word70, word80, word89, word107, word119, word154, word164]
theorem closed646 : ¬ possible 8 state646 := deadOf (by decide +kernel)

def state647 := [word59, word70, word89, word107, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed647 : ¬ possible 8 state647 := deadOf (by decide +kernel)

def state648 := [word59, word70, word83, word89, word107, word119, word154, word164]
theorem closed648 : ¬ possible 8 state648 := deadOf (by decide +kernel)

def state649 := [word59, word70, word89, word107, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed649 : ¬ possible 8 state649 := deadOf (by decide +kernel)

def state650 := [word30, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed650 : ¬ possible 8 state650 := deadOf (by decide +kernel)

def state651 := [word30, word59, word70, word89, word107, word119, word154, word164]
theorem closed651 : ¬ possible 8 state651 := deadOf (by decide +kernel)

def state652 := [word59, word70, word89, word93, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed652 : ¬ possible 8 state652 := deadOf (by decide +kernel)

def state653 := [word59, word70, word89, word93, word107, word119, word154, word164]
theorem closed653 : ¬ possible 8 state653 := deadOf (by decide +kernel)

def state654 := [word59, word70, word89, word98, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed654 : ¬ possible 8 state654 := deadOf (by decide +kernel)

def state655 := [word59, word70, word89, word98, word107, word119, word154, word164]
theorem closed655 : ¬ possible 8 state655 := deadOf (by decide +kernel)

def state656 := [word59, word70, word89, word107, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed656 : ¬ possible 8 state656 := deadOf (by decide +kernel)

def state657 := [word59, word70, word89, word107, word119, word154, word164, word177]
theorem closed657 : ¬ possible 8 state657 := deadOf (by decide +kernel)

def state658 := [word59, word70, word89, word107, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed658 : ¬ possible 8 state658 := deadOf (by decide +kernel)

def state659 := [word59, word70, word89, word107, word119, word154, word164, word187]
theorem closed659 : ¬ possible 8 state659 := deadOf (by decide +kernel)

def state660 := [word59, word70, word89, word107, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed660 : ¬ possible 8 state660 := deadOf (by decide +kernel)

def state661 := [word59, word70, word89, word107, word119, word154, word164, word195]
theorem closed661 : ¬ possible 8 state661 := deadOf (by decide +kernel)

def state662 := [word59, word70, word89, word107, word119, word154, word164]
theorem closed662 : ¬ possible 9 state662 := by
  apply branchDead [state27, state59, state226, state254, state635, state636, state116, state637, state304, state331, state474, state497, state543, state564, state611, state612, state638, state639, state640, state641, state642, state643, state644, state645, state646, state647, state648, state649, state650, state651, state652, state653, state654, state655, state656, state657, state658, state659, state660, state661] (by decide +kernel) (by decide +kernel)
  exact (addDead closed27 (addDead closed59 (addDead closed226 (addDead closed254 (addDead closed635 (addDead closed636 (addDead closed116 (addDead closed637 (addDead closed304 (addDead closed331 (addDead closed474 (addDead closed497 (addDead closed543 (addDead closed564 (addDead closed611 (addDead closed612 (addDead closed638 (addDead closed639 (addDead closed640 (addDead closed641 (addDead closed642 (addDead closed643 (addDead closed644 (addDead closed645 (addDead closed646 (addDead closed647 (addDead closed648 (addDead closed649 (addDead closed650 (addDead closed651 (addDead closed652 (addDead closed653 (addDead closed654 (addDead closed655 (addDead closed656 (addDead closed657 (addDead closed658 (addDead closed659 (addDead closed660 (addDead closed661 (noneDead 8)))))))))))))))))))))))))))))))))))))))))

def state663 := [word25, word26, word59, word70, word89, word119, word154, word164]
theorem closed663 : ¬ possible 8 state663 := deadOf (by decide +kernel)

def state664 := [word61, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed664 : ¬ possible 8 state664 := deadOf (by decide +kernel)

def state665 := [word26, word61, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed665 : ¬ possible 8 state665 := deadOf (by decide +kernel)

def state666 := [word59, word61, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed666 : ¬ possible 8 state666 := deadOf (by decide +kernel)

def state667 := [word26, word59, word61, word70, word89, word119, word154, word164]
theorem closed667 : ¬ possible 8 state667 := deadOf (by decide +kernel)

def state668 := [word5, word26, word59, word70, word89, word119, word154, word164]
theorem closed668 : ¬ possible 8 state668 := deadOf (by decide +kernel)

def state669 := [word59, word70, word89, word91, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed669 : ¬ possible 8 state669 := deadOf (by decide +kernel)

def state670 := [word26, word59, word70, word89, word91, word119, word154, word164]
theorem closed670 : ¬ possible 8 state670 := deadOf (by decide +kernel)

def state671 := [word21, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed671 : ¬ possible 8 state671 := deadOf (by decide +kernel)

def state672 := [word21, word26, word59, word70, word89, word119, word154, word164]
theorem closed672 : ¬ possible 8 state672 := deadOf (by decide +kernel)

def state673 := [word59, word70, word89, word119, word154, word164, word175]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed673 : ¬ possible 8 state673 := deadOf (by decide +kernel)

def state674 := [word26, word59, word70, word89, word119, word154, word164, word175]
theorem closed674 : ¬ possible 8 state674 := deadOf (by decide +kernel)

def state675 := [word24, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed675 : ¬ possible 8 state675 := deadOf (by decide +kernel)

def state676 := [word24, word26, word59, word70, word89, word119, word154, word164]
theorem closed676 : ¬ possible 8 state676 := deadOf (by decide +kernel)

def state677 := [word59, word70, word89, word119, word154, word164, word184]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed677 : ¬ possible 8 state677 := deadOf (by decide +kernel)

def state678 := [word26, word59, word70, word89, word119, word154, word164, word184]
theorem closed678 : ¬ possible 8 state678 := deadOf (by decide +kernel)

def state679 := [word26, word59, word70, word89, word119, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed679 : ¬ possible 8 state679 := deadOf (by decide +kernel)

def state680 := [word26, word40, word59, word70, word89, word119, word154, word164]
theorem closed680 : ¬ possible 8 state680 := deadOf (by decide +kernel)

def state681 := [word26, word59, word70, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed681 : ¬ possible 8 state681 := deadOf (by decide +kernel)

def state682 := [word26, word46, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed682 : ¬ possible 8 state682 := deadOf (by decide +kernel)

def state683 := [word26, word59, word70, word89, word119, word154, word164, word196]
theorem closed683 : ¬ possible 8 state683 := deadOf (by decide +kernel)

def state684 := [word8, word26, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed684 : ¬ possible 8 state684 := deadOf (by decide +kernel)

def state685 := [word26, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed685 : ¬ possible 8 state685 := deadOf (by decide +kernel)

def state686 := [word26, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed686 : ¬ possible 8 state686 := deadOf (by decide +kernel)

def state687 := [word26, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed687 : ¬ possible 8 state687 := deadOf (by decide +kernel)

def state688 := [word26, word59, word70, word83, word89, word119, word154, word164]
theorem closed688 : ¬ possible 8 state688 := deadOf (by decide +kernel)

def state689 := [word26, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed689 : ¬ possible 8 state689 := deadOf (by decide +kernel)

def state690 := [word26, word59, word70, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed690 : ¬ possible 8 state690 := deadOf (by decide +kernel)

def state691 := [word26, word59, word70, word89, word119, word154, word164, word177]
theorem closed691 : ¬ possible 8 state691 := deadOf (by decide +kernel)

def state692 := [word26, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed692 : ¬ possible 8 state692 := deadOf (by decide +kernel)

def state693 := [word26, word59, word70, word89, word119, word154, word164, word187]
theorem closed693 : ¬ possible 8 state693 := deadOf (by decide +kernel)

def state694 := [word26, word59, word70, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed694 : ¬ possible 8 state694 := deadOf (by decide +kernel)

def state695 := [word26, word59, word70, word89, word119, word154, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed695 : ¬ possible 8 state695 := deadOf (by decide +kernel)

def state696 := [word26, word59, word70, word89, word119, word154, word164]
theorem closed696 : ¬ possible 9 state696 := by
  apply branchDead [state4, state663, state664, state665, state666, state667, state599, state668, state669, state670, state671, state672, state673, state674, state675, state676, state677, state678, state28, state60, state227, state258, state305, state332, state475, state498, state544, state565, state613, state614, state638, state679, state680, state681, state682, state683, state684, state685, state686, state687, state688, state689, state690, state691, state692, state693, state694, state695] (by decide +kernel) (by decide +kernel)
  exact (addDead closed4 (addDead closed663 (addDead closed664 (addDead closed665 (addDead closed666 (addDead closed667 (addDead closed599 (addDead closed668 (addDead closed669 (addDead closed670 (addDead closed671 (addDead closed672 (addDead closed673 (addDead closed674 (addDead closed675 (addDead closed676 (addDead closed677 (addDead closed678 (addDead closed28 (addDead closed60 (addDead closed227 (addDead closed258 (addDead closed305 (addDead closed332 (addDead closed475 (addDead closed498 (addDead closed544 (addDead closed565 (addDead closed613 (addDead closed614 (addDead closed638 (addDead closed679 (addDead closed680 (addDead closed681 (addDead closed682 (addDead closed683 (addDead closed684 (addDead closed685 (addDead closed686 (addDead closed687 (addDead closed688 (addDead closed689 (addDead closed690 (addDead closed691 (addDead closed692 (addDead closed693 (addDead closed694 (addDead closed695 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))

def state697 := [word53, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed697 : ¬ possible 8 state697 := deadOf (by decide +kernel)

def state698 := [word53, word59, word70, word89, word119, word137, word154, word164]
theorem closed698 : ¬ possible 8 state698 := deadOf (by decide +kernel)

def state699 := [word59, word70, word89, word119, word137, word139, word154, word164]
theorem closed699 : ¬ possible 8 state699 := deadOf (by decide +kernel)

def state700 := [word40, word59, word70, word89, word119, word137, word154, word164]
theorem closed700 : ¬ possible 8 state700 := deadOf (by decide +kernel)

def state701 := [word59, word70, word89, word119, word137, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed701 : ¬ possible 8 state701 := deadOf (by decide +kernel)

def state702 := [word46, word59, word70, word89, word119, word137, word154, word164]
theorem closed702 : ¬ possible 8 state702 := deadOf (by decide +kernel)

def state703 := [word59, word70, word89, word119, word137, word154, word164, word196]
theorem closed703 : ¬ possible 8 state703 := deadOf (by decide +kernel)

def state704 := [word8, word59, word70, word89, word119, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed704 : ¬ possible 8 state704 := deadOf (by decide +kernel)

def state705 := [word59, word70, word89, word119, word137, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed705 : ¬ possible 8 state705 := deadOf (by decide +kernel)

def state706 := [word18, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed706 : ¬ possible 8 state706 := deadOf (by decide +kernel)

def state707 := [word18, word59, word70, word89, word119, word137, word154, word164]
theorem closed707 : ¬ possible 8 state707 := deadOf (by decide +kernel)

def state708 := [word59, word70, word80, word89, word119, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed708 : ¬ possible 8 state708 := deadOf (by decide +kernel)

def state709 := [word59, word70, word89, word119, word137, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed709 : ¬ possible 8 state709 := deadOf (by decide +kernel)

def state710 := [word59, word70, word83, word89, word119, word137, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed710 : ¬ possible 8 state710 := deadOf (by decide +kernel)

def state711 := [word59, word70, word89, word119, word137, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed711 : ¬ possible 8 state711 := deadOf (by decide +kernel)

def state712 := [word59, word70, word89, word110, word119, word137, word154, word164]
theorem closed712 : ¬ possible 8 state712 := deadOf (by decide +kernel)

def state713 := [word59, word70, word89, word119, word137, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed713 : ¬ possible 8 state713 := deadOf (by decide +kernel)

def state714 := [word59, word70, word89, word112, word119, word137, word154, word164]
theorem closed714 : ¬ possible 8 state714 := deadOf (by decide +kernel)

def state715 := [word59, word70, word89, word119, word137, word154, word164, word187]
theorem closed715 : ¬ possible 8 state715 := deadOf (by decide +kernel)

def state716 := [word59, word70, word89, word119, word123, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed716 : ¬ possible 8 state716 := deadOf (by decide +kernel)

def state717 := [word59, word70, word89, word119, word123, word137, word154, word164]
theorem closed717 : ¬ possible 8 state717 := deadOf (by decide +kernel)

def state718 := [word59, word70, word89, word119, word154, word164, word192]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed718 : ¬ possible 8 state718 := deadOf (by decide +kernel)

def state719 := [word59, word70, word89, word119, word137, word154, word164, word192]
theorem closed719 : ¬ possible 8 state719 := deadOf (by decide +kernel)

def state720 := [word59, word70, word89, word119, word125, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed720 : ¬ possible 8 state720 := deadOf (by decide +kernel)

def state721 := [word59, word70, word89, word119, word125, word137, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed721 : ¬ possible 8 state721 := deadOf (by decide +kernel)

def state722 := [word59, word70, word89, word119, word125, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed722 : ¬ possible 8 state722 := deadOf (by decide +kernel)

def state723 := [word59, word70, word89, word119, word125, word137, word154, word164]
theorem closed723 : ¬ possible 8 state723 := deadOf (by decide +kernel)

def state724 := [word59, word70, word89, word119, word154, word164, word200]
theorem closed724 : ¬ possible 8 state724 := deadOf (by decide +kernel)

def state725 := [word59, word70, word89, word119, word137, word154, word164, word200]
theorem closed725 : ¬ possible 8 state725 := deadOf (by decide +kernel)

def state726 := [word59, word70, word89, word119, word137, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed726 : ¬ possible 8 state726 := deadOf (by decide +kernel)

def state727 := [word59, word70, word89, word119, word137, word154, word164, word195]
theorem closed727 : ¬ possible 8 state727 := deadOf (by decide +kernel)

def state728 := [word59, word70, word89, word119, word137, word154, word164]
theorem closed728 : ¬ possible 9 state728 := by
  apply branchDead [state29, state61, state228, state259, state306, state333, state697, state698, state120, state699, state476, state499, state545, state566, state615, state639, state679, state700, state701, state702, state703, state704, state705, state706, state707, state708, state709, state710, state711, state712, state713, state714, state715, state716, state717, state718, state719, state720, state721, state722, state723, state724, state725, state726, state727] (by decide +kernel) (by decide +kernel)
  exact (addDead closed29 (addDead closed61 (addDead closed228 (addDead closed259 (addDead closed306 (addDead closed333 (addDead closed697 (addDead closed698 (addDead closed120 (addDead closed699 (addDead closed476 (addDead closed499 (addDead closed545 (addDead closed566 (addDead closed615 (addDead closed639 (addDead closed679 (addDead closed700 (addDead closed701 (addDead closed702 (addDead closed703 (addDead closed704 (addDead closed705 (addDead closed706 (addDead closed707 (addDead closed708 (addDead closed709 (addDead closed710 (addDead closed711 (addDead closed712 (addDead closed713 (addDead closed714 (addDead closed715 (addDead closed716 (addDead closed717 (addDead closed718 (addDead closed719 (addDead closed720 (addDead closed721 (addDead closed722 (addDead closed723 (addDead closed724 (addDead closed725 (addDead closed726 (addDead closed727 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))

def state729 := [word37, word40, word59, word70, word89, word119, word154, word164]
theorem closed729 : ¬ possible 8 state729 := deadOf (by decide +kernel)

def state730 := [word59, word64, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed730 : ¬ possible 8 state730 := deadOf (by decide +kernel)

def state731 := [word40, word59, word64, word70, word89, word119, word154, word164]
theorem closed731 : ¬ possible 8 state731 := deadOf (by decide +kernel)

def state732 := [word13, word40, word59, word70, word89, word119, word154, word164]
theorem closed732 : ¬ possible 8 state732 := deadOf (by decide +kernel)

def state733 := [word59, word70, word89, word95, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed733 : ¬ possible 8 state733 := deadOf (by decide +kernel)

def state734 := [word40, word59, word70, word89, word95, word119, word154, word164]
theorem closed734 : ¬ possible 8 state734 := deadOf (by decide +kernel)

def state735 := [word21, word40, word59, word70, word89, word119, word154, word164]
theorem closed735 : ¬ possible 8 state735 := deadOf (by decide +kernel)

def state736 := [word59, word70, word89, word119, word132, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed736 : ¬ possible 8 state736 := deadOf (by decide +kernel)

def state737 := [word40, word59, word70, word89, word119, word132, word154, word164]
theorem closed737 : ¬ possible 8 state737 := deadOf (by decide +kernel)

def state738 := [word35, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed738 : ¬ possible 8 state738 := deadOf (by decide +kernel)

def state739 := [word35, word40, word59, word70, word89, word119, word154, word164]
theorem closed739 : ¬ possible 8 state739 := deadOf (by decide +kernel)

def state740 := [word59, word70, word89, word119, word154, word164, word193]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed740 : ¬ possible 8 state740 := deadOf (by decide +kernel)

def state741 := [word40, word59, word70, word89, word119, word154, word164, word193]
theorem closed741 : ¬ possible 8 state741 := deadOf (by decide +kernel)

def state742 := [word40, word59, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed742 : ¬ possible 8 state742 := deadOf (by decide +kernel)

def state743 := [word40, word59, word70, word89, word119, word154, word164, word191]
theorem closed743 : ¬ possible 8 state743 := deadOf (by decide +kernel)

def state744 := [word40, word46, word59, word70, word89, word119, word154, word164]
theorem closed744 : ¬ possible 8 state744 := deadOf (by decide +kernel)

def state745 := [word40, word59, word70, word89, word119, word154, word164, word196]
theorem closed745 : ¬ possible 8 state745 := deadOf (by decide +kernel)

def state746 := [word8, word40, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed746 : ¬ possible 8 state746 := deadOf (by decide +kernel)

def state747 := [word40, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed747 : ¬ possible 8 state747 := deadOf (by decide +kernel)

def state748 := [word40, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed748 : ¬ possible 8 state748 := deadOf (by decide +kernel)

def state749 := [word40, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed749 : ¬ possible 8 state749 := deadOf (by decide +kernel)

def state750 := [word40, word59, word70, word83, word89, word119, word154, word164]
theorem closed750 : ¬ possible 8 state750 := deadOf (by decide +kernel)

def state751 := [word40, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed751 : ¬ possible 8 state751 := deadOf (by decide +kernel)

def state752 := [word40, word59, word70, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed752 : ¬ possible 8 state752 := deadOf (by decide +kernel)

def state753 := [word40, word59, word70, word89, word119, word154, word164, word177]
theorem closed753 : ¬ possible 8 state753 := deadOf (by decide +kernel)

def state754 := [word40, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed754 : ¬ possible 8 state754 := deadOf (by decide +kernel)

def state755 := [word40, word59, word70, word89, word119, word154, word164, word187]
theorem closed755 : ¬ possible 8 state755 := deadOf (by decide +kernel)

def state756 := [word40, word59, word70, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed756 : ¬ possible 8 state756 := deadOf (by decide +kernel)

def state757 := [word40, word59, word70, word89, word119, word154, word164, word195]
theorem closed757 : ¬ possible 8 state757 := deadOf (by decide +kernel)

def state758 := [word40, word59, word70, word89, word119, word154, word164]
theorem closed758 : ¬ possible 9 state758 := by
  apply branchDead [state8, state729, state730, state731, state603, state732, state733, state734, state671, state735, state736, state737, state738, state739, state740, state741, state30, state62, state229, state260, state307, state337, state477, state500, state546, state567, state616, state617, state640, state680, state700, state742, state743, state744, state745, state746, state747, state748, state749, state750, state751, state752, state753, state754, state755, state756, state757] (by decide +kernel) (by decide +kernel)
  exact (addDead closed8 (addDead closed729 (addDead closed730 (addDead closed731 (addDead closed603 (addDead closed732 (addDead closed733 (addDead closed734 (addDead closed671 (addDead closed735 (addDead closed736 (addDead closed737 (addDead closed738 (addDead closed739 (addDead closed740 (addDead closed741 (addDead closed30 (addDead closed62 (addDead closed229 (addDead closed260 (addDead closed307 (addDead closed337 (addDead closed477 (addDead closed500 (addDead closed546 (addDead closed567 (addDead closed616 (addDead closed617 (addDead closed640 (addDead closed680 (addDead closed700 (addDead closed742 (addDead closed743 (addDead closed744 (addDead closed745 (addDead closed746 (addDead closed747 (addDead closed748 (addDead closed749 (addDead closed750 (addDead closed751 (addDead closed752 (addDead closed753 (addDead closed754 (addDead closed755 (addDead closed756 (addDead closed757 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))))

def state759 := [word51, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed759 : ¬ possible 8 state759 := deadOf (by decide +kernel)

def state760 := [word51, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed760 : ¬ possible 8 state760 := deadOf (by decide +kernel)

def state761 := [word51, word70, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed761 : ¬ possible 8 state761 := deadOf (by decide +kernel)

def state762 := [word51, word59, word70, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed762 : ¬ possible 8 state762 := deadOf (by decide +kernel)

def state763 := [word59, word70, word89, word119, word154, word164, word191, word201]
theorem closed763 : ¬ possible 8 state763 := deadOf (by decide +kernel)

def state764 := [word46, word59, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed764 : ¬ possible 8 state764 := deadOf (by decide +kernel)

def state765 := [word46, word59, word70, word89, word119, word154, word164, word191]
theorem closed765 : ¬ possible 8 state765 := deadOf (by decide +kernel)

def state766 := [word59, word70, word89, word119, word154, word164, word191, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed766 : ¬ possible 8 state766 := deadOf (by decide +kernel)

def state767 := [word8, word59, word70, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed767 : ¬ possible 8 state767 := deadOf (by decide +kernel)

def state768 := [word59, word70, word89, word119, word146, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed768 : ¬ possible 8 state768 := deadOf (by decide +kernel)

def state769 := [word59, word70, word80, word89, word119, word154, word164, word191]
theorem closed769 : ¬ possible 8 state769 := deadOf (by decide +kernel)

def state770 := [word59, word70, word89, word119, word154, word160, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed770 : ¬ possible 8 state770 := deadOf (by decide +kernel)

def state771 := [word59, word70, word83, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed771 : ¬ possible 8 state771 := deadOf (by decide +kernel)

def state772 := [word59, word70, word89, word119, word154, word164, word170, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed772 : ¬ possible 8 state772 := deadOf (by decide +kernel)

def state773 := [word59, word70, word86, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed773 : ¬ possible 8 state773 := deadOf (by decide +kernel)

def state774 := [word59, word70, word86, word89, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed774 : ¬ possible 8 state774 := deadOf (by decide +kernel)

def state775 := [word59, word70, word89, word110, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed775 : ¬ possible 8 state775 := deadOf (by decide +kernel)

def state776 := [word59, word70, word89, word119, word154, word164, word177, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed776 : ¬ possible 8 state776 := deadOf (by decide +kernel)

def state777 := [word59, word70, word89, word112, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed777 : ¬ possible 8 state777 := deadOf (by decide +kernel)

def state778 := [word59, word70, word89, word119, word154, word164, word187, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed778 : ¬ possible 8 state778 := deadOf (by decide +kernel)

def state779 := [word59, word70, word89, word115, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed779 : ¬ possible 8 state779 := deadOf (by decide +kernel)

def state780 := [word59, word70, word89, word115, word119, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed780 : ¬ possible 8 state780 := deadOf (by decide +kernel)

def state781 := [word59, word70, word89, word119, word154, word164, word191, word192]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed781 : ¬ possible 8 state781 := deadOf (by decide +kernel)

def state782 := [word59, word70, word89, word119, word147, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed782 : ¬ possible 8 state782 := deadOf (by decide +kernel)

def state783 := [word59, word70, word89, word119, word147, word154, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed783 : ¬ possible 8 state783 := deadOf (by decide +kernel)

def state784 := [word59, word70, word89, word119, word154, word164, word191, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed784 : ¬ possible 8 state784 := deadOf (by decide +kernel)

def state785 := [word59, word70, word89, word119, word154, word163, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed785 : ¬ possible 8 state785 := deadOf (by decide +kernel)

def state786 := [word59, word70, word89, word119, word154, word163, word164, word191]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed786 : ¬ possible 8 state786 := deadOf (by decide +kernel)

def state787 := [word59, word70, word89, word119, word154, word164, word198]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed787 : ¬ possible 8 state787 := deadOf (by decide +kernel)

def state788 := [word59, word70, word89, word119, word154, word164, word191, word198]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed788 : ¬ possible 8 state788 := deadOf (by decide +kernel)

def state789 := [word59, word70, word89, word119, word154, word164, word191]
theorem closed789 : ¬ possible 9 state789 := by
  apply branchDead [state31, state110, state111, state230, state261, state308, state338, state478, state501, state547, state568, state759, state760, state761, state762, state180, state763, state618, state641, state681, state701, state742, state743, state764, state765, state766, state767, state768, state769, state770, state771, state772, state773, state774, state775, state776, state777, state778, state779, state780, state718, state781, state782, state783, state784, state785, state786, state787, state788] (by decide +kernel) (by decide +kernel)
  exact (addDead closed31 (addDead closed110 (addDead closed111 (addDead closed230 (addDead closed261 (addDead closed308 (addDead closed338 (addDead closed478 (addDead closed501 (addDead closed547 (addDead closed568 (addDead closed759 (addDead closed760 (addDead closed761 (addDead closed762 (addDead closed180 (addDead closed763 (addDead closed618 (addDead closed641 (addDead closed681 (addDead closed701 (addDead closed742 (addDead closed743 (addDead closed764 (addDead closed765 (addDead closed766 (addDead closed767 (addDead closed768 (addDead closed769 (addDead closed770 (addDead closed771 (addDead closed772 (addDead closed773 (addDead closed774 (addDead closed775 (addDead closed776 (addDead closed777 (addDead closed778 (addDead closed779 (addDead closed780 (addDead closed718 (addDead closed781 (addDead closed782 (addDead closed783 (addDead closed784 (addDead closed785 (addDead closed786 (addDead closed787 (addDead closed788 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))))))

def state790 := [word43, word46, word59, word70, word89, word119, word154, word164]
theorem closed790 : ¬ possible 8 state790 := deadOf (by decide +kernel)

def state791 := [word59, word67, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed791 : ¬ possible 8 state791 := deadOf (by decide +kernel)

def state792 := [word46, word59, word67, word70, word89, word119, word154, word164]
theorem closed792 : ¬ possible 8 state792 := deadOf (by decide +kernel)

def state793 := [word15, word46, word59, word70, word89, word119, word154, word164]
theorem closed793 : ¬ possible 8 state793 := deadOf (by decide +kernel)

def state794 := [word59, word70, word89, word100, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed794 : ¬ possible 8 state794 := deadOf (by decide +kernel)

def state795 := [word46, word59, word70, word89, word100, word119, word154, word164]
theorem closed795 : ¬ possible 8 state795 := deadOf (by decide +kernel)

def state796 := [word24, word46, word59, word70, word89, word119, word154, word164]
theorem closed796 : ¬ possible 8 state796 := deadOf (by decide +kernel)

def state797 := [word59, word70, word89, word119, word134, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed797 : ¬ possible 8 state797 := deadOf (by decide +kernel)

def state798 := [word46, word59, word70, word89, word119, word134, word154, word164]
theorem closed798 : ¬ possible 8 state798 := deadOf (by decide +kernel)

def state799 := [word35, word46, word59, word70, word89, word119, word154, word164]
theorem closed799 : ¬ possible 8 state799 := deadOf (by decide +kernel)

def state800 := [word59, word70, word89, word119, word154, word164, word189]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed800 : ¬ possible 8 state800 := deadOf (by decide +kernel)

def state801 := [word46, word59, word70, word89, word119, word154, word164, word189]
theorem closed801 : ¬ possible 8 state801 := deadOf (by decide +kernel)

def state802 := [word46, word59, word70, word89, word119, word154, word164, word196]
theorem closed802 : ¬ possible 8 state802 := deadOf (by decide +kernel)

def state803 := [word8, word46, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed803 : ¬ possible 8 state803 := deadOf (by decide +kernel)

def state804 := [word46, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed804 : ¬ possible 8 state804 := deadOf (by decide +kernel)

def state805 := [word46, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed805 : ¬ possible 8 state805 := deadOf (by decide +kernel)

def state806 := [word46, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed806 : ¬ possible 8 state806 := deadOf (by decide +kernel)

def state807 := [word46, word59, word70, word83, word89, word119, word154, word164]
theorem closed807 : ¬ possible 8 state807 := deadOf (by decide +kernel)

def state808 := [word46, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed808 : ¬ possible 8 state808 := deadOf (by decide +kernel)

def state809 := [word46, word59, word70, word89, word110, word119, word154, word164]
theorem closed809 : ¬ possible 8 state809 := deadOf (by decide +kernel)

def state810 := [word46, word59, word70, word89, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed810 : ¬ possible 8 state810 := deadOf (by decide +kernel)

def state811 := [word46, word59, word70, word89, word112, word119, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed811 : ¬ possible 8 state811 := deadOf (by decide +kernel)

def state812 := [word46, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed812 : ¬ possible 8 state812 := deadOf (by decide +kernel)

def state813 := [word46, word59, word70, word89, word119, word154, word164, word187]
theorem closed813 : ¬ possible 8 state813 := deadOf (by decide +kernel)

def state814 := [word46, word59, word70, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed814 : ¬ possible 8 state814 := deadOf (by decide +kernel)

def state815 := [word46, word59, word70, word89, word119, word154, word164, word195]
theorem closed815 : ¬ possible 8 state815 := deadOf (by decide +kernel)

def state816 := [word46, word59, word70, word89, word119, word154, word164]
theorem closed816 : ¬ possible 9 state816 := by
  apply branchDead [state12, state790, state791, state792, state607, state793, state794, state795, state675, state796, state797, state798, state738, state799, state800, state801, state32, state112, state231, state262, state309, state339, state479, state502, state548, state569, state619, state620, state642, state682, state702, state744, state764, state765, state802, state803, state804, state805, state806, state807, state808, state809, state810, state811, state812, state813, state814, state815] (by decide +kernel) (by decide +kernel)
  exact (addDead closed12 (addDead closed790 (addDead closed791 (addDead closed792 (addDead closed607 (addDead closed793 (addDead closed794 (addDead closed795 (addDead closed675 (addDead closed796 (addDead closed797 (addDead closed798 (addDead closed738 (addDead closed799 (addDead closed800 (addDead closed801 (addDead closed32 (addDead closed112 (addDead closed231 (addDead closed262 (addDead closed309 (addDead closed339 (addDead closed479 (addDead closed502 (addDead closed548 (addDead closed569 (addDead closed619 (addDead closed620 (addDead closed642 (addDead closed682 (addDead closed702 (addDead closed744 (addDead closed764 (addDead closed765 (addDead closed802 (addDead closed803 (addDead closed804 (addDead closed805 (addDead closed806 (addDead closed807 (addDead closed808 (addDead closed809 (addDead closed810 (addDead closed811 (addDead closed812 (addDead closed813 (addDead closed814 (addDead closed815 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))

def state817 := [word55, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed817 : ¬ possible 8 state817 := deadOf (by decide +kernel)

def state818 := [word55, word59, word70, word89, word119, word154, word164, word196]
theorem closed818 : ¬ possible 8 state818 := deadOf (by decide +kernel)

def state819 := [word59, word70, word89, word119, word154, word164, word196, word202]
theorem closed819 : ¬ possible 8 state819 := deadOf (by decide +kernel)

def state820 := [word8, word59, word70, word89, word119, word154, word164, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed820 : ¬ possible 8 state820 := deadOf (by decide +kernel)

def state821 := [word59, word70, word89, word119, word146, word154, word164, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed821 : ¬ possible 8 state821 := deadOf (by decide +kernel)

def state822 := [word59, word70, word80, word89, word119, word154, word164, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed822 : ¬ possible 8 state822 := deadOf (by decide +kernel)

def state823 := [word59, word70, word89, word119, word154, word160, word164, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed823 : ¬ possible 8 state823 := deadOf (by decide +kernel)

def state824 := [word59, word70, word83, word89, word119, word154, word164, word196]
theorem closed824 : ¬ possible 8 state824 := deadOf (by decide +kernel)

def state825 := [word59, word70, word89, word119, word154, word164, word170, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed825 : ¬ possible 8 state825 := deadOf (by decide +kernel)

def state826 := [word59, word70, word88, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed826 : ¬ possible 8 state826 := deadOf (by decide +kernel)

def state827 := [word59, word70, word88, word89, word119, word154, word164, word196]
theorem closed827 : ¬ possible 8 state827 := deadOf (by decide +kernel)

def state828 := [word59, word70, word89, word110, word119, word154, word164, word196]
theorem closed828 : ¬ possible 8 state828 := deadOf (by decide +kernel)

def state829 := [word59, word70, word89, word119, word154, word164, word177, word196]
theorem closed829 : ¬ possible 8 state829 := deadOf (by decide +kernel)

def state830 := [word59, word70, word89, word112, word119, word154, word164, word196]
theorem closed830 : ¬ possible 8 state830 := deadOf (by decide +kernel)

def state831 := [word59, word70, word89, word119, word154, word164, word187, word196]
theorem closed831 : ¬ possible 8 state831 := deadOf (by decide +kernel)

def state832 := [word59, word70, word89, word116, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed832 : ¬ possible 8 state832 := deadOf (by decide +kernel)

def state833 := [word59, word70, word89, word116, word119, word154, word164, word196]
theorem closed833 : ¬ possible 8 state833 := deadOf (by decide +kernel)

def state834 := [word59, word70, word89, word119, word154, word164, word196, word200]
theorem closed834 : ¬ possible 8 state834 := deadOf (by decide +kernel)

def state835 := [word59, word70, word89, word119, word147, word154, word196]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed835 : ¬ possible 8 state835 := deadOf (by decide +kernel)

def state836 := [word59, word70, word89, word119, word147, word154, word164, word196]
theorem closed836 : ¬ possible 8 state836 := deadOf (by decide +kernel)

def state837 := [word59, word70, word89, word119, word154, word164, word195, word196]
theorem closed837 : ¬ possible 8 state837 := deadOf (by decide +kernel)

def state838 := [word59, word70, word89, word119, word153, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed838 : ¬ possible 8 state838 := deadOf (by decide +kernel)

def state839 := [word59, word70, word89, word119, word153, word154, word164, word196]
theorem closed839 : ¬ possible 8 state839 := deadOf (by decide +kernel)

def state840 := [word59, word70, word89, word119, word154, word164, word196, word198]
theorem closed840 : ¬ possible 8 state840 := deadOf (by decide +kernel)

def state841 := [word59, word70, word89, word119, word154, word164, word196]
theorem closed841 : ¬ possible 9 state841 := by
  apply branchDead [state33, state113, state232, state263, state310, state340, state480, state503, state549, state570, state817, state818, state184, state819, state621, state643, state683, state703, state745, state766, state802, state820, state821, state822, state823, state824, state825, state826, state827, state828, state829, state830, state831, state832, state833, state724, state834, state835, state836, state837, state838, state839, state787, state840] (by decide +kernel) (by decide +kernel)
  exact (addDead closed33 (addDead closed113 (addDead closed232 (addDead closed263 (addDead closed310 (addDead closed340 (addDead closed480 (addDead closed503 (addDead closed549 (addDead closed570 (addDead closed817 (addDead closed818 (addDead closed184 (addDead closed819 (addDead closed621 (addDead closed643 (addDead closed683 (addDead closed703 (addDead closed745 (addDead closed766 (addDead closed802 (addDead closed820 (addDead closed821 (addDead closed822 (addDead closed823 (addDead closed824 (addDead closed825 (addDead closed826 (addDead closed827 (addDead closed828 (addDead closed829 (addDead closed830 (addDead closed831 (addDead closed832 (addDead closed833 (addDead closed724 (addDead closed834 (addDead closed835 (addDead closed836 (addDead closed837 (addDead closed838 (addDead closed839 (addDead closed787 (addDead closed840 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))

def state842 := [word7, word8, word59, word70, word89, word119, word154, word164]
theorem closed842 : ¬ possible 8 state842 := deadOf (by decide +kernel)

def state843 := [word60, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed843 : ¬ possible 8 state843 := deadOf (by decide +kernel)

def state844 := [word8, word60, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed844 : ¬ possible 8 state844 := deadOf (by decide +kernel)

def state845 := [word59, word60, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed845 : ¬ possible 8 state845 := deadOf (by decide +kernel)

def state846 := [word8, word59, word60, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed846 : ¬ possible 8 state846 := deadOf (by decide +kernel)

def state847 := [word5, word8, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed847 : ¬ possible 8 state847 := deadOf (by decide +kernel)

def state848 := [word59, word70, word72, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed848 : ¬ possible 8 state848 := deadOf (by decide +kernel)

def state849 := [word8, word59, word70, word72, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed849 : ¬ possible 8 state849 := deadOf (by decide +kernel)

def state850 := [word1, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed850 : ¬ possible 8 state850 := deadOf (by decide +kernel)

def state851 := [word1, word8, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed851 : ¬ possible 8 state851 := deadOf (by decide +kernel)

def state852 := [word59, word70, word89, word119, word154, word155, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed852 : ¬ possible 8 state852 := deadOf (by decide +kernel)

def state853 := [word8, word59, word70, word89, word119, word154, word155, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed853 : ¬ possible 8 state853 := deadOf (by decide +kernel)

def state854 := [word2, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed854 : ¬ possible 8 state854 := deadOf (by decide +kernel)

def state855 := [word2, word8, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed855 : ¬ possible 8 state855 := deadOf (by decide +kernel)

def state856 := [word59, word70, word89, word119, word154, word164, word166]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed856 : ¬ possible 8 state856 := deadOf (by decide +kernel)

def state857 := [word8, word59, word70, word89, word119, word154, word164, word166]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed857 : ¬ possible 8 state857 := deadOf (by decide +kernel)

def state858 := [word8, word59, word70, word89, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed858 : ¬ possible 8 state858 := deadOf (by decide +kernel)

def state859 := [word8, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed859 : ¬ possible 8 state859 := deadOf (by decide +kernel)

def state860 := [word8, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed860 : ¬ possible 8 state860 := deadOf (by decide +kernel)

def state861 := [word8, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed861 : ¬ possible 8 state861 := deadOf (by decide +kernel)

def state862 := [word8, word59, word70, word83, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed862 : ¬ possible 8 state862 := deadOf (by decide +kernel)

def state863 := [word8, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed863 : ¬ possible 8 state863 := deadOf (by decide +kernel)

def state864 := [word8, word59, word70, word89, word110, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed864 : ¬ possible 8 state864 := deadOf (by decide +kernel)

def state865 := [word8, word59, word70, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed865 : ¬ possible 8 state865 := deadOf (by decide +kernel)

def state866 := [word8, word59, word70, word89, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed866 : ¬ possible 8 state866 := deadOf (by decide +kernel)

def state867 := [word8, word59, word70, word89, word112, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed867 : ¬ possible 8 state867 := deadOf (by decide +kernel)

def state868 := [word8, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed868 : ¬ possible 8 state868 := deadOf (by decide +kernel)

def state869 := [word8, word59, word70, word89, word119, word154, word164, word187]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed869 : ¬ possible 8 state869 := deadOf (by decide +kernel)

def state870 := [word8, word59, word70, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed870 : ¬ possible 8 state870 := deadOf (by decide +kernel)

def state871 := [word8, word59, word70, word89, word119, word154, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed871 : ¬ possible 8 state871 := deadOf (by decide +kernel)

def state872 := [word8, word59, word70, word89, word119, word154, word164]
theorem closed872 : ¬ possible 9 state872 := by
  apply branchDead [state202, state842, state843, state844, state845, state846, state599, state847, state848, state849, state850, state851, state852, state853, state854, state855, state856, state857, state34, state186, state233, state264, state311, state341, state481, state507, state550, state574, state622, state644, state684, state704, state746, state767, state803, state820, state858, state859, state860, state861, state862, state863, state864, state865, state866, state867, state868, state869, state870, state871] (by decide +kernel) (by decide +kernel)
  exact (addDead closed202 (addDead closed842 (addDead closed843 (addDead closed844 (addDead closed845 (addDead closed846 (addDead closed599 (addDead closed847 (addDead closed848 (addDead closed849 (addDead closed850 (addDead closed851 (addDead closed852 (addDead closed853 (addDead closed854 (addDead closed855 (addDead closed856 (addDead closed857 (addDead closed34 (addDead closed186 (addDead closed233 (addDead closed264 (addDead closed311 (addDead closed341 (addDead closed481 (addDead closed507 (addDead closed550 (addDead closed574 (addDead closed622 (addDead closed644 (addDead closed684 (addDead closed704 (addDead closed746 (addDead closed767 (addDead closed803 (addDead closed820 (addDead closed858 (addDead closed859 (addDead closed860 (addDead closed861 (addDead closed862 (addDead closed863 (addDead closed864 (addDead closed865 (addDead closed866 (addDead closed867 (addDead closed868 (addDead closed869 (addDead closed870 (addDead closed871 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))))

def state873 := [word32, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed873 : ¬ possible 8 state873 := deadOf (by decide +kernel)

def state874 := [word32, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed874 : ¬ possible 8 state874 := deadOf (by decide +kernel)

def state875 := [word32, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed875 : ¬ possible 8 state875 := deadOf (by decide +kernel)

def state876 := [word32, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed876 : ¬ possible 8 state876 := deadOf (by decide +kernel)

def state877 := [word33, word59, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed877 : ¬ possible 8 state877 := deadOf (by decide +kernel)

def state878 := [word33, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed878 : ¬ possible 8 state878 := deadOf (by decide +kernel)

def state879 := [word33, word59, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed879 : ¬ possible 8 state879 := deadOf (by decide +kernel)

def state880 := [word33, word59, word70, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed880 : ¬ possible 8 state880 := deadOf (by decide +kernel)

def state881 := [word59, word70, word80, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed881 : ¬ possible 8 state881 := deadOf (by decide +kernel)

def state882 := [word59, word70, word89, word119, word146, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed882 : ¬ possible 8 state882 := deadOf (by decide +kernel)

def state883 := [word59, word70, word83, word89, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed883 : ¬ possible 8 state883 := deadOf (by decide +kernel)

def state884 := [word59, word70, word89, word119, word146, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed884 : ¬ possible 8 state884 := deadOf (by decide +kernel)

def state885 := [word59, word70, word89, word110, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed885 : ¬ possible 8 state885 := deadOf (by decide +kernel)

def state886 := [word59, word70, word89, word119, word146, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed886 : ¬ possible 8 state886 := deadOf (by decide +kernel)

def state887 := [word59, word70, word89, word112, word119, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed887 : ¬ possible 8 state887 := deadOf (by decide +kernel)

def state888 := [word59, word70, word89, word119, word146, word154, word164, word187]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed888 : ¬ possible 8 state888 := deadOf (by decide +kernel)

def state889 := [word59, word70, word89, word119, word140, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed889 : ¬ possible 8 state889 := deadOf (by decide +kernel)

def state890 := [word59, word70, word89, word119, word140, word146, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed890 : ¬ possible 8 state890 := deadOf (by decide +kernel)

def state891 := [word59, word70, word89, word119, word140, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed891 : ¬ possible 8 state891 := deadOf (by decide +kernel)

def state892 := [word59, word70, word89, word119, word140, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed892 : ¬ possible 8 state892 := deadOf (by decide +kernel)

def state893 := [word59, word70, word89, word119, word142, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed893 : ¬ possible 8 state893 := deadOf (by decide +kernel)

def state894 := [word59, word70, word89, word119, word142, word146, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed894 : ¬ possible 8 state894 := deadOf (by decide +kernel)

def state895 := [word59, word70, word89, word119, word142, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed895 : ¬ possible 8 state895 := deadOf (by decide +kernel)

def state896 := [word59, word70, word89, word119, word142, word146, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed896 : ¬ possible 8 state896 := deadOf (by decide +kernel)

def state897 := [word59, word70, word89, word119, word146, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed897 : ¬ possible 8 state897 := deadOf (by decide +kernel)

def state898 := [word59, word70, word89, word119, word146, word154, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed898 : ¬ possible 8 state898 := deadOf (by decide +kernel)

def state899 := [word59, word70, word89, word119, word146, word154, word164]
theorem closed899 : ¬ possible 9 state899 := by
  apply branchDead [state35, state187, state234, state265, state312, state342, state873, state874, state875, state876, state482, state508, state551, state575, state623, state645, state685, state705, state877, state878, state879, state880, state747, state768, state804, state821, state858, state859, state881, state882, state883, state884, state885, state886, state887, state888, state889, state890, state891, state892, state893, state894, state895, state896, state897, state898] (by decide +kernel) (by decide +kernel)
  exact (addDead closed35 (addDead closed187 (addDead closed234 (addDead closed265 (addDead closed312 (addDead closed342 (addDead closed873 (addDead closed874 (addDead closed875 (addDead closed876 (addDead closed482 (addDead closed508 (addDead closed551 (addDead closed575 (addDead closed623 (addDead closed645 (addDead closed685 (addDead closed705 (addDead closed877 (addDead closed878 (addDead closed879 (addDead closed880 (addDead closed747 (addDead closed768 (addDead closed804 (addDead closed821 (addDead closed858 (addDead closed859 (addDead closed881 (addDead closed882 (addDead closed883 (addDead closed884 (addDead closed885 (addDead closed886 (addDead closed887 (addDead closed888 (addDead closed889 (addDead closed890 (addDead closed891 (addDead closed892 (addDead closed893 (addDead closed894 (addDead closed895 (addDead closed896 (addDead closed897 (addDead closed898 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))

def state900 := [word3, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed900 : ¬ possible 8 state900 := deadOf (by decide +kernel)

def state901 := [word59, word70, word89, word101, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed901 : ¬ possible 8 state901 := deadOf (by decide +kernel)

def state902 := [word59, word70, word80, word89, word101, word119, word154, word164]
theorem closed902 : ¬ possible 8 state902 := deadOf (by decide +kernel)

def state903 := [word13, word59, word70, word80, word89, word119, word154, word164]
theorem closed903 : ¬ possible 8 state903 := deadOf (by decide +kernel)

def state904 := [word59, word70, word89, word103, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed904 : ¬ possible 8 state904 := deadOf (by decide +kernel)

def state905 := [word59, word70, word80, word89, word103, word119, word154, word164]
theorem closed905 : ¬ possible 8 state905 := deadOf (by decide +kernel)

def state906 := [word1, word59, word70, word80, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed906 : ¬ possible 8 state906 := deadOf (by decide +kernel)

def state907 := [word59, word70, word89, word119, word144, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed907 : ¬ possible 8 state907 := deadOf (by decide +kernel)

def state908 := [word59, word70, word80, word89, word119, word144, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed908 : ¬ possible 8 state908 := deadOf (by decide +kernel)

def state909 := [word59, word70, word79, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed909 : ¬ possible 8 state909 := deadOf (by decide +kernel)

def state910 := [word59, word70, word79, word80, word89, word119, word154, word164]
theorem closed910 : ¬ possible 8 state910 := deadOf (by decide +kernel)

def state911 := [word59, word70, word89, word119, word154, word164, word168]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed911 : ¬ possible 8 state911 := deadOf (by decide +kernel)

def state912 := [word59, word70, word80, word89, word119, word154, word164, word168]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed912 : ¬ possible 8 state912 := deadOf (by decide +kernel)

def state913 := [word59, word70, word80, word89, word119, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed913 : ¬ possible 8 state913 := deadOf (by decide +kernel)

def state914 := [word59, word70, word80, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed914 : ¬ possible 8 state914 := deadOf (by decide +kernel)

def state915 := [word59, word70, word80, word83, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed915 : ¬ possible 8 state915 := deadOf (by decide +kernel)

def state916 := [word59, word70, word80, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed916 : ¬ possible 8 state916 := deadOf (by decide +kernel)

def state917 := [word59, word70, word80, word89, word110, word119, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed917 : ¬ possible 8 state917 := deadOf (by decide +kernel)

def state918 := [word59, word70, word80, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed918 : ¬ possible 8 state918 := deadOf (by decide +kernel)

def state919 := [word59, word70, word80, word89, word119, word154, word164, word177]
theorem closed919 : ¬ possible 8 state919 := deadOf (by decide +kernel)

def state920 := [word59, word70, word80, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed920 : ¬ possible 8 state920 := deadOf (by decide +kernel)

def state921 := [word59, word70, word80, word89, word119, word154, word164, word187]
theorem closed921 : ¬ possible 8 state921 := deadOf (by decide +kernel)

def state922 := [word59, word70, word80, word89, word119, word147, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed922 : ¬ possible 8 state922 := deadOf (by decide +kernel)

def state923 := [word59, word70, word80, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed923 : ¬ possible 8 state923 := deadOf (by decide +kernel)

def state924 := [word59, word70, word80, word89, word119, word154, word164, word195]
theorem closed924 : ¬ possible 8 state924 := deadOf (by decide +kernel)

def state925 := [word59, word70, word80, word89, word119, word154, word164]
theorem closed925 : ¬ possible 9 state925 := by
  apply branchDead [state36, state188, state206, state900, state901, state902, state235, state266, state313, state405, state483, state509, state552, state576, state603, state903, state904, state905, state624, state646, state686, state708, state748, state769, state805, state822, state850, state906, state907, state908, state909, state910, state911, state912, state860, state881, state913, state914, state915, state916, state917, state918, state919, state920, state921, state922, state923, state924] (by decide +kernel) (by decide +kernel)
  exact (addDead closed36 (addDead closed188 (addDead closed206 (addDead closed900 (addDead closed901 (addDead closed902 (addDead closed235 (addDead closed266 (addDead closed313 (addDead closed405 (addDead closed483 (addDead closed509 (addDead closed552 (addDead closed576 (addDead closed603 (addDead closed903 (addDead closed904 (addDead closed905 (addDead closed624 (addDead closed646 (addDead closed686 (addDead closed708 (addDead closed748 (addDead closed769 (addDead closed805 (addDead closed822 (addDead closed850 (addDead closed906 (addDead closed907 (addDead closed908 (addDead closed909 (addDead closed910 (addDead closed911 (addDead closed912 (addDead closed860 (addDead closed881 (addDead closed913 (addDead closed914 (addDead closed915 (addDead closed916 (addDead closed917 (addDead closed918 (addDead closed919 (addDead closed920 (addDead closed921 (addDead closed922 (addDead closed923 (addDead closed924 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))

def state926 := [word39, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed926 : ¬ possible 8 state926 := deadOf (by decide +kernel)

def state927 := [word39, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed927 : ¬ possible 8 state927 := deadOf (by decide +kernel)

def state928 := [word39, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed928 : ¬ possible 8 state928 := deadOf (by decide +kernel)

def state929 := [word39, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed929 : ¬ possible 8 state929 := deadOf (by decide +kernel)

def state930 := [word42, word59, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed930 : ¬ possible 8 state930 := deadOf (by decide +kernel)

def state931 := [word42, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed931 : ¬ possible 8 state931 := deadOf (by decide +kernel)

def state932 := [word42, word59, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed932 : ¬ possible 8 state932 := deadOf (by decide +kernel)

def state933 := [word42, word59, word70, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed933 : ¬ possible 8 state933 := deadOf (by decide +kernel)

def state934 := [word59, word70, word83, word89, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed934 : ¬ possible 8 state934 := deadOf (by decide +kernel)

def state935 := [word59, word70, word89, word119, word154, word160, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed935 : ¬ possible 8 state935 := deadOf (by decide +kernel)

def state936 := [word59, word70, word89, word110, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed936 : ¬ possible 8 state936 := deadOf (by decide +kernel)

def state937 := [word59, word70, word89, word119, word154, word160, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed937 : ¬ possible 8 state937 := deadOf (by decide +kernel)

def state938 := [word59, word70, word89, word111, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed938 : ¬ possible 8 state938 := deadOf (by decide +kernel)

def state939 := [word59, word70, word89, word111, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed939 : ¬ possible 8 state939 := deadOf (by decide +kernel)

def state940 := [word59, word70, word89, word111, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed940 : ¬ possible 8 state940 := deadOf (by decide +kernel)

def state941 := [word59, word70, word89, word111, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed941 : ¬ possible 8 state941 := deadOf (by decide +kernel)

def state942 := [word59, word70, word89, word112, word119, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed942 : ¬ possible 8 state942 := deadOf (by decide +kernel)

def state943 := [word59, word70, word89, word119, word154, word160, word164, word187]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed943 : ¬ possible 8 state943 := deadOf (by decide +kernel)

def state944 := [word59, word70, word89, word119, word147, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed944 : ¬ possible 8 state944 := deadOf (by decide +kernel)

def state945 := [word59, word70, word89, word119, word154, word160, word164, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed945 : ¬ possible 8 state945 := deadOf (by decide +kernel)

def state946 := [word59, word70, word89, word119, word149, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed946 : ¬ possible 8 state946 := deadOf (by decide +kernel)

def state947 := [word59, word70, word89, word119, word149, word154, word160]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed947 : ¬ possible 8 state947 := deadOf (by decide +kernel)

def state948 := [word59, word70, word89, word119, word149, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed948 : ¬ possible 8 state948 := deadOf (by decide +kernel)

def state949 := [word59, word70, word89, word119, word149, word154, word160, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed949 : ¬ possible 8 state949 := deadOf (by decide +kernel)

def state950 := [word59, word70, word89, word119, word154, word160, word164]
theorem closed950 : ¬ possible 9 state950 := by
  apply branchDead [state37, state189, state236, state267, state314, state406, state484, state510, state926, state927, state928, state929, state553, state577, state625, state647, state687, state709, state749, state770, state930, state931, state932, state933, state806, state823, state861, state882, state913, state914, state934, state935, state936, state937, state938, state939, state940, state941, state942, state943, state944, state945, state946, state947, state948, state949] (by decide +kernel) (by decide +kernel)
  exact (addDead closed37 (addDead closed189 (addDead closed236 (addDead closed267 (addDead closed314 (addDead closed406 (addDead closed484 (addDead closed510 (addDead closed926 (addDead closed927 (addDead closed928 (addDead closed929 (addDead closed553 (addDead closed577 (addDead closed625 (addDead closed647 (addDead closed687 (addDead closed709 (addDead closed749 (addDead closed770 (addDead closed930 (addDead closed931 (addDead closed932 (addDead closed933 (addDead closed806 (addDead closed823 (addDead closed861 (addDead closed882 (addDead closed913 (addDead closed914 (addDead closed934 (addDead closed935 (addDead closed936 (addDead closed937 (addDead closed938 (addDead closed939 (addDead closed940 (addDead closed941 (addDead closed942 (addDead closed943 (addDead closed944 (addDead closed945 (addDead closed946 (addDead closed947 (addDead closed948 (addDead closed949 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))

def state951 := [word9, word59, word70, word83, word89, word119, word154, word164]
theorem closed951 : ¬ possible 8 state951 := deadOf (by decide +kernel)

def state952 := [word59, word70, word89, word102, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed952 : ¬ possible 8 state952 := deadOf (by decide +kernel)

def state953 := [word59, word70, word83, word89, word102, word119, word154, word164]
theorem closed953 : ¬ possible 8 state953 := deadOf (by decide +kernel)

def state954 := [word15, word59, word70, word83, word89, word119, word154, word164]
theorem closed954 : ¬ possible 8 state954 := deadOf (by decide +kernel)

def state955 := [word59, word70, word89, word104, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed955 : ¬ possible 8 state955 := deadOf (by decide +kernel)

def state956 := [word59, word70, word83, word89, word104, word119, word154, word164]
theorem closed956 : ¬ possible 8 state956 := deadOf (by decide +kernel)

def state957 := [word2, word59, word70, word83, word89, word119, word154, word164]
theorem closed957 : ¬ possible 8 state957 := deadOf (by decide +kernel)

def state958 := [word59, word70, word89, word119, word145, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed958 : ¬ possible 8 state958 := deadOf (by decide +kernel)

def state959 := [word59, word70, word83, word89, word119, word145, word154, word164]
theorem closed959 : ¬ possible 8 state959 := deadOf (by decide +kernel)

def state960 := [word59, word70, word79, word83, word89, word119, word154, word164]
theorem closed960 : ¬ possible 8 state960 := deadOf (by decide +kernel)

def state961 := [word59, word70, word89, word119, word154, word159, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed961 : ¬ possible 8 state961 := deadOf (by decide +kernel)

def state962 := [word59, word70, word83, word89, word119, word154, word159, word164]
theorem closed962 : ¬ possible 8 state962 := deadOf (by decide +kernel)

def state963 := [word59, word70, word83, word89, word119, word154, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed963 : ¬ possible 8 state963 := deadOf (by decide +kernel)

def state964 := [word59, word70, word83, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed964 : ¬ possible 8 state964 := deadOf (by decide +kernel)

def state965 := [word59, word70, word83, word89, word110, word119, word154, word164]
theorem closed965 : ¬ possible 8 state965 := deadOf (by decide +kernel)

def state966 := [word59, word70, word83, word89, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed966 : ¬ possible 8 state966 := deadOf (by decide +kernel)

def state967 := [word59, word70, word83, word89, word112, word119, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed967 : ¬ possible 8 state967 := deadOf (by decide +kernel)

def state968 := [word59, word70, word83, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed968 : ¬ possible 8 state968 := deadOf (by decide +kernel)

def state969 := [word59, word70, word83, word89, word119, word154, word164, word187]
theorem closed969 : ¬ possible 8 state969 := deadOf (by decide +kernel)

def state970 := [word59, word70, word83, word89, word119, word147, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed970 : ¬ possible 8 state970 := deadOf (by decide +kernel)

def state971 := [word59, word70, word83, word89, word119, word147, word154, word164]
theorem closed971 : ¬ possible 8 state971 := deadOf (by decide +kernel)

def state972 := [word59, word70, word83, word89, word119, word154, word164, word195]
theorem closed972 : ¬ possible 8 state972 := deadOf (by decide +kernel)

def state973 := [word59, word70, word83, word89, word119, word154, word164]
theorem closed973 : ¬ possible 9 state973 := by
  apply branchDead [state38, state190, state210, state951, state952, state953, state237, state268, state315, state407, state485, state511, state554, state578, state607, state954, state955, state956, state626, state648, state688, state710, state750, state771, state807, state824, state854, state957, state958, state959, state909, state960, state961, state962, state862, state883, state915, state934, state963, state964, state965, state966, state967, state968, state969, state970, state971, state972] (by decide +kernel) (by decide +kernel)
  exact (addDead closed38 (addDead closed190 (addDead closed210 (addDead closed951 (addDead closed952 (addDead closed953 (addDead closed237 (addDead closed268 (addDead closed315 (addDead closed407 (addDead closed485 (addDead closed511 (addDead closed554 (addDead closed578 (addDead closed607 (addDead closed954 (addDead closed955 (addDead closed956 (addDead closed626 (addDead closed648 (addDead closed688 (addDead closed710 (addDead closed750 (addDead closed771 (addDead closed807 (addDead closed824 (addDead closed854 (addDead closed957 (addDead closed958 (addDead closed959 (addDead closed909 (addDead closed960 (addDead closed961 (addDead closed962 (addDead closed862 (addDead closed883 (addDead closed915 (addDead closed934 (addDead closed963 (addDead closed964 (addDead closed965 (addDead closed966 (addDead closed967 (addDead closed968 (addDead closed969 (addDead closed970 (addDead closed971 (addDead closed972 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))

def state974 := [word45, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed974 : ¬ possible 8 state974 := deadOf (by decide +kernel)

def state975 := [word45, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed975 : ¬ possible 8 state975 := deadOf (by decide +kernel)

def state976 := [word45, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed976 : ¬ possible 8 state976 := deadOf (by decide +kernel)

def state977 := [word45, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed977 : ¬ possible 8 state977 := deadOf (by decide +kernel)

def state978 := [word49, word59, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed978 : ¬ possible 8 state978 := deadOf (by decide +kernel)

def state979 := [word49, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed979 : ¬ possible 8 state979 := deadOf (by decide +kernel)

def state980 := [word49, word59, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed980 : ¬ possible 8 state980 := deadOf (by decide +kernel)

def state981 := [word49, word59, word70, word89, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed981 : ¬ possible 8 state981 := deadOf (by decide +kernel)

def state982 := [word59, word70, word89, word110, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed982 : ¬ possible 8 state982 := deadOf (by decide +kernel)

def state983 := [word59, word70, word89, word119, word154, word164, word170, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed983 : ¬ possible 8 state983 := deadOf (by decide +kernel)

def state984 := [word59, word70, word89, word112, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed984 : ¬ possible 8 state984 := deadOf (by decide +kernel)

def state985 := [word59, word70, word89, word119, word154, word164, word170, word187]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed985 : ¬ possible 8 state985 := deadOf (by decide +kernel)

def state986 := [word59, word70, word89, word113, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed986 : ¬ possible 8 state986 := deadOf (by decide +kernel)

def state987 := [word59, word70, word89, word113, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed987 : ¬ possible 8 state987 := deadOf (by decide +kernel)

def state988 := [word59, word70, word89, word113, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed988 : ¬ possible 8 state988 := deadOf (by decide +kernel)

def state989 := [word59, word70, word89, word113, word119, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed989 : ¬ possible 8 state989 := deadOf (by decide +kernel)

def state990 := [word59, word70, word89, word119, word147, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed990 : ¬ possible 8 state990 := deadOf (by decide +kernel)

def state991 := [word59, word70, word89, word119, word154, word164, word170, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed991 : ¬ possible 8 state991 := deadOf (by decide +kernel)

def state992 := [word59, word70, word89, word119, word148, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed992 : ¬ possible 8 state992 := deadOf (by decide +kernel)

def state993 := [word59, word70, word89, word119, word148, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed993 : ¬ possible 8 state993 := deadOf (by decide +kernel)

def state994 := [word59, word70, word89, word119, word148, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed994 : ¬ possible 8 state994 := deadOf (by decide +kernel)

def state995 := [word59, word70, word89, word119, word148, word154, word164, word170]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed995 : ¬ possible 8 state995 := deadOf (by decide +kernel)

def state996 := [word59, word70, word89, word119, word154, word164, word170]
theorem closed996 : ¬ possible 9 state996 := by
  apply branchDead [state39, state191, state238, state269, state316, state408, state486, state512, state555, state579, state974, state975, state976, state977, state627, state649, state689, state711, state751, state772, state808, state825, state978, state979, state980, state981, state863, state884, state916, state935, state963, state964, state982, state983, state984, state985, state986, state987, state988, state989, state990, state991, state992, state993, state994, state995] (by decide +kernel) (by decide +kernel)
  exact (addDead closed39 (addDead closed191 (addDead closed238 (addDead closed269 (addDead closed316 (addDead closed408 (addDead closed486 (addDead closed512 (addDead closed555 (addDead closed579 (addDead closed974 (addDead closed975 (addDead closed976 (addDead closed977 (addDead closed627 (addDead closed649 (addDead closed689 (addDead closed711 (addDead closed751 (addDead closed772 (addDead closed808 (addDead closed825 (addDead closed978 (addDead closed979 (addDead closed980 (addDead closed981 (addDead closed863 (addDead closed884 (addDead closed916 (addDead closed935 (addDead closed963 (addDead closed964 (addDead closed982 (addDead closed983 (addDead closed984 (addDead closed985 (addDead closed986 (addDead closed987 (addDead closed988 (addDead closed989 (addDead closed990 (addDead closed991 (addDead closed992 (addDead closed993 (addDead closed994 (addDead closed995 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))

def state997 := [word20, word59, word70, word89, word110, word119, word154, word164]
theorem closed997 : ¬ possible 8 state997 := deadOf (by decide +kernel)

def state998 := [word59, word70, word89, word119, word128, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed998 : ¬ possible 8 state998 := deadOf (by decide +kernel)

def state999 := [word59, word70, word89, word110, word119, word128, word154, word164]
theorem closed999 : ¬ possible 8 state999 := deadOf (by decide +kernel)

def state1000 := [word21, word59, word70, word89, word110, word119, word154, word164]
theorem closed1000 : ¬ possible 8 state1000 := deadOf (by decide +kernel)

def state1001 := [word59, word70, word89, word119, word135, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1001 : ¬ possible 8 state1001 := deadOf (by decide +kernel)

def state1002 := [word59, word70, word89, word110, word119, word135, word154, word164]
theorem closed1002 : ¬ possible 8 state1002 := deadOf (by decide +kernel)

def state1003 := [word1, word59, word70, word89, word110, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1003 : ¬ possible 8 state1003 := deadOf (by decide +kernel)

def state1004 := [word59, word70, word89, word119, word141, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1004 : ¬ possible 8 state1004 := deadOf (by decide +kernel)

def state1005 := [word59, word70, word89, word110, word119, word141, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1005 : ¬ possible 8 state1005 := deadOf (by decide +kernel)

def state1006 := [word59, word70, word89, word109, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1006 : ¬ possible 8 state1006 := deadOf (by decide +kernel)

def state1007 := [word59, word70, word89, word109, word110, word119, word154, word164]
theorem closed1007 : ¬ possible 8 state1007 := deadOf (by decide +kernel)

def state1008 := [word59, word70, word89, word119, word154, word164, word182]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1008 : ¬ possible 8 state1008 := deadOf (by decide +kernel)

def state1009 := [word59, word70, word89, word110, word119, word154, word164, word182]
theorem closed1009 : ¬ possible 8 state1009 := deadOf (by decide +kernel)

def state1010 := [word59, word70, word89, word110, word119, word154, word164, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1010 : ¬ possible 8 state1010 := deadOf (by decide +kernel)

def state1011 := [word59, word70, word89, word110, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1011 : ¬ possible 8 state1011 := deadOf (by decide +kernel)

def state1012 := [word59, word70, word89, word110, word119, word154, word164, word187]
theorem closed1012 : ¬ possible 8 state1012 := deadOf (by decide +kernel)

def state1013 := [word59, word70, word89, word110, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1013 : ¬ possible 8 state1013 := deadOf (by decide +kernel)

def state1014 := [word59, word70, word89, word110, word119, word154, word164, word195]
theorem closed1014 : ¬ possible 8 state1014 := deadOf (by decide +kernel)

def state1015 := [word59, word70, word89, word110, word119, word154, word164]
theorem closed1015 : ¬ possible 9 state1015 := by
  apply branchDead [state40, state192, state239, state276, state289, state997, state998, state999, state317, state409, state487, state515, state556, state582, state628, state656, state671, state1000, state1001, state1002, state690, state712, state752, state775, state809, state828, state850, state1003, state1004, state1005, state864, state865, state885, state917, state918, state936, state965, state982, state1006, state1007, state1008, state1009, state1010, state1011, state1012, state1013, state1014] (by decide +kernel) (by decide +kernel)
  exact (addDead closed40 (addDead closed192 (addDead closed239 (addDead closed276 (addDead closed289 (addDead closed997 (addDead closed998 (addDead closed999 (addDead closed317 (addDead closed409 (addDead closed487 (addDead closed515 (addDead closed556 (addDead closed582 (addDead closed628 (addDead closed656 (addDead closed671 (addDead closed1000 (addDead closed1001 (addDead closed1002 (addDead closed690 (addDead closed712 (addDead closed752 (addDead closed775 (addDead closed809 (addDead closed828 (addDead closed850 (addDead closed1003 (addDead closed1004 (addDead closed1005 (addDead closed864 (addDead closed865 (addDead closed885 (addDead closed917 (addDead closed918 (addDead closed936 (addDead closed965 (addDead closed982 (addDead closed1006 (addDead closed1007 (addDead closed1008 (addDead closed1009 (addDead closed1010 (addDead closed1011 (addDead closed1012 (addDead closed1013 (addDead closed1014 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))))

def state1016 := [word54, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1016 : ¬ possible 8 state1016 := deadOf (by decide +kernel)

def state1017 := [word54, word59, word70, word89, word119, word154, word164, word177]
theorem closed1017 : ¬ possible 8 state1017 := deadOf (by decide +kernel)

def state1018 := [word59, word70, word89, word119, word154, word164, word177, word180]
theorem closed1018 : ¬ possible 8 state1018 := deadOf (by decide +kernel)

def state1019 := [word59, word63, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1019 : ¬ possible 8 state1019 := deadOf (by decide +kernel)

def state1020 := [word59, word63, word70, word89, word119, word154, word164, word177]
theorem closed1020 : ¬ possible 8 state1020 := deadOf (by decide +kernel)

def state1021 := [word59, word70, word89, word119, word154, word164, word177, word192]
theorem closed1021 : ¬ possible 8 state1021 := deadOf (by decide +kernel)

def state1022 := [word59, word70, word81, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1022 : ¬ possible 8 state1022 := deadOf (by decide +kernel)

def state1023 := [word59, word70, word81, word89, word119, word154, word164, word177]
theorem closed1023 : ¬ possible 8 state1023 := deadOf (by decide +kernel)

def state1024 := [word59, word70, word89, word112, word119, word154, word164, word177]
theorem closed1024 : ¬ possible 8 state1024 := deadOf (by decide +kernel)

def state1025 := [word59, word70, word89, word119, word154, word164, word177, word187]
theorem closed1025 : ¬ possible 8 state1025 := deadOf (by decide +kernel)

def state1026 := [word59, word70, word89, word119, word147, word154, word164, word177]
theorem closed1026 : ¬ possible 8 state1026 := deadOf (by decide +kernel)

def state1027 := [word59, word70, word89, word119, word154, word164, word177, word195]
theorem closed1027 : ¬ possible 8 state1027 := deadOf (by decide +kernel)

def state1028 := [word59, word70, word89, word119, word154, word161]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1028 : ¬ possible 8 state1028 := deadOf (by decide +kernel)

def state1029 := [word59, word70, word89, word119, word154, word161, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1029 : ¬ possible 8 state1029 := deadOf (by decide +kernel)

def state1030 := [word59, word70, word89, word119, word154, word161, word177]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1030 : ¬ possible 8 state1030 := deadOf (by decide +kernel)

def state1031 := [word59, word70, word89, word119, word154, word161, word164, word177]
theorem closed1031 : ¬ possible 8 state1031 := deadOf (by decide +kernel)

def state1032 := [word59, word70, word89, word119, word154, word164, word203]
theorem closed1032 : ¬ possible 8 state1032 := deadOf (by decide +kernel)

def state1033 := [word59, word70, word89, word119, word154, word164, word177, word203]
theorem closed1033 : ¬ possible 8 state1033 := deadOf (by decide +kernel)

def state1034 := [word59, word70, word89, word119, word154, word164, word177]
theorem closed1034 : ¬ possible 9 state1034 := by
  apply branchDead [state41, state193, state240, state277, state318, state410, state488, state516, state557, state583, state1016, state1017, state416, state1018, state629, state657, state691, state713, state753, state776, state810, state829, state1019, state1020, state718, state1021, state866, state886, state919, state937, state966, state983, state1022, state1023, state1010, state1024, state1025, state1026, state1027, state1028, state1029, state1030, state1031, state1032, state1033] (by decide +kernel) (by decide +kernel)
  exact (addDead closed41 (addDead closed193 (addDead closed240 (addDead closed277 (addDead closed318 (addDead closed410 (addDead closed488 (addDead closed516 (addDead closed557 (addDead closed583 (addDead closed1016 (addDead closed1017 (addDead closed416 (addDead closed1018 (addDead closed629 (addDead closed657 (addDead closed691 (addDead closed713 (addDead closed753 (addDead closed776 (addDead closed810 (addDead closed829 (addDead closed1019 (addDead closed1020 (addDead closed718 (addDead closed1021 (addDead closed866 (addDead closed886 (addDead closed919 (addDead closed937 (addDead closed966 (addDead closed983 (addDead closed1022 (addDead closed1023 (addDead closed1010 (addDead closed1024 (addDead closed1025 (addDead closed1026 (addDead closed1027 (addDead closed1028 (addDead closed1029 (addDead closed1030 (addDead closed1031 (addDead closed1032 (addDead closed1033 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))

def state1035 := [word23, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1035 : ¬ possible 8 state1035 := deadOf (by decide +kernel)

def state1036 := [word59, word70, word89, word119, word129, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1036 : ¬ possible 8 state1036 := deadOf (by decide +kernel)

def state1037 := [word59, word70, word89, word112, word119, word129, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1037 : ¬ possible 8 state1037 := deadOf (by decide +kernel)

def state1038 := [word24, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1038 : ¬ possible 8 state1038 := deadOf (by decide +kernel)

def state1039 := [word59, word70, word89, word119, word136, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1039 : ¬ possible 8 state1039 := deadOf (by decide +kernel)

def state1040 := [word59, word70, word89, word112, word119, word136, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1040 : ¬ possible 8 state1040 := deadOf (by decide +kernel)

def state1041 := [word2, word59, word70, word89, word112, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1041 : ¬ possible 8 state1041 := deadOf (by decide +kernel)

def state1042 := [word59, word70, word89, word119, word143, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1042 : ¬ possible 8 state1042 := deadOf (by decide +kernel)

def state1043 := [word59, word70, word89, word112, word119, word143, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1043 : ¬ possible 8 state1043 := deadOf (by decide +kernel)

def state1044 := [word59, word70, word89, word109, word112, word119, word154, word164]
theorem closed1044 : ¬ possible 8 state1044 := deadOf (by decide +kernel)

def state1045 := [word59, word70, word89, word119, word154, word164, word174]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1045 : ¬ possible 8 state1045 := deadOf (by decide +kernel)

def state1046 := [word59, word70, word89, word112, word119, word154, word164, word174]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1046 : ¬ possible 8 state1046 := deadOf (by decide +kernel)

def state1047 := [word59, word70, word89, word112, word119, word154, word187]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1047 : ¬ possible 8 state1047 := deadOf (by decide +kernel)

def state1048 := [word59, word70, word89, word112, word119, word154, word164, word187]
theorem closed1048 : ¬ possible 8 state1048 := deadOf (by decide +kernel)

def state1049 := [word59, word70, word89, word112, word119, word147, word154]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1049 : ¬ possible 8 state1049 := deadOf (by decide +kernel)

def state1050 := [word59, word70, word89, word112, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1050 : ¬ possible 8 state1050 := deadOf (by decide +kernel)

def state1051 := [word59, word70, word89, word112, word119, word154, word164, word195]
theorem closed1051 : ¬ possible 8 state1051 := deadOf (by decide +kernel)

def state1052 := [word59, word70, word89, word112, word119, word154, word164]
theorem closed1052 : ¬ possible 9 state1052 := by
  apply branchDead [state42, state194, state241, state278, state293, state1035, state1036, state1037, state319, state411, state412, state489, state517, state558, state584, state585, state630, state658, state675, state1038, state1039, state1040, state692, state714, state754, state777, state811, state812, state830, state854, state1041, state1042, state1043, state867, state868, state887, state920, state942, state967, state968, state984, state1006, state1044, state1045, state1046, state1011, state1024, state1047, state1048, state1049, state1050, state1051] (by decide +kernel) (by decide +kernel)
  exact (addDead closed42 (addDead closed194 (addDead closed241 (addDead closed278 (addDead closed293 (addDead closed1035 (addDead closed1036 (addDead closed1037 (addDead closed319 (addDead closed411 (addDead closed412 (addDead closed489 (addDead closed517 (addDead closed558 (addDead closed584 (addDead closed585 (addDead closed630 (addDead closed658 (addDead closed675 (addDead closed1038 (addDead closed1039 (addDead closed1040 (addDead closed692 (addDead closed714 (addDead closed754 (addDead closed777 (addDead closed811 (addDead closed812 (addDead closed830 (addDead closed854 (addDead closed1041 (addDead closed1042 (addDead closed1043 (addDead closed867 (addDead closed868 (addDead closed887 (addDead closed920 (addDead closed942 (addDead closed967 (addDead closed968 (addDead closed984 (addDead closed1006 (addDead closed1044 (addDead closed1045 (addDead closed1046 (addDead closed1011 (addDead closed1024 (addDead closed1047 (addDead closed1048 (addDead closed1049 (addDead closed1050 (addDead closed1051 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))))))))))

def state1053 := [word58, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1053 : ¬ possible 8 state1053 := deadOf (by decide +kernel)

def state1054 := [word58, word59, word70, word89, word119, word154, word164, word187]
theorem closed1054 : ¬ possible 8 state1054 := deadOf (by decide +kernel)

def state1055 := [word59, word70, word89, word119, word154, word164, word187, word188]
theorem closed1055 : ¬ possible 8 state1055 := deadOf (by decide +kernel)

def state1056 := [word59, word66, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1056 : ¬ possible 8 state1056 := deadOf (by decide +kernel)

def state1057 := [word59, word66, word70, word89, word119, word154, word164, word187]
theorem closed1057 : ¬ possible 8 state1057 := deadOf (by decide +kernel)

def state1058 := [word59, word70, word89, word119, word154, word164, word187, word200]
theorem closed1058 : ¬ possible 8 state1058 := deadOf (by decide +kernel)

def state1059 := [word59, word70, word85, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1059 : ¬ possible 8 state1059 := deadOf (by decide +kernel)

def state1060 := [word59, word70, word85, word89, word119, word154, word164, word187]
theorem closed1060 : ¬ possible 8 state1060 := deadOf (by decide +kernel)

def state1061 := [word59, word70, word89, word119, word147, word154, word164, word187]
theorem closed1061 : ¬ possible 8 state1061 := deadOf (by decide +kernel)

def state1062 := [word59, word70, word89, word119, word154, word164, word187, word195]
theorem closed1062 : ¬ possible 8 state1062 := deadOf (by decide +kernel)

def state1063 := [word59, word70, word89, word119, word151, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1063 : ¬ possible 8 state1063 := deadOf (by decide +kernel)

def state1064 := [word59, word70, word89, word119, word151, word154, word164, word187]
theorem closed1064 : ¬ possible 8 state1064 := deadOf (by decide +kernel)

def state1065 := [word59, word70, word89, word119, word154, word164, word187, word203]
theorem closed1065 : ¬ possible 8 state1065 := deadOf (by decide +kernel)

def state1066 := [word59, word70, word89, word119, word154, word164, word187]
theorem closed1066 : ¬ possible 9 state1066 := by
  apply branchDead [state43, state195, state242, state279, state320, state413, state490, state518, state559, state586, state1053, state1054, state420, state1055, state631, state659, state693, state715, state755, state778, state813, state831, state1056, state1057, state724, state1058, state869, state888, state921, state943, state969, state985, state1059, state1060, state1012, state1025, state1047, state1048, state1061, state1062, state1063, state1064, state1032, state1065] (by decide +kernel) (by decide +kernel)
  exact (addDead closed43 (addDead closed195 (addDead closed242 (addDead closed279 (addDead closed320 (addDead closed413 (addDead closed490 (addDead closed518 (addDead closed559 (addDead closed586 (addDead closed1053 (addDead closed1054 (addDead closed420 (addDead closed1055 (addDead closed631 (addDead closed659 (addDead closed693 (addDead closed715 (addDead closed755 (addDead closed778 (addDead closed813 (addDead closed831 (addDead closed1056 (addDead closed1057 (addDead closed724 (addDead closed1058 (addDead closed869 (addDead closed888 (addDead closed921 (addDead closed943 (addDead closed969 (addDead closed985 (addDead closed1059 (addDead closed1060 (addDead closed1012 (addDead closed1025 (addDead closed1047 (addDead closed1048 (addDead closed1061 (addDead closed1062 (addDead closed1063 (addDead closed1064 (addDead closed1032 (addDead closed1065 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))

def state1067 := [word34, word59, word70, word89, word119, word147, word154, word164]
theorem closed1067 : ¬ possible 8 state1067 := deadOf (by decide +kernel)

def state1068 := [word59, word70, word89, word119, word154, word164, word172]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1068 : ¬ possible 8 state1068 := deadOf (by decide +kernel)

def state1069 := [word59, word70, word89, word119, word147, word154, word164, word172]
theorem closed1069 : ¬ possible 8 state1069 := deadOf (by decide +kernel)

def state1070 := [word35, word59, word70, word89, word119, word147, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1070 : ¬ possible 8 state1070 := deadOf (by decide +kernel)

def state1071 := [word59, word70, word89, word119, word154, word164, word190]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1071 : ¬ possible 8 state1071 := deadOf (by decide +kernel)

def state1072 := [word59, word70, word89, word119, word147, word154, word164, word190]
theorem closed1072 : ¬ possible 8 state1072 := deadOf (by decide +kernel)

def state1073 := [word59, word70, word79, word89, word119, word147, word154, word164]
theorem closed1073 : ¬ possible 8 state1073 := deadOf (by decide +kernel)

def state1074 := [word59, word70, word89, word119, word150, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1074 : ¬ possible 8 state1074 := deadOf (by decide +kernel)

def state1075 := [word59, word70, word89, word119, word147, word150, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1075 : ¬ possible 8 state1075 := deadOf (by decide +kernel)

def state1076 := [word59, word70, word89, word109, word119, word147, word154, word164]
theorem closed1076 : ¬ possible 8 state1076 := deadOf (by decide +kernel)

def state1077 := [word59, word70, word89, word119, word154, word164, word171]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1077 : ¬ possible 8 state1077 := deadOf (by decide +kernel)

def state1078 := [word59, word70, word89, word119, word147, word154, word164, word171]
theorem closed1078 : ¬ possible 8 state1078 := deadOf (by decide +kernel)

def state1079 := [word59, word70, word89, word119, word147, word154, word195]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1079 : ¬ possible 8 state1079 := deadOf (by decide +kernel)

def state1080 := [word59, word70, word89, word119, word147, word154, word164, word195]
theorem closed1080 : ¬ possible 8 state1080 := deadOf (by decide +kernel)

def state1081 := [word59, word70, word89, word119, word147, word154, word164]
theorem closed1081 : ¬ possible 9 state1081 := by
  apply branchDead [state44, state196, state243, state280, state321, state422, state466, state1067, state1068, state1069, state491, state522, state560, state590, state632, state660, state694, state726, state738, state1070, state1071, state1072, state756, state782, state783, state814, state835, state836, state870, state897, state909, state1073, state1074, state1075, state922, state923, state944, state970, state971, state990, state1006, state1076, state1077, state1078, state1013, state1026, state1049, state1050, state1061, state1079, state1080] (by decide +kernel) (by decide +kernel)
  exact (addDead closed44 (addDead closed196 (addDead closed243 (addDead closed280 (addDead closed321 (addDead closed422 (addDead closed466 (addDead closed1067 (addDead closed1068 (addDead closed1069 (addDead closed491 (addDead closed522 (addDead closed560 (addDead closed590 (addDead closed632 (addDead closed660 (addDead closed694 (addDead closed726 (addDead closed738 (addDead closed1070 (addDead closed1071 (addDead closed1072 (addDead closed756 (addDead closed782 (addDead closed783 (addDead closed814 (addDead closed835 (addDead closed836 (addDead closed870 (addDead closed897 (addDead closed909 (addDead closed1073 (addDead closed1074 (addDead closed1075 (addDead closed922 (addDead closed923 (addDead closed944 (addDead closed970 (addDead closed971 (addDead closed990 (addDead closed1006 (addDead closed1076 (addDead closed1077 (addDead closed1078 (addDead closed1013 (addDead closed1026 (addDead closed1049 (addDead closed1050 (addDead closed1061 (addDead closed1079 (addDead closed1080 (noneDead 8))))))))))))))))))))))))))))))))))))))))))))))))))))

def state1082 := [word56, word59, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1082 : ¬ possible 8 state1082 := deadOf (by decide +kernel)

def state1083 := [word56, word59, word70, word89, word119, word154, word164, word195]
theorem closed1083 : ¬ possible 8 state1083 := deadOf (by decide +kernel)

def state1084 := [word59, word70, word89, word119, word154, word164, word195, word199]
theorem closed1084 : ¬ possible 8 state1084 := deadOf (by decide +kernel)

def state1085 := [word59, word69, word70, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1085 : ¬ possible 8 state1085 := deadOf (by decide +kernel)

def state1086 := [word59, word69, word70, word89, word119, word154, word164, word195]
theorem closed1086 : ¬ possible 8 state1086 := deadOf (by decide +kernel)

def state1087 := [word59, word70, word89, word119, word154, word164, word195, word198]
theorem closed1087 : ¬ possible 8 state1087 := deadOf (by decide +kernel)

def state1088 := [word59, word70, word87, word89, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1088 : ¬ possible 8 state1088 := deadOf (by decide +kernel)

def state1089 := [word59, word70, word87, word89, word119, word154, word164, word195]
theorem closed1089 : ¬ possible 8 state1089 := deadOf (by decide +kernel)

def state1090 := [word59, word70, word89, word114, word119, word154, word164]
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem closed1090 : ¬ possible 8 state1090 := deadOf (by decide +kernel)

def state1091 := [word59, word70, word89, word114, word119, word154, word164, word195]
theorem closed1091 : ¬ possible 8 state1091 := deadOf (by decide +kernel)

def state1092 := [word59, word70, word89, word119, word154, word164, word195, word203]
theorem closed1092 : ¬ possible 8 state1092 := deadOf (by decide +kernel)

def state1093 := [word59, word70, word89, word119, word154, word164, word195]
theorem closed1093 : ¬ possible 9 state1093 := by
  apply branchDead [state45, state197, state244, state281, state322, state423, state492, state523, state561, state591, state1082, state1083, state526, state1084, state633, state661, state695, state727, state757, state784, state815, state837, state1085, state1086, state787, state1087, state871, state898, state924, state945, state972, state991, state1088, state1089, state1014, state1027, state1051, state1062, state1090, state1091, state1032, state1092, state1079, state1080] (by decide +kernel) (by decide +kernel)
  exact (addDead closed45 (addDead closed197 (addDead closed244 (addDead closed281 (addDead closed322 (addDead closed423 (addDead closed492 (addDead closed523 (addDead closed561 (addDead closed591 (addDead closed1082 (addDead closed1083 (addDead closed526 (addDead closed1084 (addDead closed633 (addDead closed661 (addDead closed695 (addDead closed727 (addDead closed757 (addDead closed784 (addDead closed815 (addDead closed837 (addDead closed1085 (addDead closed1086 (addDead closed787 (addDead closed1087 (addDead closed871 (addDead closed898 (addDead closed924 (addDead closed945 (addDead closed972 (addDead closed991 (addDead closed1088 (addDead closed1089 (addDead closed1014 (addDead closed1027 (addDead closed1051 (addDead closed1062 (addDead closed1090 (addDead closed1091 (addDead closed1032 (addDead closed1092 (addDead closed1079 (addDead closed1080 (noneDead 8)))))))))))))))))))))))))))))))))))))))))))))

def state1094 := [word59, word70, word89, word119, word154, word164]
theorem closed1094 : ¬ possible 10 state1094 := by
  apply branchDead [state46, state198, state245, state282, state323, state424, state493, state528, state562, state595, state634, state662, state696, state728, state758, state789, state816, state841, state872, state899, state925, state950, state973, state996, state1015, state1034, state1052, state1066, state1081, state1093] (by decide +kernel) (by decide +kernel)
  exact (addDead closed46 (addDead closed198 (addDead closed245 (addDead closed282 (addDead closed323 (addDead closed424 (addDead closed493 (addDead closed528 (addDead closed562 (addDead closed595 (addDead closed634 (addDead closed662 (addDead closed696 (addDead closed728 (addDead closed758 (addDead closed789 (addDead closed816 (addDead closed841 (addDead closed872 (addDead closed899 (addDead closed925 (addDead closed950 (addDead closed973 (addDead closed996 (addDead closed1015 (addDead closed1034 (addDead closed1052 (addDead closed1066 (addDead closed1081 (addDead closed1093 (noneDead 9)))))))))))))))))))))))))))))))

theorem root_excluded (m : ℕ) (hm : m ≤ 10) (S : Finset W) (hl : Live m 0 S) (hsub : ∀ a ∈ S, a ∈ inputs) : False := by
  classical
  let v := inputs.filter (fun a => decide (a ∈ S))
  have hv_nd : v.Nodup := inputs_nodup.filter _
  have hv_eq : v.toFinset = S := by
    ext a
    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub a h, h⟩⟩
  obtain ⟨idx, hidx, hvm⟩ := filter_eq_pickBitsW (fun a => decide (a ∈ S)) inputs
  have hidx_lt : idx < 64 := by simpa [inputs_len] using hidx
  have hsz := live_size hl
  rw [← hv_eq, List.toFinset_card_of_nodup hv_nd] at hsz
  have hcov := live_cover hl hv_eq
  have hroot : v.map BitVec.toNat ∈ rootsA 10 0 (inputs.map BitVec.toNat) := by
    unfold rootsA
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩, ?_⟩
    · rw [← pickBitsW_map, ← hvm]
    · rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · apply Nat.ble_eq_true_of_le
        rw [List.length_map]; omega
      · rw [ncuts_map, hcov, negOneP]
        exact Nat.beq_refl _
  let vs := isortW v
  have hvp : vs.Perm v := isortW_perm v
  have hvs_nd : vs.Nodup := hvp.nodup_iff.mpr hv_nd
  have hvs_eq : vs.toFinset = S := (List.toFinset_eq_of_perm _ _ hvp).trans hv_eq
  have hvs_map : vs.map BitVec.toNat = isort (v.map BitVec.toNat) := isortW_map v
  have uniqueRoot : rootsA 10 0 (inputs.map BitVec.toNat) = [inputs.map BitVec.toNat] := by decide +kernel
  rw [uniqueRoot, List.mem_singleton] at hroot
  have hcon : isort (inputs.map BitVec.toNat) = state1094 := by decide +kernel
  apply closed1094
  exact ⟨m, vs, hm, hvs_nd, hvs_map.trans ((congrArg isort hroot).trans hcon), hvs_eq.symm ▸ hl⟩

theorem main (C : Circuit) (hlegal : PEqualNP.MetaComplexity.FanInTwo C)
    (hsize : C.size ≤ 10) (hnot : ∀ g ∈ C.gates, g.op ≠ GateOp.not)
    (hrep : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = edgeTest x) : False := by
  obtain ⟨m, t, S, hm, ht, hl, hs⟩ := extract C.gates inputs hlegal (circuit_target C hlegal hrep)
  have hc : C.gates.countP (fun g => isNot g.op) = 0 := by
    apply List.countP_eq_zero.mpr
    intro g hg
    have h := hnot g hg
    cases e : g.op <;> simp_all [isNot]
  have et : t = 0 := by omega
  subst t
  exact root_excluded m (hm.trans hsize) S hl hs


end PEqualNP.Outside.V_meta_78743__k11_aux.Mono

open PEqualNP.Outside.V_meta_78743__k11_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.V_meta_78743__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583425631979648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909583425631979648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  refine ⟨upper,?_⟩
  intro t h
  by_contra! small
  obtain ⟨C,hm,sz,ev⟩ := toMono t h
  have legal : FanInTwo C := by
    intro g hg
    obtain ⟨op,ar⟩ := hm g hg
    refine ⟨?_,ar⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢
    rcases op with ho|ho
    · exact Or.inl ho
    · exact Or.inr (Or.inl ho)
  apply Mono.main C legal (by omega) _ ev
  intro g hg hnot
  have op := (hm g hg).1
  simp [hnot] at op
