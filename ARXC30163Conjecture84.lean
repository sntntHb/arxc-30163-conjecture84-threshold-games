/-
Copyright (c) 2026 sntntHb. All rights reserved.
Released under MIT license as described in the file LICENSE.
Standalone zero-import Lean 4.36.0 (standard library only, no Mathlib) formalization
of Conjecture 8.4 (Section 8, `Ct3r2`) of Freixas, Freixas, and Kurz (arXiv:1603.00329v2):
"Characterization of threshold functions: state of the art, some new contributions and open problems".
-/

namespace ARXC30163C84

/-! ## Section 1: Complete Simple Games (`t = 3, r = 2`), Weightedness, and Trade Robustness -/

/-- Three-coordinate coalitional vector `(c1, c2, c3)` for `t = 3` voter classes. -/
structure Vec3 where
  c1 : Nat
  c2 : Nat
  c3 : Nat
  deriving DecidableEq, Repr

def Vec3.add (x y : Vec3) : Vec3 :=
  ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def Vec3.smul (k : Nat) (x : Vec3) : Vec3 :=
  ⟨k * x.c1, k * x.c2, k * x.c3⟩

def sumVec3 (xs : List Vec3) : Vec3 :=
  xs.foldr Vec3.add ⟨0, 0, 0⟩

@[simp] theorem sumVec3_nil : sumVec3 [] = ⟨0, 0, 0⟩ := rfl
@[simp] theorem sumVec3_cons (x : Vec3) (xs : List Vec3) :
    sumVec3 (x :: xs) = Vec3.add x (sumVec3 xs) := rfl

/-- Membership in the box `Λ(n) = {x ∈ ℕ³ : x ≤ n}`. -/
def InBox (n x : Vec3) : Prop :=
  x.c1 ≤ n.c1 ∧ x.c2 ≤ n.c2 ∧ x.c3 ≤ n.c3

instance (n x : Vec3) : Decidable (InBox n x) :=
  inferInstanceAs (Decidable (x.c1 ≤ n.c1 ∧ x.c2 ≤ n.c2 ∧ x.c3 ≤ n.c3))

def p1N (x : Vec3) : Nat := x.c1
def p2N (x : Vec3) : Nat := x.c1 + x.c2
def p3N (x : Vec3) : Nat := x.c1 + x.c2 + x.c3

def p1 (x : Vec3) : Int := (x.c1 : Int)
def p2 (x : Vec3) : Int := (x.c1 : Int) + (x.c2 : Int)
def p3 (x : Vec3) : Int := (x.c1 : Int) + (x.c2 : Int) + (x.c3 : Int)

/-- Dominance partial order `x ⪯ y` by partial sums (`p1 x ≤ p1 y ∧ p2 x ≤ p2 y ∧ p3 x ≤ p3 y`). -/
def ShiftLe (x y : Vec3) : Prop :=
  p1N x ≤ p1N y ∧ p2N x ≤ p2N y ∧ p3N x ≤ p3N y

instance (x y : Vec3) : Decidable (ShiftLe x y) :=
  inferInstanceAs (Decidable (p1N x ≤ p1N y ∧ p2N x ≤ p2N y ∧ p3N x ≤ p3N y))

theorem shiftLe_refl (x : Vec3) : ShiftLe x x := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem shiftLe_trans {x y z : Vec3} (hxy : ShiftLe x y) (hyz : ShiftLe y z) : ShiftLe x z :=
  ⟨Nat.le_trans hxy.1 hyz.1, Nat.le_trans hxy.2.1 hyz.2.1, Nat.le_trans hxy.2.2 hyz.2.2⟩

/-- Carreras–Freixas (`theo:CF96`) invariants for complete simple games with `t = 3` voter types
and `r = 2` shift-minimal winning coalition types `m1, m2`, ordered lexicographically by partial sums. -/
def ValidT3R2 (n m1 m2 : Vec3) : Prop :=
  n.c1 > 0 ∧ n.c2 > 0 ∧ n.c3 > 0 ∧
  InBox n m1 ∧ InBox n m2 ∧
  ¬ ShiftLe m1 m2 ∧ ¬ ShiftLe m2 m1 ∧
  ((m1.c1 > 0 ∧ m1.c2 < n.c2) ∨ (m2.c1 > 0 ∧ m2.c2 < n.c2)) ∧
  ((m1.c2 > 0 ∧ m1.c3 < n.c3) ∨ (m2.c2 > 0 ∧ m2.c3 < n.c3)) ∧
  (p1N m1 > p1N m2 ∨ (p1N m1 = p1N m2 ∧ p2N m1 > p2N m2))

def Wins (m1 m2 x : Vec3) : Prop :=
  ShiftLe m1 x ∨ ShiftLe m2 x

def Loses (m1 m2 x : Vec3) : Prop :=
  ¬ Wins m1 m2 x

theorem wins_upward {m1 m2 x y : Vec3} (hw : Wins m1 m2 x) (hxy : ShiftLe x y) :
    Wins m1 m2 y := by
  rcases hw with h1 | h2
  · exact Or.inl (shiftLe_trans h1 hxy)
  · exact Or.inr (shiftLe_trans h2 hxy)

theorem loses_downward {m1 m2 x y : Vec3} (hl : Loses m1 m2 y) (hxy : ShiftLe x y) :
    Loses m1 m2 x := fun hw => hl (wins_upward hw hxy)

/-- Weightedness of `(n, {m1, m2})`: nonnegative integer weights `w1 > w2 > w3 ≥ 0`
and threshold `q` separating winning and losing vectors in `Λ(n)`. -/
def Weighted (n m1 m2 : Vec3) : Prop :=
  ∃ w1 w2 w3 q : Nat, w1 > w2 ∧ w2 > w3 ∧
    ∀ x : Vec3, InBox n x →
      (Wins m1 m2 x ↔ w1 * x.c1 + w2 * x.c2 + w3 * x.c3 ≥ q)

/-- Player-level coalition in a 3-class complete game with class sizes `n.c1, n.c2, n.c3`. -/
abbrev Coalition (n : Vec3) :=
  (Fin n.c1 → Bool) × (Fin n.c2 → Bool) × (Fin n.c3 → Bool)

def countFinBool (N : Nat) (f : Fin N → Bool) : Nat :=
  (List.finRange N).countP f

theorem countFinBool_le (N : Nat) (f : Fin N → Bool) : countFinBool N f ≤ N := by
  unfold countFinBool
  calc (List.finRange N).countP f ≤ (List.finRange N).length := List.countP_le_length
    _ = N := List.length_finRange

def coalitionVec (n : Vec3) (c : Coalition n) : Vec3 :=
  ⟨countFinBool n.c1 c.1, countFinBool n.c2 c.2.1, countFinBool n.c3 c.2.2⟩

theorem coalitionVec_inBox (n : Vec3) (c : Coalition n) : InBox n (coalitionVec n c) :=
  ⟨countFinBool_le _ _, countFinBool_le _ _, countFinBool_le _ _⟩

def countPlayer {N : Nat} (xs : List (Fin N → Bool)) (i : Fin N) : Nat :=
  xs.countP (fun f => f i)

def SamePlayerProfile (n : Vec3) (xs ys : List (Coalition n)) : Prop :=
  (∀ i : Fin n.c1, countPlayer (xs.map (·.1)) i = countPlayer (ys.map (·.1)) i) ∧
  (∀ i : Fin n.c2, countPlayer (xs.map (·.2.1)) i = countPlayer (ys.map (·.2.1)) i) ∧
  (∀ i : Fin n.c3, countPlayer (xs.map (·.2.2)) i = countPlayer (ys.map (·.2.2)) i)

/-- Standard player-level `k`-trade robustness: no `j ≤ k` winning coalitions can be
traded into `j` losing coalitions preserving every individual player's multiplicity. -/
def PlayerTradeRobust (n m1 m2 : Vec3) (k : Nat) : Prop :=
  ∀ xs ys : List (Coalition n),
    0 < xs.length → xs.length ≤ k → xs.length = ys.length →
    (∀ c ∈ xs, Wins m1 m2 (coalitionVec n c)) →
    (∀ c ∈ ys, Loses m1 m2 (coalitionVec n c)) →
    ¬ SamePlayerProfile n xs ys

/-- Vector-level `k`-trade robustness on `Λ(n)`. -/
def VectorTradeRobust (n m1 m2 : Vec3) (k : Nat) : Prop :=
  ∀ xs ys : List Vec3,
    0 < xs.length → xs.length ≤ k → xs.length = ys.length →
    (∀ x ∈ xs, InBox n x ∧ Wins m1 m2 x) →
    (∀ y ∈ ys, InBox n y ∧ Loses m1 m2 y) →
    sumVec3 xs ≠ sumVec3 ys

private theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem sum_map_countP_swap {α β : Type} (l : List α) (r : List β) (p : α → β → Bool) :
    (l.map (fun a => r.countP (p a))).sum = (r.map (fun b => l.countP (fun a => p a b))).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction r with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ← ih]; rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsplit : (r.map (fun b => (a :: as).countP (fun x => p x b))).sum =
        (r.map (fun b => as.countP (fun x => p x b) + (if p a b then 1 else 0))).sum := by
      congr 1
      apply List.map_congr_left
      intro b _
      rw [List.countP_cons]
    rw [hsplit, sum_map_add]
    have hsingle : r.countP (p a) = (r.map (fun b => if p a b then 1 else 0)).sum := by
      clear hsplit ih
      induction r with
      | nil => simp
      | cons b bs ihb =>
        rw [List.countP_cons, List.map_cons, List.sum_cons, ihb]
        cases p a b <;> simp <;> omega
    rw [hsingle]
    omega

private theorem mod_add_inj (N start t1 t2 : Nat) (h1 : t1 < t2) (h2 : t2 < N) :
    (start + t1) % N ≠ (start + t2) % N := by
  intro heq
  have hd : t2 - t1 < N := by omega
  have hpos : 0 < t2 - t1 := by omega
  have hst : start + t2 = (start + t1) + (t2 - t1) := by omega
  have hmod : ((start + t1) + (t2 - t1)) % N = (start + t1) % N := by
    rw [← hst]; exact heq.symm
  rw [Nat.add_mod, Nat.mod_eq_of_lt hd] at hmod
  have hlt1 := Nat.mod_lt (start + t1) (by omega : 0 < N)
  by_cases hge : (start + t1) % N + (t2 - t1) < N
  · rw [Nat.mod_eq_of_lt hge] at hmod
    omega
  · have hge' : N ≤ (start + t1) % N + (t2 - t1) := Nat.le_of_not_lt hge
    have hsub : (start + t1) % N + (t2 - t1) - N < N := by omega
    rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt hsub] at hmod
    omega

private theorem countP_range_mod_eq (N start len v : Nat) (hlen : len ≤ N) :
    (List.range len).countP (fun t => decide ((start + t) % N == v)) =
      if (∃ t, t < len ∧ (start + t) % N = v) then 1 else 0 := by
  induction len with
  | zero => simp
  | succ k ih =>
    have hle : k ≤ N := Nat.le_of_succ_le hlen
    have ihk := ih hle
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add, ihk]
    by_cases hk_hit : (start + k) % N = v
    · have hno : ¬ ∃ t, t < k ∧ (start + t) % N = v := by
        rintro ⟨t, htk, htv⟩
        exact mod_add_inj N start t k htk hlen (htv.trans hk_hit.symm)
      have hex : ∃ t, t < k + 1 ∧ (start + t) % N = v := ⟨k, Nat.lt_succ_self k, hk_hit⟩
      simp [hk_hit, hno, hex]
    · have hiff : (∃ t, t < k + 1 ∧ (start + t) % N = v) ↔ (∃ t, t < k ∧ (start + t) % N = v) := by
        constructor
        · rintro ⟨t, ht, htv⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
          · exact ⟨t, h, htv⟩
          · exact absurd htv hk_hit
        · rintro ⟨t, ht, htv⟩
          exact ⟨t, Nat.lt_succ_of_lt ht, htv⟩
      simp [hk_hit, hiff]

private theorem countP_finRange_eq_one (N u : Nat) (hu : u < N) :
    (List.finRange N).countP (fun i : Fin N => decide (u == i.val)) = 1 := by
  let l := List.finRange N
  have hl : l.Nodup := List.nodup_finRange N
  have hmem : (⟨u, hu⟩ : Fin N) ∈ l := List.mem_finRange _
  have hgen : ∀ (xs : List (Fin N)), xs.Nodup →
      xs.countP (fun i => decide (u == i.val)) = if (∃ i ∈ xs, u = i.val) then 1 else 0 := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have ihs := ih hnd.2
      rw [List.countP_cons, ihs]
      by_cases hx : u = x.val
      · have hno : ¬ ∃ i ∈ xs, u = i.val := by
          rintro ⟨i, hi, hui⟩
          have : x = i := Fin.ext (hx.symm.trans hui)
          exact hnd.1 (this ▸ hi)
        simp [hx]
        intro i hi heq
        exact hno ⟨i, hi, hx.trans heq⟩
      · simp [hx]
  rw [hgen l hl]
  have hex : ∃ i ∈ l, u = i.val := ⟨⟨u, hu⟩, hmem, rfl⟩
  simp [hex]

private def cyclicPred (N start len : Nat) : Fin N → Bool :=
  fun i => decide (∃ t, t < len ∧ (start + t) % N = i.val)

private theorem countFinBool_cyclicPred (N start len : Nat) (hN : 0 < N) (hlen : len ≤ N) :
    countFinBool N (cyclicPred N start len) = len := by
  unfold countFinBool cyclicPred
  have hpt : ∀ i : Fin N,
      (if (decide (∃ t, t < len ∧ (start + t) % N = i.val)) then 1 else 0) =
        (List.range len).countP (fun t => decide ((start + t) % N == i.val)) := by
    intro i
    rw [countP_range_mod_eq N start len i.val hlen]
    split <;> simp_all
  have hsum : (List.finRange N).countP (fun i : Fin N => decide (∃ t, t < len ∧ (start + t) % N = i.val)) =
      ((List.finRange N).map (fun i : Fin N => (List.range len).countP (fun t => decide ((start + t) % N == i.val)))).sum := by
    clear hpt
    have : ∀ (xs : List (Fin N)),
        xs.countP (fun i : Fin N => decide (∃ t, t < len ∧ (start + t) % N = i.val)) =
          (xs.map (fun i : Fin N => (List.range len).countP (fun t => decide ((start + t) % N == i.val)))).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons i is ih =>
        rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
        rw [countP_range_mod_eq N start len i.val hlen]
        split <;> simp_all <;> omega
    exact this (List.finRange N)
  rw [hsum, sum_map_countP_swap (List.finRange N) (List.range len) (fun i t => decide ((start + t) % N == i.val))]
  have hall : (List.range len).map (fun t => (List.finRange N).countP (fun i : Fin N => decide ((start + t) % N == i.val))) =
      (List.range len).map (fun _ => 1) := by
    apply List.map_congr_left
    intro t _
    exact countP_finRange_eq_one N ((start + t) % N) (Nat.mod_lt _ hN)
  rw [hall]
  have hones : ∀ k : Nat, ((List.range k).map (fun _ => 1)).sum = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp
  exact hones len

private def buildClassFuncs (N start : Nat) : List Nat → List (Fin N → Bool)
  | [] => []
  | l :: ls => cyclicPred N start l :: buildClassFuncs N (start + l) ls

private theorem buildClassFuncs_length (N start : Nat) (lens : List Nat) :
    (buildClassFuncs N start lens).length = lens.length := by
  induction lens generalizing start with
  | nil => rfl
  | cons l ls ih => simp [buildClassFuncs, ih]

private theorem buildClassFuncs_vec_match (N start : Nat) (hN : 0 < N) (lens : List Nat)
    (hlens : ∀ l ∈ lens, l ≤ N) :
    ∀ j : Nat, (hj : j < lens.length) →
      countFinBool N ((buildClassFuncs N start lens)[j]'(by rw [buildClassFuncs_length]; exact hj)) = lens[j] := by
  induction lens generalizing start with
  | nil => intro j hj; simp at hj
  | cons l ls ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [buildClassFuncs, List.getElem_cons_zero]
      exact countFinBool_cyclicPred N start l hN (hlens l (by simp))
    | succ j =>
      simp only [buildClassFuncs, List.getElem_cons_succ]
      exact ih (start + l) (fun x hx => hlens x (by simp [hx])) j (by simp at hj; omega)

private theorem buildClassFuncs_player_count (N start : Nat) (lens : List Nat)
    (hlens : ∀ l ∈ lens, l ≤ N) (i : Fin N) :
    countPlayer (buildClassFuncs N start lens) i =
      (List.range lens.sum).countP (fun u => decide ((start + u) % N == i.val)) := by
  induction lens generalizing start with
  | nil => simp [buildClassFuncs, countPlayer]
  | cons l ls ih =>
    simp only [buildClassFuncs, countPlayer, List.countP_cons, List.sum_cons]
    have ihs := ih (start + l) (fun x hx => hlens x (by simp [hx]))
    unfold countPlayer at ihs
    rw [ihs]
    have hsplit : List.range (l + ls.sum) = List.range l ++ (List.range ls.sum).map (fun u => l + u) := by
      clear ihs hlens
      induction ls.sum with
      | zero => simp
      | succ s ihs' =>
        rw [Nat.add_succ, List.range_succ, List.range_succ, List.map_append, List.map_cons,
            List.map_nil, ihs', List.append_assoc]
    rw [hsplit, List.countP_append]
    have hmap : ((List.range ls.sum).map (fun u => l + u)).countP (fun u => decide ((start + u) % N == i.val)) =
        (List.range ls.sum).countP (fun u => decide ((start + l + u) % N == i.val)) := by
      clear ihs hsplit hlens
      induction (List.range ls.sum) with
      | nil => simp
      | cons u us ihu =>
        simp only [List.map_cons, List.countP_cons, ihu, Nat.add_assoc]
    rw [hmap]
    have hhead : (if cyclicPred N start l i = true then 1 else 0) =
        (List.range l).countP (fun t => decide ((start + t) % N == i.val)) := by
      rw [countP_range_mod_eq N start l i.val (hlens l (by simp))]
      unfold cyclicPred
      split <;> simp_all
    omega

theorem playerTradeRobust_iff_vectorTradeRobust (n m1 m2 : Vec3) (hn : n.c1 > 0 ∧ n.c2 > 0 ∧ n.c3 > 0) (k : Nat) :
    PlayerTradeRobust n m1 m2 k ↔ VectorTradeRobust n m1 m2 k := by
  constructor
  · intro hPTR xs ys hpos hle hlen hxs hys hsum
    have hxs1 : ∀ x ∈ xs.map (·.c1), x ≤ n.c1 := fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩; exact (hxs v hv).1.1
    have hxs2 : ∀ x ∈ xs.map (·.c2), x ≤ n.c2 := fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩; exact (hxs v hv).1.2.1
    have hxs3 : ∀ x ∈ xs.map (·.c3), x ≤ n.c3 := fun x hx => by
      rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩; exact (hxs v hv).1.2.2
    have hys1 : ∀ y ∈ ys.map (·.c1), y ≤ n.c1 := fun y hy => by
      rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩; exact (hys v hv).1.1
    have hys2 : ∀ y ∈ ys.map (·.c2), y ≤ n.c2 := fun y hy => by
      rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩; exact (hys v hv).1.2.1
    have hys3 : ∀ y ∈ ys.map (·.c3), y ≤ n.c3 := fun y hy => by
      rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩; exact (hys v hv).1.2.2
    let f1x := buildClassFuncs n.c1 0 (xs.map (·.c1))
    let f2x := buildClassFuncs n.c2 0 (xs.map (·.c2))
    let f3x := buildClassFuncs n.c3 0 (xs.map (·.c3))
    let f1y := buildClassFuncs n.c1 0 (ys.map (·.c1))
    let f2y := buildClassFuncs n.c2 0 (ys.map (·.c2))
    let f3y := buildClassFuncs n.c3 0 (ys.map (·.c3))
    let cxs : List (Coalition n) := List.ofFn (fun j : Fin xs.length =>
      (f1x[j.val]'(by simp [f1x, buildClassFuncs_length]),
       f2x[j.val]'(by simp [f2x, buildClassFuncs_length]),
       f3x[j.val]'(by simp [f3x, buildClassFuncs_length])))
    let cys : List (Coalition n) := List.ofFn (fun j : Fin ys.length =>
      (f1y[j.val]'(by simp [f1y, buildClassFuncs_length]),
       f2y[j.val]'(by simp [f2y, buildClassFuncs_length]),
       f3y[j.val]'(by simp [f3y, buildClassFuncs_length])))
    have sum_proj : ∀ zs : List Vec3,
        (zs.map (·.c1)).sum = (sumVec3 zs).c1 ∧
        (zs.map (·.c2)).sum = (sumVec3 zs).c2 ∧
        (zs.map (·.c3)).sum = (sumVec3 zs).c3 := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ih => simp [Vec3.add, ih]
    have hs1 := (sum_proj xs).1.trans (congrArg Vec3.c1 hsum) |>.trans (sum_proj ys).1.symm
    have hs2 := (sum_proj xs).2.1.trans (congrArg Vec3.c2 hsum) |>.trans (sum_proj ys).2.1.symm
    have hs3 := (sum_proj xs).2.2.trans (congrArg Vec3.c3 hsum) |>.trans (sum_proj ys).2.2.symm
    have hmap_ofFn : ∀ {α : Type} (m : Nat) (g : Fin m → α), (List.ofFn g).length = m :=
      fun _ _ => List.length_ofFn
    have hcxs_map1 : cxs.map (·.1) = f1x := by
      apply List.ext_getElem
      · simp [cxs, f1x, buildClassFuncs_length]
      · intro j hj1 hj2; simp [cxs]
    have hcxs_map2 : cxs.map (·.2.1) = f2x := by
      apply List.ext_getElem
      · simp [cxs, f2x, buildClassFuncs_length]
      · intro j hj1 hj2; simp [cxs]
    have hcxs_map3 : cxs.map (·.2.2) = f3x := by
      apply List.ext_getElem
      · simp [cxs, f3x, buildClassFuncs_length]
      · intro j hj1 hj2; simp [cxs]
    have hcys_map1 : cys.map (·.1) = f1y := by
      apply List.ext_getElem
      · simp [cys, f1y, buildClassFuncs_length]
      · intro j hj1 hj2; simp [cys]
    have hcys_map2 : cys.map (·.2.1) = f2y := by
      apply List.ext_getElem
      · simp [cys, f2y, buildClassFuncs_length]
      · intro j hj1 hj2; simp [cys]
    have hcys_map3 : cys.map (·.2.2) = f3y := by
      apply List.ext_getElem
      · simp [cys, f3y, buildClassFuncs_length]
      · intro j hj1 hj2; simp [cys]
    have hcxs_wins : ∀ c ∈ cxs, Wins m1 m2 (coalitionVec n c) := by
      intro c hc
      rcases List.mem_ofFn.mp hc with ⟨j, rfl⟩
      have hvec : coalitionVec n (f1x[j.val]'(by simp [f1x, buildClassFuncs_length]),
          f2x[j.val]'(by simp [f2x, buildClassFuncs_length]),
          f3x[j.val]'(by simp [f3x, buildClassFuncs_length])) = xs[j.val] := by
        have e1 := buildClassFuncs_vec_match n.c1 0 hn.1 (xs.map (·.c1)) hxs1 j.val (by simp)
        have e2 := buildClassFuncs_vec_match n.c2 0 hn.2.1 (xs.map (·.c2)) hxs2 j.val (by simp)
        have e3 := buildClassFuncs_vec_match n.c3 0 hn.2.2 (xs.map (·.c3)) hxs3 j.val (by simp)
        simp only [List.getElem_map] at e1 e2 e3
        cases hxv : xs[j.val] with
        | mk a b c' =>
          simp [coalitionVec, f1x, f2x, f3x] at e1 e2 e3 ⊢
          exact ⟨e1.trans (congrArg Vec3.c1 hxv), e2.trans (congrArg Vec3.c2 hxv), e3.trans (congrArg Vec3.c3 hxv)⟩
      rw [hvec]
      exact (hxs xs[j.val] (List.getElem_mem _)).2
    have hcys_loses : ∀ c ∈ cys, Loses m1 m2 (coalitionVec n c) := by
      intro c hc
      rcases List.mem_ofFn.mp hc with ⟨j, rfl⟩
      have hvec : coalitionVec n (f1y[j.val]'(by simp [f1y, buildClassFuncs_length]),
          f2y[j.val]'(by simp [f2y, buildClassFuncs_length]),
          f3y[j.val]'(by simp [f3y, buildClassFuncs_length])) = ys[j.val] := by
        have e1 := buildClassFuncs_vec_match n.c1 0 hn.1 (ys.map (·.c1)) hys1 j.val (by simp)
        have e2 := buildClassFuncs_vec_match n.c2 0 hn.2.1 (ys.map (·.c2)) hys2 j.val (by simp)
        have e3 := buildClassFuncs_vec_match n.c3 0 hn.2.2 (ys.map (·.c3)) hys3 j.val (by simp)
        simp only [List.getElem_map] at e1 e2 e3
        cases hyv : ys[j.val] with
        | mk a b c' =>
          simp [coalitionVec, f1y, f2y, f3y] at e1 e2 e3 ⊢
          exact ⟨e1.trans (congrArg Vec3.c1 hyv), e2.trans (congrArg Vec3.c2 hyv), e3.trans (congrArg Vec3.c3 hyv)⟩
      rw [hvec]
      exact (hys ys[j.val] (List.getElem_mem _)).2
    have hprof : SamePlayerProfile n cxs cys := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        rw [hcxs_map1, hcys_map1, buildClassFuncs_player_count n.c1 0 _ hxs1 i,
            buildClassFuncs_player_count n.c1 0 _ hys1 i, hs1]
      · intro i
        rw [hcxs_map2, hcys_map2, buildClassFuncs_player_count n.c2 0 _ hxs2 i,
            buildClassFuncs_player_count n.c2 0 _ hys2 i, hs2]
      · intro i
        rw [hcxs_map3, hcys_map3, buildClassFuncs_player_count n.c3 0 _ hxs3 i,
            buildClassFuncs_player_count n.c3 0 _ hys3 i, hs3]
    exact hPTR cxs cys (by simp [cxs, hpos]) (by simp [cxs, hle]) (by simp [cxs, cys, hlen])
      hcxs_wins hcys_loses hprof
  · intro hVTR xs ys hpos hle hlen hxs hys hprof
    have hsum_class : ∀ (N : Nat) (as bs : List (Fin N → Bool)),
        (∀ i : Fin N, countPlayer as i = countPlayer bs i) →
        (as.map (countFinBool N)).sum = (bs.map (countFinBool N)).sum := by
      intro N as bs heq
      have h1 : (as.map (countFinBool N)).sum =
          ((List.finRange N).map (countPlayer as)).sum := by
        unfold countFinBool countPlayer
        exact sum_map_countP_swap as (List.finRange N) (fun f i => f i)
      have h2 : (bs.map (countFinBool N)).sum =
          ((List.finRange N).map (countPlayer bs)).sum := by
        unfold countFinBool countPlayer
        exact sum_map_countP_swap bs (List.finRange N) (fun f i => f i)
      rw [h1, h2]
      congr 1
      apply List.map_congr_left
      intro i _
      exact heq i
    have s1 := hsum_class n.c1 (xs.map (·.1)) (ys.map (·.1)) hprof.1
    have s2 := hsum_class n.c2 (xs.map (·.2.1)) (ys.map (·.2.1)) hprof.2.1
    have s3 := hsum_class n.c3 (xs.map (·.2.2)) (ys.map (·.2.2)) hprof.2.2
    have hfold : ∀ (zs : List (Coalition n)),
        (sumVec3 (zs.map (coalitionVec n))).c1 = ((zs.map (·.1)).map (countFinBool n.c1)).sum ∧
        (sumVec3 (zs.map (coalitionVec n))).c2 = ((zs.map (·.2.1)).map (countFinBool n.c2)).sum ∧
        (sumVec3 (zs.map (coalitionVec n))).c3 = ((zs.map (·.2.2)).map (countFinBool n.c3)).sum := by
      intro zs
      induction zs with
      | nil => simp
      | cons z zs ih => simp [Vec3.add, coalitionVec, ih]
    have hx_sum := hfold xs
    have hy_sum := hfold ys
    have hvec_sum : sumVec3 (xs.map (coalitionVec n)) = sumVec3 (ys.map (coalitionVec n)) := by
      cases h1 : sumVec3 (xs.map (coalitionVec n)) with | mk a b c =>
      cases h2 : sumVec3 (ys.map (coalitionVec n)) with | mk d e f =>
      simp only [h1, h2] at hx_sum hy_sum
      congr <;> omega
    exact hVTR (xs.map (coalitionVec n)) (ys.map (coalitionVec n))
      (by simp [hpos]) (by simp [hle]) (by simp [hlen])
      (fun v hv => by rcases List.mem_map.mp hv with ⟨c, hc, rfl⟩; exact ⟨coalitionVec_inBox n c, hxs c hc⟩)
      (fun v hv => by rcases List.mem_map.mp hv with ⟨c, hc, rfl⟩; exact ⟨coalitionVec_inBox n c, hys c hc⟩)
      hvec_sum

/-! ## Section 2: Universal `t = 3` Partial-Sum-to-`2`-Trade Lifting Theorem -/

private theorem min_le_left_int (a b : Int) : min a b ≤ a := by omega
private theorem min_le_right_int (a b : Int) : min a b ≤ b := by omega
private theorem le_min_int {a b c : Int} (hab : a ≤ b) (hac : a ≤ c) : a ≤ min b c := by omega
private theorem max_le_int {a b c : Int} (hac : a ≤ c) (hbc : b ≤ c) : max a b ≤ c := by omega
private theorem left_le_max_int (a b : Int) : a ≤ max a b := by omega
private theorem right_le_max_int (a b : Int) : b ≤ max a b := by omega
private theorem min_add_left_int (a b c : Int) : a + min b c = min (a + b) (a + c) := by omega

private theorem not_shiftLe {a b : Vec3} (h : ¬ ShiftLe a b) :
    b.c1 < a.c1 ∨ b.c1 + b.c2 < a.c1 + a.c2 ∨ b.c1 + b.c2 + b.c3 < a.c1 + a.c2 + a.c3 := by
  by_cases h1 : a.c1 ≤ b.c1
  · by_cases h2 : a.c1 + a.c2 ≤ b.c1 + b.c2
    · by_cases h3 : a.c1 + a.c2 + a.c3 ≤ b.c1 + b.c2 + b.c3
      · exact False.elim (h ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

private theorem l1_bounds (n1 S1 A1 : Int) :
    0 ≤ max 0 (max (S1 - n1) A1) ∧
    S1 - n1 ≤ max 0 (max (S1 - n1) A1) ∧
    A1 ≤ max 0 (max (S1 - n1) A1) := by omega

private theorem u1_bounds (n1 S1 B1 : Int) :
    min n1 (min S1 (S1 - B1)) ≤ n1 ∧
    min n1 (min S1 (S1 - B1)) ≤ S1 ∧
    min n1 (min S1 (S1 - B1)) ≤ S1 - B1 := by omega

private theorem l2_bounds (n2 S2 : Int) :
    0 ≤ max 0 (S2 - n2) ∧ S2 - n2 ≤ max 0 (S2 - n2) := by omega

private theorem u2_bounds (n2 S2 : Int) :
    min n2 S2 ≤ n2 ∧ min n2 S2 ≤ S2 := by omega

private theorem l12_bounds (A2 A3 U3 : Int) :
    A2 ≤ max A2 (A3 - U3) ∧ A3 - U3 ≤ max A2 (A3 - U3) := by omega

private theorem u12_bounds (S1 S2 S3 B2 B3 L3 : Int) :
    min (S1 + S2 - B2) (S1 + S2 + S3 - B3 - L3) ≤ S1 + S2 - B2 ∧
    min (S1 + S2 - B2) (S1 + S2 + S3 - B3 - L3) ≤ S1 + S2 + S3 - B3 - L3 := by omega

private theorem max2_bounds (a b : Int) : a ≤ max a b ∧ b ≤ max a b := by omega

private theorem max2_le_bounds {a b c : Int} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by omega

/-- Exact Fourier–Motzkin feasibility condition for splitting a target sum `S = (S1, S2, S3)`
into `w1 + w2 = S` inside `Λ(n)` with `P(w1) ≥ A` and `P(w2) ≥ B`. -/
def CanSplitAbove (n : Vec3) (S1 S2 S3 A1 A2 A3 B1 B2 B3 : Int) : Prop :=
  let L1 := max 0 (max (S1 - n.c1) A1)
  let U1 := min (n.c1 : Int) (min S1 (S1 - B1))
  let L2 := max 0 (S2 - n.c2)
  let U2 := min (n.c2 : Int) S2
  let L3 := max 0 (S3 - n.c3)
  let U3 := min (n.c3 : Int) S3
  let L12 := max A2 (A3 - U3)
  let U12 := min (S1 + S2 - B2) (S1 + S2 + S3 - B3 - L3)
  let L1p := max L1 (L12 - U2)
  let U1p := min U1 (U12 - L2)
  0 ≤ S1 ∧ S1 ≤ 2 * (n.c1 : Int) ∧
  0 ≤ S2 ∧ S2 ≤ 2 * (n.c2 : Int) ∧
  0 ≤ S3 ∧ S3 ≤ 2 * (n.c3 : Int) ∧
  A3 + B3 ≤ S1 + S2 + S3 ∧
  L1 ≤ U1 ∧ L2 ≤ U2 ∧ L3 ≤ U3 ∧
  L12 ≤ U12 ∧ L1p ≤ U1p

theorem splitAboveWitness (n : Vec3) (S1 S2 S3 A1 A2 A3 B1 B2 B3 : Int)
    (h : CanSplitAbove n S1 S2 S3 A1 A2 A3 B1 B2 B3) :
    ∃ w1 w2 : Vec3, InBox n w1 ∧ InBox n w2 ∧
      (w1.c1 : Int) + w2.c1 = S1 ∧ (w1.c2 : Int) + w2.c2 = S2 ∧ (w1.c3 : Int) + w2.c3 = S3 ∧
      A1 ≤ p1 w1 ∧ A2 ≤ p2 w1 ∧ A3 ≤ p3 w1 ∧
      B1 ≤ p1 w2 ∧ B2 ≤ p2 w2 ∧ B3 ≤ p3 w2 := by
  dsimp only [CanSplitAbove] at h
  have hL1 := l1_bounds n.c1 S1 A1
  have hU1 := u1_bounds n.c1 S1 B1
  have hL2 := l2_bounds n.c2 S2
  have hU2 := u2_bounds n.c2 S2
  have hL3 := l2_bounds n.c3 S3
  have hU3 := u2_bounds n.c3 S3
  generalize h_L1 : max 0 (max (S1 - ↑n.c1) A1) = L1 at *
  generalize h_U1 : min (↑n.c1 : Int) (min S1 (S1 - B1)) = U1 at *
  generalize h_L2 : max 0 (S2 - ↑n.c2) = L2 at *
  generalize h_U2 : min (↑n.c2 : Int) S2 = U2 at *
  generalize h_L3 : max 0 (S3 - ↑n.c3) = L3 at *
  generalize h_U3 : min (↑n.c3 : Int) S3 = U3 at *
  have hL12 := l12_bounds A2 A3 U3
  have hU12 := u12_bounds S1 S2 S3 B2 B3 L3
  generalize h_L12 : max A2 (A3 - U3) = L12 at *
  generalize h_U12 : min (S1 + S2 - B2) (S1 + S2 + S3 - B3 - L3) = U12 at *
  rcases h with ⟨hs1_lo, hs1_hi, hs2_lo, hs2_hi, hs3_lo, hs3_hi, hsum3, hLU1, hLU2, hLU3, hLU12, hLU1p⟩
  have hx1_lo := max2_bounds L1 (L12 - U2)
  have hx1_hi1 : max L1 (L12 - U2) ≤ U1 := Int.le_trans hLU1p (min_le_left_int _ _)
  have hx1_hi2 : max L1 (L12 - U2) ≤ U12 - L2 := Int.le_trans hLU1p (min_le_right_int _ _)
  generalize h_x1 : max L1 (L12 - U2) = x1 at *
  have hx2_lo := max2_bounds L2 (L12 - x1)
  have hx2_hi1 : max L2 (L12 - x1) ≤ U2 := max2_le_bounds hLU2 (by omega)
  have hx2_hi2 : max L2 (L12 - x1) ≤ U12 - x1 := max2_le_bounds (by omega) (by omega)
  generalize h_x2 : max L2 (L12 - x1) = x2 at *
  have hx3_lo := max2_bounds L3 (A3 - x1 - x2)
  have hx3_hi1 : max L3 (A3 - x1 - x2) ≤ U3 := max2_le_bounds hLU3 (by omega)
  have hx3_hi2 : max L3 (A3 - x1 - x2) ≤ S1 + S2 + S3 - B3 - x1 - x2 := max2_le_bounds (by omega) (by omega)
  generalize h_x3 : max L3 (A3 - x1 - x2) = x3 at *
  refine ⟨⟨x1.toNat, x2.toNat, x3.toNat⟩, ⟨(S1 - x1).toNat, (S2 - x2).toNat, (S3 - x3).toNat⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [InBox, p1, p2, p3] <;> omega

private def BadAbove (n1 n2 _n3 S1 S2 S3 A1 A2 A3 B1 B2 B3 : Int) : Prop :=
  (A2 > S2 + n1 ∨ A3 > S3 + n1 + n2 ∨ A3 > S2 + S3 + n1 ∨ B1 + A3 > S1 + S3 + n2) ∨
  (B2 > S2 + n1 ∨ B3 > S3 + n1 + n2 ∨ B3 > S2 + S3 + n1 ∨ A1 + B3 > S1 + S3 + n2)

private theorem canSplitAbove_of_not_bad (n : Vec3) (S1 S2 S3 A1 A2 A3 B1 B2 B3 : Int)
    (hboxS : 0 ≤ S1 ∧ S1 ≤ 2 * (n.c1 : Int) ∧ 0 ≤ S2 ∧ S2 ≤ 2 * (n.c2 : Int) ∧ 0 ≤ S3 ∧ S3 ≤ 2 * (n.c3 : Int))
    (hA : 0 ≤ A1 ∧ A1 ≤ A2 ∧ A2 ≤ A3 ∧ A1 ≤ n.c1 ∧ A2 - A1 ≤ n.c2 ∧ A3 - A2 ≤ n.c3)
    (hB : 0 ≤ B1 ∧ B1 ≤ B2 ∧ B2 ≤ B3 ∧ B1 ≤ n.c1 ∧ B2 - B1 ≤ n.c2 ∧ B3 - B2 ≤ n.c3)
    (hsum1 : A1 + B1 ≤ S1) (hsum2 : A2 + B2 ≤ S1 + S2) (hsum3 : A3 + B3 ≤ S1 + S2 + S3)
    (hnb : ¬ BadAbove n.c1 n.c2 n.c3 S1 S2 S3 A1 A2 A3 B1 B2 B3) :
    CanSplitAbove n S1 S2 S3 A1 A2 A3 B1 B2 B3 := by
  have hb1 : A2 ≤ S2 + n.c1 := Classical.byContradiction fun h => hnb (Or.inl (Or.inl (by omega)))
  have hb2 : A3 ≤ S3 + n.c1 + n.c2 := Classical.byContradiction fun h => hnb (Or.inl (Or.inr (Or.inl (by omega))))
  have hb3 : A3 ≤ S2 + S3 + n.c1 := Classical.byContradiction fun h => hnb (Or.inl (Or.inr (Or.inr (Or.inl (by omega)))))
  have hb4 : B1 + A3 ≤ S1 + S3 + n.c2 := Classical.byContradiction fun h => hnb (Or.inl (Or.inr (Or.inr (Or.inr (by omega)))))
  have hb5 : B2 ≤ S2 + n.c1 := Classical.byContradiction fun h => hnb (Or.inr (Or.inl (by omega)))
  have hb6 : B3 ≤ S3 + n.c1 + n.c2 := Classical.byContradiction fun h => hnb (Or.inr (Or.inr (Or.inl (by omega))))
  have hb7 : B3 ≤ S2 + S3 + n.c1 := Classical.byContradiction fun h => hnb (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  have hb8 : A1 + B3 ≤ S1 + S3 + n.c2 := Classical.byContradiction fun h => hnb (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  dsimp only [CanSplitAbove]
  refine ⟨hboxS.1, hboxS.2.1, hboxS.2.2.1, hboxS.2.2.2.1, hboxS.2.2.2.2.1, hboxS.2.2.2.2.2, hsum3,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply max_le_int
    · exact le_min_int (by omega) (le_min_int (by omega) (by omega))
    · apply max_le_int <;> exact le_min_int (by omega) (le_min_int (by omega) (by omega))
  · exact max_le_int (le_min_int (by omega) (by omega)) (le_min_int (by omega) (by omega))
  · exact max_le_int (le_min_int (by omega) (by omega)) (le_min_int (by omega) (by omega))
  · have hU3 := u2_bounds n.c3 S3
    have hL3 := l2_bounds n.c3 S3
    generalize h_U3 : min (↑n.c3 : Int) S3 = U3 at hU3
    generalize h_L3 : max 0 (S3 - ↑n.c3) = L3 at hL3
    apply max_le_int <;> exact le_min_int (by omega) (by omega)
  · have hL1 := l1_bounds n.c1 S1 A1
    have hU1 := u1_bounds n.c1 S1 B1
    have hL2 := l2_bounds n.c2 S2
    have hU2 := u2_bounds n.c2 S2
    have hL3 := l2_bounds n.c3 S3
    have hU3 := u2_bounds n.c3 S3
    have hL12 := l12_bounds A2 A3 (min (↑n.c3 : Int) S3)
    have hU12 := u12_bounds S1 S2 S3 B2 B3 (max 0 (S3 - ↑n.c3))
    generalize h_L1 : max 0 (max (S1 - ↑n.c1) A1) = L1 at hL1
    generalize h_U1 : min (↑n.c1 : Int) (min S1 (S1 - B1)) = U1 at hU1
    generalize h_L2 : max 0 (S2 - ↑n.c2) = L2 at hL2
    generalize h_U2 : min (↑n.c2 : Int) S2 = U2 at hU2
    generalize h_L3 : max 0 (S3 - ↑n.c3) = L3 at hL3 hU12
    generalize h_U3 : min (↑n.c3 : Int) S3 = U3 at hU3 hL12
    generalize h_L12 : max A2 (A3 - U3) = L12 at hL12
    generalize h_U12 : min (S1 + S2 - B2) (S1 + S2 + S3 - B3 - L3) = U12 at hU12
    apply max_le_int
    · apply le_min_int
      · omega
      · have : L1 + L2 ≤ S1 + S2 - B2 ∧ L1 + L2 ≤ S1 + S2 + S3 - B3 - L3 := by omega
        omega
    · apply le_min_int
      · have : L12 ≤ U1 + U2 := by omega
        omega
      · have : L12 + L2 ≤ U12 + U2 := by
          have : L12 ≤ U12 := by omega
          have : L2 ≤ U2 := by omega
          omega
        omega

private theorem not_both_badHalf (n1 n2 n3 a11 a12 a13 a21 a22 a23 y11 y12 y13 y21 y22 y23 : Int)
    (ha1 : 0 ≤ a11 ∧ a11 ≤ n1 ∧ 0 ≤ a12 ∧ a12 ≤ n2 ∧ 0 ≤ a13 ∧ a13 ≤ n3)
    (ha2 : 0 ≤ a21 ∧ a21 ≤ n1 ∧ 0 ≤ a22 ∧ a22 ≤ n2 ∧ 0 ≤ a23 ∧ a23 ≤ n3)
    (hy1 : 0 ≤ y11 ∧ y11 ≤ n1 ∧ 0 ≤ y12 ∧ y12 ≤ n2 ∧ 0 ≤ y13 ∧ y13 ≤ n3)
    (hy2 : 0 ≤ y21 ∧ y21 ≤ n1 ∧ 0 ≤ y22 ∧ y22 ≤ n2 ∧ 0 ≤ y23 ∧ y23 ≤ n3)
    (h1 : a11 + a21 ≤ y11 + y21)
    (h2 : a11 + a12 + a21 + a22 ≤ y11 + y12 + y21 + y22)
    (h3 : a11 + a12 + a13 + a21 + a22 + a23 ≤ y11 + y12 + y13 + y21 + y22 + y23)
    (hbad_ab : a11 + a12 > y12 + y22 + n1 ∨ a11 + a12 + a13 > y13 + y23 + n1 + n2 ∨
      a11 + a12 + a13 > y12 + y22 + y13 + y23 + n1 ∨ a21 + a11 + a12 + a13 > y11 + y21 + y13 + y23 + n2)
    (hbad_be : (n1 + n2 - y11 - y12) > (2 * n2 - a12 - a22) + n1 ∨
      (n1 + n2 + n3 - y11 - y12 - y13) > (2 * n3 - a13 - a23) + n1 + n2 ∨
      (n1 + n2 + n3 - y11 - y12 - y13) > (2 * n2 - a12 - a22) + (2 * n3 - a13 - a23) + n1 ∨
      (n1 - y21) + (n1 + n2 + n3 - y11 - y12 - y13) > (2 * n1 - a11 - a21) + (2 * n3 - a13 - a23) + n2) :
    False := by
  rcases hbad_ab with c1 | c2 | c3 | c4 <;>
    rcases hbad_be with d1 | d2 | d3 | d4 <;> omega

/-- Universal `t = 3` Partial-Sum-to-`2`-Trade Lifting Theorem:
for any game whose winning predicate is upward-closed under `ShiftLe` (arbitrary `r`),
if winning vectors `m1, m2 ∈ Λ(n)` and losing vectors `y1, y2 ∈ Λ(n)` satisfy
`P(m1) + P(m2) ≤ P(y1) + P(y2)`, then `(n, m1, m2)` admits an explicit `2`-trade. -/
theorem psum2_implies_not_2TR (n m1 m2 a1 a2 y1 y2 : Vec3)
    (hm1 : InBox n a1 ∧ Wins m1 m2 a1) (hm2 : InBox n a2 ∧ Wins m1 m2 a2)
    (hy1 : InBox n y1 ∧ Loses m1 m2 y1) (hy2 : InBox n y2 ∧ Loses m1 m2 y2)
    (h1 : p1N a1 + p1N a2 ≤ p1N y1 + p1N y2)
    (h2 : p2N a1 + p2N a2 ≤ p2N y1 + p2N y2)
    (h3 : p3N a1 + p3N a2 ≤ p3N y1 + p3N y2) :
    ¬ VectorTradeRobust n m1 m2 2 := by
  intro hVTR
  rcases hm1.1 with ⟨ha11, ha12, ha13⟩
  rcases hm2.1 with ⟨ha21, ha22, ha23⟩
  rcases hy1.1 with ⟨hy11, hy12, hy13⟩
  rcases hy2.1 with ⟨hy21, hy22, hy23⟩
  simp only [p1N, p2N, p3N] at h1 h2 h3
  have ha1_i : 0 ≤ (a1.c1 : Int) ∧ (a1.c1 : Int) ≤ n.c1 ∧ 0 ≤ (a1.c2 : Int) ∧ (a1.c2 : Int) ≤ n.c2 ∧ 0 ≤ (a1.c3 : Int) ∧ (a1.c3 : Int) ≤ n.c3 := by omega
  have ha2_i : 0 ≤ (a2.c1 : Int) ∧ (a2.c1 : Int) ≤ n.c1 ∧ 0 ≤ (a2.c2 : Int) ∧ (a2.c2 : Int) ≤ n.c2 ∧ 0 ≤ (a2.c3 : Int) ∧ (a2.c3 : Int) ≤ n.c3 := by omega
  have hy1_i : 0 ≤ (y1.c1 : Int) ∧ (y1.c1 : Int) ≤ n.c1 ∧ 0 ≤ (y1.c2 : Int) ∧ (y1.c2 : Int) ≤ n.c2 ∧ 0 ≤ (y1.c3 : Int) ∧ (y1.c3 : Int) ≤ n.c3 := by omega
  have hy2_i : 0 ≤ (y2.c1 : Int) ∧ (y2.c1 : Int) ≤ n.c1 ∧ 0 ≤ (y2.c2 : Int) ∧ (y2.c2 : Int) ≤ n.c2 ∧ 0 ≤ (y2.c3 : Int) ∧ (y2.c3 : Int) ≤ n.c3 := by omega
  have hdisj : CanSplitAbove n ((y1.c1 : Int) + y2.c1) ((y1.c2 : Int) + y2.c2) ((y1.c3 : Int) + y2.c3)
        (p1 a1) (p2 a1) (p3 a1) (p1 a2) (p2 a2) (p3 a2) ∨
      CanSplitAbove n (2 * (n.c1 : Int) - a1.c1 - a2.c1) (2 * (n.c2 : Int) - a1.c2 - a2.c2)
        (2 * (n.c3 : Int) - a1.c3 - a2.c3)
        (p1 n - p1 y1) (p2 n - p2 y1) (p3 n - p3 y1)
        (p1 n - p1 y2) (p2 n - p2 y2) (p3 n - p3 y2) := by
    by_cases hnb1 : BadAbove n.c1 n.c2 n.c3 ((y1.c1 : Int) + y2.c1) ((y1.c2 : Int) + y2.c2) ((y1.c3 : Int) + y2.c3)
        (p1 a1) (p2 a1) (p3 a1) (p1 a2) (p2 a2) (p3 a2)
    · right
      apply canSplitAbove_of_not_bad
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [p1, p2, p3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [p1, p2, p3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [p1]; omega
      · simp only [p2]; omega
      · simp only [p3]; omega
      · intro hnb2
        dsimp only [BadAbove, p1, p2, p3] at hnb1 hnb2
        have hnb1_norm : ((a1.c1 : Int) + a1.c2 > y1.c2 + y2.c2 + n.c1 ∨
            (a1.c1 : Int) + a1.c2 + a1.c3 > y1.c3 + y2.c3 + n.c1 + n.c2 ∨
            (a1.c1 : Int) + a1.c2 + a1.c3 > y1.c2 + y2.c2 + y1.c3 + y2.c3 + n.c1 ∨
            (a2.c1 : Int) + a1.c1 + a1.c2 + a1.c3 > y1.c1 + y2.c1 + y1.c3 + y2.c3 + n.c2) ∨
           ((a2.c1 : Int) + a2.c2 > y1.c2 + y2.c2 + n.c1 ∨
            (a2.c1 : Int) + a2.c2 + a2.c3 > y1.c3 + y2.c3 + n.c1 + n.c2 ∨
            (a2.c1 : Int) + a2.c2 + a2.c3 > y1.c2 + y2.c2 + y1.c3 + y2.c3 + n.c1 ∨
            (a1.c1 : Int) + a2.c1 + a2.c2 + a2.c3 > y1.c1 + y2.c1 + y1.c3 + y2.c3 + n.c2) := by
          rcases hnb1 with (c | c | c | c) | (c | c | c | c)
          · exact Or.inl (Or.inl (by omega))
          · exact Or.inl (Or.inr (Or.inl (by omega)))
          · exact Or.inl (Or.inr (Or.inr (Or.inl (by omega))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (by omega))))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        have hnb2_norm : ((n.c1 : Int) + n.c2 - y1.c1 - y1.c2 > (2 * n.c2 - a1.c2 - a2.c2) + n.c1 ∨
            (n.c1 : Int) + n.c2 + n.c3 - y1.c1 - y1.c2 - y1.c3 > (2 * n.c3 - a1.c3 - a2.c3) + n.c1 + n.c2 ∨
            (n.c1 : Int) + n.c2 + n.c3 - y1.c1 - y1.c2 - y1.c3 > (2 * n.c2 - a1.c2 - a2.c2) + (2 * n.c3 - a1.c3 - a2.c3) + n.c1 ∨
            ((n.c1 : Int) - y2.c1) + (n.c1 + n.c2 + n.c3 - y1.c1 - y1.c2 - y1.c3) > (2 * n.c1 - a1.c1 - a2.c1) + (2 * n.c3 - a1.c3 - a2.c3) + n.c2) ∨
           ((n.c1 : Int) + n.c2 - y2.c1 - y2.c2 > (2 * n.c2 - a1.c2 - a2.c2) + n.c1 ∨
            (n.c1 : Int) + n.c2 + n.c3 - y2.c1 - y2.c2 - y2.c3 > (2 * n.c3 - a1.c3 - a2.c3) + n.c1 + n.c2 ∨
            (n.c1 : Int) + n.c2 + n.c3 - y2.c1 - y2.c2 - y2.c3 > (2 * n.c2 - a1.c2 - a2.c2) + (2 * n.c3 - a1.c3 - a2.c3) + n.c1 ∨
            ((n.c1 : Int) - y1.c1) + (n.c1 + n.c2 + n.c3 - y2.c1 - y2.c2 - y2.c3) > (2 * n.c1 - a1.c1 - a2.c1) + (2 * n.c3 - a1.c3 - a2.c3) + n.c2) := by
          rcases hnb2 with (c | c | c | c) | (c | c | c | c)
          · exact Or.inl (Or.inl (by omega))
          · exact Or.inl (Or.inr (Or.inl (by omega)))
          · exact Or.inl (Or.inr (Or.inr (Or.inl (by omega))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (by omega))))
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
        rcases hnb1_norm with h1' | h1' <;> rcases hnb2_norm with h2' | h2'
        · exact not_both_badHalf n.c1 n.c2 n.c3 a1.c1 a1.c2 a1.c3 a2.c1 a2.c2 a2.c3 y1.c1 y1.c2 y1.c3 y2.c1 y2.c2 y2.c3
            ha1_i ha2_i hy1_i hy2_i (by omega) (by omega) (by omega) h1' h2'
        · exact not_both_badHalf n.c1 n.c2 n.c3 a1.c1 a1.c2 a1.c3 a2.c1 a2.c2 a2.c3 y2.c1 y2.c2 y2.c3 y1.c1 y1.c2 y1.c3
            ha1_i ha2_i hy2_i hy1_i (by omega) (by omega) (by omega)
            (by rcases h1' with c|c|c|c
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (Or.inl (by omega)))
                · exact Or.inr (Or.inr (Or.inr (by omega))))
            h2'
        · exact not_both_badHalf n.c1 n.c2 n.c3 a2.c1 a2.c2 a2.c3 a1.c1 a1.c2 a1.c3 y1.c1 y1.c2 y1.c3 y2.c1 y2.c2 y2.c3
            ha2_i ha1_i hy1_i hy2_i (by omega) (by omega) (by omega)
            h1'
            (by rcases h2' with c|c|c|c
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (Or.inl (by omega)))
                · exact Or.inr (Or.inr (Or.inr (by omega))))
        · exact not_both_badHalf n.c1 n.c2 n.c3 a2.c1 a2.c2 a2.c3 a1.c1 a1.c2 a1.c3 y2.c1 y2.c2 y2.c3 y1.c1 y1.c2 y1.c3
            ha2_i ha1_i hy2_i hy1_i (by omega) (by omega) (by omega)
            (by rcases h1' with c|c|c|c
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (Or.inl (by omega)))
                · exact Or.inr (Or.inr (Or.inr (by omega))))
            (by rcases h2' with c|c|c|c
                · exact Or.inl (by omega)
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (Or.inl (by omega)))
                · exact Or.inr (Or.inr (Or.inr (by omega))))
    · left
      apply canSplitAbove_of_not_bad
      · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [p1, p2, p3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [p1, p2, p3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [p1]; omega
      · simp only [p2]; omega
      · simp only [p3]; omega
      · exact hnb1
  rcases hdisj with habove | hbelow
  · rcases splitAboveWitness n _ _ _ _ _ _ _ _ _ habove with
      ⟨w1, w2, hw1_box, hw2_box, hs1, hs2, hs3, ha11', ha12', ha13', hb11, hb12, hb13⟩
    have hw1_sh : ShiftLe a1 w1 := ⟨by simp only [p1N, p1] at ha11' ⊢; omega,
      by simp only [p2N, p2] at ha12' ⊢; omega, by simp only [p3N, p3] at ha13' ⊢; omega⟩
    have hw2_sh : ShiftLe a2 w2 := ⟨by simp only [p1N, p1] at hb11 ⊢; omega,
      by simp only [p2N, p2] at hb12 ⊢; omega, by simp only [p3N, p3] at hb13 ⊢; omega⟩
    have hsum : sumVec3 [w1, w2] = sumVec3 [y1, y2] := by
      simp only [sumVec3_cons, sumVec3_nil, Vec3.add, Nat.add_zero]
      congr 1 <;> omega
    exact hVTR [w1, w2] [y1, y2] (by simp) (by simp) (by simp)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact ⟨hw1_box, wins_upward hm1.2 hw1_sh⟩; exact ⟨hw2_box, wins_upward hm2.2 hw2_sh⟩)
      (fun y hy => by simp at hy; rcases hy with rfl | rfl; exact hy1; exact hy2)
      hsum
  · rcases splitAboveWitness n _ _ _ _ _ _ _ _ _ hbelow with
      ⟨w1c, w2c, hw1c_box, hw2c_box, hs1, hs2, hs3, hy11', hy12', hy13', hy21', hy22', hy23'⟩
    let l1 : Vec3 := ⟨n.c1 - w1c.c1, n.c2 - w1c.c2, n.c3 - w1c.c3⟩
    let l2 : Vec3 := ⟨n.c1 - w2c.c1, n.c2 - w2c.c2, n.c3 - w2c.c3⟩
    have hl1_box : InBox n l1 := ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩
    have hl2_box : InBox n l2 := ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩
    have hl1_sh : ShiftLe l1 y1 := by
      rcases hw1c_box with ⟨hc1, hc2, hc3⟩
      simp only [ShiftLe, p1N, p2N, p3N, l1]
      simp only [p1, p2, p3] at hy11' hy12' hy13'
      omega
    have hl2_sh : ShiftLe l2 y2 := by
      rcases hw2c_box with ⟨hc1, hc2, hc3⟩
      simp only [ShiftLe, p1N, p2N, p3N, l2]
      simp only [p1, p2, p3] at hy21' hy22' hy23'
      omega
    have hsum : sumVec3 [a1, a2] = sumVec3 [l1, l2] := by
      rcases hw1c_box with ⟨hc11, hc12, hc13⟩
      rcases hw2c_box with ⟨hc21, hc22, hc23⟩
      simp only [sumVec3_cons, sumVec3_nil, Vec3.add, Nat.add_zero, l1, l2]
      congr 1 <;> omega
    exact hVTR [a1, a2] [l1, l2] (by simp) (by simp) (by simp)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hm1; exact hm2)
      (fun y hy => by simp at hy; rcases hy with rfl | rfl; exact ⟨hl1_box, loses_downward hy1.2 hl1_sh⟩; exact ⟨hl2_box, loses_downward hy2.2 hl2_sh⟩)
      hsum

/-! ## Section 3: Exact Closed-Form Maximal Losing Vectors and Basis `candYmax` -/

private theorem min_ge_zero {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ min a b :=
  le_min_int ha hb

private theorem min_absorb_of_le {a b : Int} (h : b ≤ a) : min a b = b := by omega

private theorem min_add_distr (a b c : Int) : min a b + c = min (a + c) (b + c) := by omega

private theorem min_3_2 (a b c _d : Int) : min a (min b c) = min (min a b) c := by omega

/-- Unique `⪯`-maximum element of `{x ∈ Λ(n) : P(x) ≤ (u1, u2, u3)}`, if any exists. -/
def maxVecUnder (n : Vec3) (u1 u2 u3 : Int) : Option Vec3 :=
  if u1 < 0 ∨ u2 < 0 ∨ u3 < 0 then none
  else
    let x1 := min (n.c1 : Int) (min u1 (min u2 u3))
    let x2 := min (n.c2 : Int) (min (u2 - x1) (u3 - x1))
    let x3 := min (n.c3 : Int) (u3 - x1 - x2)
    some ⟨x1.toNat, x2.toNat, x3.toNat⟩

theorem maxVecUnder_spec (n : Vec3) (u1 u2 u3 : Int) (y : Vec3)
    (hy : maxVecUnder n u1 u2 u3 = some y) :
    InBox n y ∧
    p1 y = min (n.c1 : Int) (min u1 (min u2 u3)) ∧
    p2 y = min ((n.c1 : Int) + n.c2) (min (u1 + n.c2) (min u2 u3)) ∧
    p3 y = min ((n.c1 : Int) + n.c2 + n.c3) (min (u1 + n.c2 + n.c3) (min (u2 + n.c3) u3)) ∧
    (∀ x : Vec3, InBox n x → p1 x ≤ u1 → p2 x ≤ u2 → p3 x ≤ u3 → ShiftLe x y) := by
  unfold maxVecUnder at hy
  split at hy
  · cases hy
  · next hneg =>
    have hu1 : 0 ≤ u1 := Classical.byContradiction fun h => hneg (Or.inl (by omega))
    have hu2 : 0 ≤ u2 := Classical.byContradiction fun h => hneg (Or.inr (Or.inl (by omega)))
    have hu3 : 0 ≤ u3 := Classical.byContradiction fun h => hneg (Or.inr (Or.inr (by omega)))
    injection hy with hy_eq
    subst hy_eq
    let x1 := min (n.c1 : Int) (min u1 (min u2 u3))
    let x2 := min (n.c2 : Int) (min (u2 - x1) (u3 - x1))
    let x3 := min (n.c3 : Int) (u3 - x1 - x2)
    have hx1_nonneg : 0 ≤ x1 := le_min_int (by omega) (le_min_int hu1 (le_min_int hu2 hu3))
    have hx1_n1 : x1 ≤ n.c1 := min_le_left_int _ _
    have hx1_u1 : x1 ≤ u1 := Int.le_trans (min_le_right_int _ _) (min_le_left_int _ _)
    have hx1_u2 : x1 ≤ u2 := Int.le_trans (min_le_right_int _ _) (Int.le_trans (min_le_right_int _ _) (min_le_left_int _ _))
    have hx1_u3 : x1 ≤ u3 := Int.le_trans (min_le_right_int _ _) (Int.le_trans (min_le_right_int _ _) (min_le_right_int _ _))
    have hx2_nonneg : 0 ≤ x2 := le_min_int (by omega) (le_min_int (by omega) (by omega))
    have hx2_n2 : x2 ≤ n.c2 := min_le_left_int _ _
    have hx2_u2 : x2 ≤ u2 - x1 := Int.le_trans (min_le_right_int _ _) (min_le_left_int _ _)
    have hx2_u3 : x2 ≤ u3 - x1 := Int.le_trans (min_le_right_int _ _) (min_le_right_int _ _)
    have hx3_nonneg : 0 ≤ x3 := le_min_int (by omega) (by omega)
    have hx3_n3 : x3 ≤ n.c3 := min_le_left_int _ _
    have hx3_u3 : x3 ≤ u3 - x1 - x2 := min_le_right_int _ _
    have hp1_val : (x1.toNat : Int) = x1 := by omega
    have hp2_val : (x2.toNat : Int) = x2 := by omega
    have hp3_val : (x3.toNat : Int) = x3 := by omega
    have hsum12 : x1 + x2 = min (x1 + n.c2) (min u2 u3) := by
      rw [show x2 = min (n.c2 : Int) (min (u2 - x1) (u3 - x1)) from rfl]
      rw [min_add_left_int, min_add_left_int]
      congr 1; omega
    have hx1_add_n2 : x1 + (n.c2 : Int) = min ((n.c1 : Int) + n.c2) (min (u1 + n.c2) (min (u2 + n.c2) (u3 + n.c2))) := by
      rw [show x1 = min (n.c1 : Int) (min u1 (min u2 u3)) from rfl]
      simp only [min_add_distr]
    have hp2_exact : x1 + x2 = min ((n.c1 : Int) + n.c2) (min (u1 + n.c2) (min u2 u3)) := by
      rw [hsum12, hx1_add_n2]
      have hsub : min u2 u3 ≤ min (u2 + (n.c2 : Int)) (u3 + (n.c2 : Int)) :=
        le_min_int (Int.le_trans (min_le_left_int _ _) (by omega))
                   (Int.le_trans (min_le_right_int _ _) (by omega))
      generalize (n.c1 : Int) + n.c2 = a at *
      generalize u1 + (n.c2 : Int) = b at *
      generalize min (u2 + (n.c2 : Int)) (u3 + (n.c2 : Int)) = c at hsub
      generalize min u2 u3 = d at hsub
      omega
    have hsum123 : x1 + x2 + x3 = min (x1 + x2 + n.c3) u3 := by
      rw [show x3 = min (n.c3 : Int) (u3 - x1 - x2) from rfl]
      rw [min_add_left_int]
      congr 1; omega
    have hx12_add_n3 : (x1 + x2) + (n.c3 : Int) =
        min ((n.c1 : Int) + n.c2 + n.c3) (min (u1 + n.c2 + n.c3) (min (u2 + n.c3) (u3 + n.c3))) := by
      rw [hp2_exact]
      simp only [min_add_distr, Int.add_assoc]
    have hp3_exact : x1 + x2 + x3 =
        min ((n.c1 : Int) + n.c2 + n.c3) (min (u1 + n.c2 + n.c3) (min (u2 + n.c3) u3)) := by
      rw [hsum123, hx12_add_n3]
      generalize (n.c1 : Int) + n.c2 + n.c3 = a
      generalize u1 + (n.c2 : Int) + n.c3 = b
      generalize u2 + (n.c3 : Int) = c
      have hu3le : u3 ≤ u3 + (n.c3 : Int) := by omega
      generalize u3 + (n.c3 : Int) = u3p at hu3le
      omega
    refine ⟨⟨by rw [← Int.ofNat_le, hp1_val]; exact hx1_n1,
      by rw [← Int.ofNat_le, hp2_val]; exact hx2_n2,
      by rw [← Int.ofNat_le, hp3_val]; exact hx3_n3⟩, ?_, ?_, ?_, ?_⟩
    · simp only [p1]; exact hp1_val
    · simp only [p2]; rw [hp1_val, hp2_val]; exact hp2_exact
    · simp only [p3]; rw [hp1_val, hp2_val, hp3_val]; exact hp3_exact
    · intro x hx hxu1 hxu2 hxu3
      rcases hx with ⟨hx1, hx2, hx3⟩
      simp only [p1, p2, p3] at hxu1 hxu2 hxu3
      have hpx1 : (x.c1 : Int) ≤ x1 :=
        le_min_int (by omega) (le_min_int hxu1 (le_min_int (by omega) (by omega)))
      have hpx2 : (x.c1 : Int) + x.c2 ≤ x1 + x2 := by
        rw [hp2_exact]
        exact le_min_int (by omega) (le_min_int (by omega) (le_min_int hxu2 (by omega)))
      have hpx3 : (x.c1 : Int) + x.c2 + x.c3 ≤ x1 + x2 + x3 := by
        rw [hp3_exact]
        exact le_min_int (by omega) (le_min_int (by omega) (le_min_int (by omega) hxu3))
      simp only [ShiftLe, p1N, p2N, p3N]
      omega

theorem maxVecUnder_none_iff (n : Vec3) (u1 u2 u3 : Int) :
    maxVecUnder n u1 u2 u3 = none ↔ ¬ (∃ x : Vec3, InBox n x ∧ p1 x ≤ u1 ∧ p2 x ≤ u2 ∧ p3 x ≤ u3) := by
  constructor
  · intro h ⟨x, hx, hp1, hp2, hp3⟩
    unfold maxVecUnder at h
    split at h
    · simp only [p1, p2, p3] at hp1 hp2 hp3
      omega
    · cases h
  · intro hno
    unfold maxVecUnder
    split
    · rfl
    · next hneg =>
      have hu1 : 0 ≤ u1 := Classical.byContradiction fun h => hneg (Or.inl (by omega))
      have hu2 : 0 ≤ u2 := Classical.byContradiction fun h => hneg (Or.inr (Or.inl (by omega)))
      have hu3 : 0 ≤ u3 := Classical.byContradiction fun h => hneg (Or.inr (Or.inr (by omega)))
      exfalso
      apply hno
      exact ⟨⟨0, 0, 0⟩, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
        by simp [p1]; omega, by simp [p2]; omega, by simp [p3]; omega⟩

def upperBound3 (N : Int) (m : Vec3) : Nat → (Int × Int × Int)
  | 0 => (p1 m - 1, N, N)
  | 1 => (N, p2 m - 1, N)
  | _ => (N, N, p3 m - 1)

def candYij (n m1 m2 : Vec3) (i j : Nat) : Option Vec3 :=
  let N : Int := (n.c1 : Int) + n.c2 + n.c3
  let a := upperBound3 N m1 i
  let b := upperBound3 N m2 j
  maxVecUnder n (min a.1 b.1) (min a.2.1 b.2.1) (min a.2.2 b.2.2)

def candYmax (n m1 m2 : Vec3) : List Vec3 :=
  ([0, 1, 2].flatMap (fun i => [0, 1, 2].filterMap (fun j => candYij n m1 m2 i j)))

theorem candYij_loses (n m1 m2 : Vec3) (i j : Nat) (hi : i < 3) (hj : j < 3)
    (y : Vec3) (hy : candYij n m1 m2 i j = some y) :
    InBox n y ∧ Loses m1 m2 y := by
  have hsp := maxVecUnder_spec n _ _ _ y hy
  refine ⟨hsp.1, ?_⟩
  have hn1 : p1 y ≤ min ((upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).1)
      ((upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).1) := by
    rw [hsp.2.1]
    exact Int.le_trans (min_le_right_int _ _) (min_le_left_int _ _)
  have hn2 : p2 y ≤ min ((upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).2.1)
      ((upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).2.1) := by
    rw [hsp.2.2.1]
    exact Int.le_trans (min_le_right_int _ _) (Int.le_trans (min_le_right_int _ _) (min_le_left_int _ _))
  have hn3 : p3 y ≤ min ((upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).2.2)
      ((upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).2.2) := by
    rw [hsp.2.2.2.1]
    exact Int.le_trans (min_le_right_int _ _) (Int.le_trans (min_le_right_int _ _) (min_le_right_int _ _))
  intro hw
  rcases hw with hsh1 | hsh2
  · rcases hsh1 with ⟨hs1, hs2, hs3⟩
    have hpy1 : p1 y ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).1 := Int.le_trans hn1 (min_le_left_int _ _)
    have hpy2 : p2 y ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).2.1 := Int.le_trans hn2 (min_le_left_int _ _)
    have hpy3 : p3 y ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).2.2 := Int.le_trans hn3 (min_le_left_int _ _)
    simp only [p1N, p2N, p3N] at hs1 hs2 hs3
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [upperBound3, p1, p2, p3] at hpy1 hpy2 hpy3 <;> omega
  · rcases hsh2 with ⟨hs1, hs2, hs3⟩
    have hpy1 : p1 y ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).1 := Int.le_trans hn1 (min_le_right_int _ _)
    have hpy2 : p2 y ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).2.1 := Int.le_trans hn2 (min_le_right_int _ _)
    have hpy3 : p3 y ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).2.2 := Int.le_trans hn3 (min_le_right_int _ _)
    simp only [p1N, p2N, p3N] at hs1 hs2 hs3
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      simp [upperBound3, p1, p2, p3] at hpy1 hpy2 hpy3 <;> omega

theorem candYmax_all_losing (n m1 m2 : Vec3) :
    ∀ y ∈ candYmax n m1 m2, InBox n y ∧ Loses m1 m2 y := by
  intro y hy
  unfold candYmax at hy
  rw [List.mem_flatMap] at hy
  rcases hy with ⟨i, hi, hy2⟩
  rw [List.mem_filterMap] at hy2
  rcases hy2 with ⟨j, hj, hyij⟩
  have hi3 : i < 3 := by simp at hi; rcases hi with rfl | rfl | rfl <;> omega
  have hj3 : j < 3 := by simp at hj; rcases hj with rfl | rfl | rfl <;> omega
  exact candYij_loses n m1 m2 i j hi3 hj3 y hyij

theorem candYmax_dominates_all_losing (n m1 m2 x : Vec3)
    (hx : InBox n x) (hl : Loses m1 m2 x) :
    ∃ y ∈ candYmax n m1 m2, ShiftLe x y := by
  have hn1 : ¬ ShiftLe m1 x := fun h => hl (Or.inl h)
  have hn2 : ¬ ShiftLe m2 x := fun h => hl (Or.inr h)
  have hi : ∃ i ∈ ([0, 1, 2] : List Nat),
      p1 x ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).1 ∧
      p2 x ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).2.1 ∧
      p3 x ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m1 i).2.2 := by
    rcases not_shiftLe hn1 with h | h | h
    · refine ⟨0, by simp, ?_, ?_, ?_⟩ <;> simp [upperBound3, p1, p2, p3] <;> rcases hx with ⟨hx1, hx2, hx3⟩ <;> omega
    · refine ⟨1, by simp, ?_, ?_, ?_⟩ <;> simp [upperBound3, p1, p2, p3] <;> rcases hx with ⟨hx1, hx2, hx3⟩ <;> omega
    · refine ⟨2, by simp, ?_, ?_, ?_⟩ <;> simp [upperBound3, p1, p2, p3] <;> rcases hx with ⟨hx1, hx2, hx3⟩ <;> omega
  have hj : ∃ j ∈ ([0, 1, 2] : List Nat),
      p1 x ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).1 ∧
      p2 x ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).2.1 ∧
      p3 x ≤ (upperBound3 ((n.c1 : Int) + n.c2 + n.c3) m2 j).2.2 := by
    rcases not_shiftLe hn2 with h | h | h
    · refine ⟨0, by simp, ?_, ?_, ?_⟩ <;> simp [upperBound3, p1, p2, p3] <;> rcases hx with ⟨hx1, hx2, hx3⟩ <;> omega
    · refine ⟨1, by simp, ?_, ?_, ?_⟩ <;> simp [upperBound3, p1, p2, p3] <;> rcases hx with ⟨hx1, hx2, hx3⟩ <;> omega
    · refine ⟨2, by simp, ?_, ?_, ?_⟩ <;> simp [upperBound3, p1, p2, p3] <;> rcases hx with ⟨hx1, hx2, hx3⟩ <;> omega
  rcases hi with ⟨i, himem, hi1, hi2, hi3⟩
  rcases hj with ⟨j, hjmem, hj1, hj2, hj3⟩
  have hnotnone : candYij n m1 m2 i j ≠ none := by
    intro hnone
    exact (maxVecUnder_none_iff n _ _ _).mp hnone
      ⟨x, hx, le_min_int hi1 hj1, le_min_int hi2 hj2, le_min_int hi3 hj3⟩
  cases hopt : candYij n m1 m2 i j with
  | none => exact absurd hopt hnotnone
  | some y =>
    refine ⟨y, ?_, (maxVecUnder_spec n _ _ _ y hopt).2.2.2.2 x hx (le_min_int hi1 hj1) (le_min_int hi2 hj2) (le_min_int hi3 hj3)⟩
    unfold candYmax
    rw [List.mem_flatMap]
    refine ⟨i, himem, List.mem_filterMap.mpr ⟨j, hjmem, hopt⟩⟩

private theorem pos_diff_to_lt {a b c d e f : Int} {u1 u2 u3 : Nat}
    (h : (a - d) * u1 + (b - e) * u2 + (c - f) * u3 > 0) :
    (u1 : Int) * d + (u2 : Int) * e + (u3 : Int) * f <
    (u1 : Int) * a + (u2 : Int) * b + (u3 : Int) * c := by
  simp only [Int.sub_mul] at h
  rw [Int.mul_comm d _, Int.mul_comm e _, Int.mul_comm f _,
      Int.mul_comm a _, Int.mul_comm b _, Int.mul_comm c _] at h
  omega

theorem weighted_of_u_on_candYmax (n m1 m2 : Vec3) (u1 u2 u3 : Nat)
    (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hpos : ∀ m ∈ [m1, m2], ∀ y ∈ candYmax n m1 m2,
      (p1 m - p1 y) * u1 + (p2 m - p2 y) * u2 + (p3 m - p3 y) * u3 > 0) :
    Weighted n m1 m2 := by
  let w1 := u1 + u2 + u3
  let w2 := u2 + u3
  let w3 := u3
  let q1 := u1 * p1N m1 + u2 * p2N m1 + u3 * p3N m1
  let q2 := u1 * p1N m2 + u2 * p2N m2 + u3 * p3N m2
  let q := min q1 q2
  refine ⟨w1, w2, w3, q, by omega, by omega, ?_⟩
  intro x hx
  have hwt_eq : ∀ z : Vec3, w1 * z.c1 + w2 * z.c2 + w3 * z.c3 = u1 * p1N z + u2 * p2N z + u3 * p3N z := by
    intro z
    simp only [w1, w2, w3, p1N, p2N, p3N, Nat.add_mul, Nat.mul_add]
    omega
  rw [hwt_eq x]
  constructor
  · intro hw
    rcases hw with hsh | hsh <;> rcases hsh with ⟨h1, h2, h3⟩
    · have hge : u1 * p1N x + u2 * p2N x + u3 * p3N x ≥ q1 := by
        have m1' : u1 * p1N m1 ≤ u1 * p1N x := Nat.mul_le_mul_left u1 h1
        have m2' : u2 * p2N m1 ≤ u2 * p2N x := Nat.mul_le_mul_left u2 h2
        have m3' : u3 * p3N m1 ≤ u3 * p3N x := Nat.mul_le_mul_left u3 h3
        omega
      exact Nat.le_trans (Nat.min_le_left q1 q2) hge
    · have hge : u1 * p1N x + u2 * p2N x + u3 * p3N x ≥ q2 := by
        have m1' : u1 * p1N m2 ≤ u1 * p1N x := Nat.mul_le_mul_left u1 h1
        have m2' : u2 * p2N m2 ≤ u2 * p2N x := Nat.mul_le_mul_left u2 h2
        have m3' : u3 * p3N m2 ≤ u3 * p3N x := Nat.mul_le_mul_left u3 h3
        omega
      exact Nat.le_trans (Nat.min_le_right q1 q2) hge
  · intro hge
    apply Classical.byContradiction
    intro hl
    rcases candYmax_dominates_all_losing n m1 m2 x hx hl with ⟨y, hy_mem, hx_le_y⟩
    have hy_ge_x : u1 * p1N y + u2 * p2N y + u3 * p3N y ≥ u1 * p1N x + u2 * p2N x + u3 * p3N x := by
      have m1' : u1 * p1N x ≤ u1 * p1N y := Nat.mul_le_mul_left u1 hx_le_y.1
      have m2' : u2 * p2N x ≤ u2 * p2N y := Nat.mul_le_mul_left u2 hx_le_y.2.1
      have m3' : u3 * p3N x ≤ u3 * p3N y := Nat.mul_le_mul_left u3 hx_le_y.2.2
      omega
    have hm1_i := pos_diff_to_lt (hpos m1 (by simp) y hy_mem)
    have hm2_i := pos_diff_to_lt (hpos m2 (by simp) y hy_mem)
    have h1_lt : u1 * p1N y + u2 * p2N y + u3 * p3N y < q1 := by
      rw [← Int.ofNat_lt]
      simpa [p1, p2, p3, p1N, p2N, p3N, q1] using hm1_i
    have h2_lt : u1 * p1N y + u2 * p2N y + u3 * p3N y < q2 := by
      rw [← Int.ofNat_lt]
      simpa [p1, p2, p3, p1N, p2N, p3N, q2] using hm2_i
    have : u1 * p1N y + u2 * p2N y + u3 * p3N y < q := Nat.lt_min.mpr ⟨h1_lt, h2_lt⟩
    omega

/-! ## Section 4: Exact 2D Linear Feasibility and Cross-Product Obstructions -/

private theorem mul_cross_trans {a b c d e f : Int} (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h1 : a * d ≤ c * b) (h2 : c * f ≤ e * d) : a * f ≤ e * b := by
  have p1 : (a * d) * f ≤ (c * b) * f := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hf)
  have p2 : (c * f) * b ≤ (e * d) * b := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hb)
  have p1' : (a * f) * d ≤ (c * f) * b := by
    rw [Int.mul_right_comm a f d, Int.mul_right_comm c f b]; exact p1
  have p2' : (c * f) * b ≤ (e * b) * d := by
    rw [Int.mul_right_comm e b d]; exact p2
  exact Int.le_of_mul_le_mul_right (Int.le_trans p1' p2') hd

private theorem int_lo_step {lp lq ap aq bp bq : Int}
    (hap : 0 < ap) (hlp : 0 < lp) (hbp : 0 < bp)
    (hro : bp * (-lq) + bq * lp ≥ 0)
    (hupd : ap * (-lq) + aq * lp < 0) :
    bp * (-aq) + bq * ap ≥ 0 := by
  have hb1 : (-lq) * ap < (-aq) * lp := by
    have e1 : ap * (-lq) = (-lq) * ap := Int.mul_comm _ _
    have e2 : aq * lp = -((-aq) * lp) := by rw [Int.neg_mul, Int.neg_neg]
    rw [e1, e2] at hupd; omega
  have hb2 : (-bq) * lp ≤ (-lq) * bp := by
    have e1 : bp * (-lq) = (-lq) * bp := Int.mul_comm _ _
    have e2 : bq * lp = -((-bq) * lp) := by rw [Int.neg_mul, Int.neg_neg]
    rw [e1, e2] at hro; omega
  have hfin := mul_cross_trans hbp hlp hap hb2 (Int.le_of_lt hb1)
  have e1 : bp * (-aq) = (-aq) * bp := Int.mul_comm _ _
  have e2 : bq * ap = -((-bq) * ap) := by rw [Int.neg_mul, Int.neg_neg]
  rw [e1, e2]; omega

private theorem int_hi_step {hp hq ap aq bp bq : Int}
    (hap : ap < 0) (hhp : hp < 0) (hbp : bp < 0)
    (hro : bp * hq + bq * (-hp) ≥ 0)
    (hupd : ap * hq + aq * (-hp) < 0) :
    bp * aq + bq * (-ap) ≥ 0 := by
  have h1 : aq * (-hp) < hq * (-ap) := by
    have e1 : ap * hq = -(hq * (-ap)) := by rw [Int.mul_neg, Int.mul_comm, Int.neg_neg]
    rw [e1] at hupd; omega
  have h2 : hq * (-bp) ≤ bq * (-hp) := by
    have e1 : bp * hq = -(hq * (-bp)) := by rw [Int.mul_neg, Int.mul_comm, Int.neg_neg]
    rw [e1] at hro; omega
  have htr := mul_cross_trans (by omega : 0 < -ap) (by omega : 0 < -hp) (by omega : 0 < -bp) (Int.le_of_lt h1) h2
  have e1 : bp * aq = -(aq * (-bp)) := by rw [Int.mul_neg, Int.mul_comm, Int.neg_neg]
  rw [e1]; omega

private theorem int_mid_lo {a b lq lp hp u1 u2 : Int}
    (hap : 0 < a) (hlo : a * (-lq) + b * lp ≥ 0) (hhp : hp < 0)
    (hu1 : u1 > 2 * ((-lq) * (-hp))) (hu2 : u2 = 2 * lp * (-hp)) :
    a * u1 + b * u2 > 0 := by
  have hmul1 : a * u1 > a * (2 * ((-lq) * (-hp))) := Int.mul_lt_mul_of_pos_left hu1 hap
  have hmul2 : (2 * (-hp)) * (a * (-lq) + b * lp) ≥ 0 := Int.mul_nonneg (by omega) hlo
  have hid : a * (2 * ((-lq) * (-hp))) + b * u2 = (2 * (-hp)) * (a * (-lq) + b * lp) := by
    rw [hu2, Int.mul_add]
    have t1 : a * (2 * ((-lq) * (-hp))) = (2 * (-hp)) * (a * (-lq)) := by
      rw [Int.mul_comm (-lq) (-hp), ← Int.mul_assoc 2 (-hp) (-lq),
          Int.mul_comm a ((2 * (-hp)) * (-lq)), Int.mul_assoc (2 * (-hp)) (-lq) a,
          Int.mul_comm (-lq) a]
    have t2 : b * (2 * lp * (-hp)) = (2 * (-hp)) * (b * lp) := by
      rw [Int.mul_right_comm 2 lp (-hp), Int.mul_comm b ((2 * (-hp)) * lp),
          Int.mul_assoc (2 * (-hp)) lp b, Int.mul_comm lp b]
    rw [t1, t2]
  omega

private theorem int_mid_hi {a b hq lp hp u1 u2 : Int}
    (han : a < 0) (hhi : a * hq + b * (-hp) ≥ 0) (hlp : 0 < lp)
    (hu1 : u1 < 2 * (hq * lp)) (hu2 : u2 = 2 * lp * (-hp)) :
    a * u1 + b * u2 > 0 := by
  have hmul1 : a * u1 > a * (2 * (hq * lp)) := by
    have := Int.mul_lt_mul_of_pos_left hu1 (by omega : 0 < -a)
    simp only [Int.neg_mul] at this
    omega
  have hmul2 : (2 * lp) * (a * hq + b * (-hp)) ≥ 0 := Int.mul_nonneg (by omega) hhi
  have hid : a * (2 * (hq * lp)) + b * u2 = (2 * lp) * (a * hq + b * (-hp)) := by
    rw [hu2, Int.mul_add]
    have t1 : a * (2 * (hq * lp)) = (2 * lp) * (a * hq) := by
      rw [Int.mul_comm hq lp, ← Int.mul_assoc 2 lp hq,
          Int.mul_comm a ((2 * lp) * hq), Int.mul_assoc (2 * lp) hq a,
          Int.mul_comm hq a]
    have t2 : b * (2 * lp * (-hp)) = (2 * lp) * (b * (-hp)) := by
      rw [Int.mul_comm b ((2 * lp) * (-hp)), Int.mul_assoc (2 * lp) (-hp) b,
          Int.mul_comm (-hp) b]
    rw [t1, t2]
  omega

/-- Exact 2D positive cone feasibility vs singleton/pair obstruction on `(Int × Int)` with `u > 0, v > 0`. -/
theorem feas_2d_pos_or_obs (L : List (Int × Int)) :
    (∃ u v : Nat, u > 0 ∧ v > 0 ∧ ∀ p ∈ L, p.1 * u + p.2 * v > 0) ∨
    (∃ p ∈ L, p.1 ≤ 0 ∧ p.2 ≤ 0) ∨
    (∃ p ∈ L, ∃ q ∈ L, p.1 > 0 ∧ p.2 < 0 ∧ q.1 < 0 ∧ q.2 > 0 ∧ (-p.2) * (-q.1) ≥ p.1 * q.2) := by
  by_cases hnonpos : ∃ p ∈ L, p.1 ≤ 0 ∧ p.2 ≤ 0
  · exact Or.inr (Or.inl hnonpos)
  · have hall : ∀ p ∈ L, 0 < p.1 ∨ 0 < p.2 := by
      intro p hp
      apply Classical.byContradiction
      intro hno
      exact hnonpos ⟨p, hp, by omega, by omega⟩
    let loCands := L.filter (fun p => decide (0 < p.1))
    let hiCands := L.filter (fun p => decide (p.1 < 0))
    have hlo_ex : ∃ (lp lq : Int) (po : Option (Int × Int)),
        0 < lp ∧ lq ≤ 0 ∧
        (match po with
          | none => lq = 0 ∧ lp = 1
          | some p => p ∈ L ∧ p = (lp, lq) ∧ lq < 0) ∧
        (∀ item ∈ loCands, item.1 * (-lq) + item.2 * lp ≥ 0) := by
      have hsub : ∀ sub : List (Int × Int), (∀ it ∈ sub, it ∈ loCands) →
          ∃ (lp lq : Int) (po : Option (Int × Int)),
            0 < lp ∧ lq ≤ 0 ∧
            (match po with
              | none => lq = 0 ∧ lp = 1
              | some p => p ∈ L ∧ p = (lp, lq) ∧ lq < 0) ∧
            (∀ item ∈ sub, item.1 * (-lq) + item.2 * lp ≥ 0) := by
        intro sub hsub_mem
        induction sub with
        | nil => exact ⟨1, 0, none, by decide, by decide, ⟨rfl, rfl⟩, fun _ hm => by simp at hm⟩
        | cons it rest ih =>
          rcases ih (fun x hx => hsub_mem x (by simp [hx])) with ⟨lp, lq, po, hlp, hlq, hpo, hrest⟩
          have hit_lo : it ∈ loCands := hsub_mem it (by simp)
          have hit_mem : it ∈ L := (List.mem_filter.mp hit_lo).1
          have hit_p : 0 < it.1 := by simpa using (List.mem_filter.mp hit_lo).2
          by_cases hupd : it.1 * (-lq) + it.2 * lp < 0
          · have hq_neg : it.2 < 0 := by
              apply Classical.byContradiction; intro hq0
              have : it.1 * (-lq) ≥ 0 := Int.mul_nonneg (Int.le_of_lt hit_p) (by omega)
              have : it.2 * lp ≥ 0 := Int.mul_nonneg (by omega) (Int.le_of_lt hlp)
              omega
            refine ⟨it.1, it.2, some it, hit_p, Int.le_of_lt hq_neg, ⟨hit_mem, rfl, hq_neg⟩, ?_⟩
            intro item hm; simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · rw [Int.mul_neg, Int.mul_comm item.2 item.1]; omega
            · have hit2_p : 0 < item.1 := by simpa using (List.mem_filter.mp (hsub_mem item (by simp [hm]))).2
              exact int_lo_step hit_p hlp hit2_p (hrest item hm) hupd
          · refine ⟨lp, lq, po, hlp, hlq, hpo, ?_⟩
            intro item hm; simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · omega
            · exact hrest item hm
      exact hsub loCands (fun _ hx => hx)
    rcases hlo_ex with ⟨lp, lq, po, hlp, hlq, hpo, hlo_all⟩
    by_cases hhi_nil : hiCands = []
    · let u1 := (-lq + 1).toNat
      let u2 := lp.toNat
      refine Or.inl ⟨u1, u2, by omega, by omega, ?_⟩
      intro item hm
      have eu1 : (u1 : Int) = -lq + 1 := by omega
      have eu2 : (u2 : Int) = lp := by omega
      rw [eu1, eu2]
      by_cases hp_pos : 0 < item.1
      · have hlo := hlo_all item (List.mem_filter.mpr ⟨hm, by simpa using hp_pos⟩)
        rw [Int.mul_add, Int.mul_one]
        omega
      · have hnotneg : ¬ item.1 < 0 := by
          intro hlt
          have : item ∈ hiCands := List.mem_filter.mpr ⟨hm, by simpa using hlt⟩
          rw [hhi_nil] at this; simp at this
        have hp0 : item.1 = 0 := by omega
        have hq_pos : 0 < item.2 := by
          rcases hall item hm with h | h
          · exact absurd h hp_pos
          · exact h
        rw [hp0, Int.zero_mul, Int.zero_add]
        exact Int.mul_pos hq_pos hlp
    · have hhi_ex : ∃ (q0 : Int × Int), q0 ∈ L ∧ q0.1 < 0 ∧ q0.2 > 0 ∧
          (∀ item ∈ hiCands, item.1 * q0.2 + item.2 * (-q0.1) ≥ 0) := by
        have hsub : ∀ sub : List (Int × Int), sub ≠ [] → (∀ it ∈ sub, it ∈ hiCands) →
            ∃ q0 ∈ L, q0.1 < 0 ∧ q0.2 > 0 ∧
              (∀ item ∈ sub, item.1 * q0.2 + item.2 * (-q0.1) ≥ 0) := by
          intro sub hne hsub_mem
          induction sub with
          | nil => exact absurd rfl hne
          | cons it rest ih =>
            have hit_hi : it ∈ hiCands := hsub_mem it (by simp)
            have hit_mem : it ∈ L := (List.mem_filter.mp hit_hi).1
            have hit_p : it.1 < 0 := by simpa using (List.mem_filter.mp hit_hi).2
            have hit_q : 0 < it.2 := by
              rcases hall it hit_mem with h | h
              · exact absurd h (by omega)
              · exact h
            cases rest with
            | nil =>
              refine ⟨it, hit_mem, hit_p, hit_q, ?_⟩
              intro item hm; simp at hm; subst hm
              rw [Int.mul_neg, Int.mul_comm item.2 item.1]; omega
            | cons r0 rs =>
              rcases ih (by simp) (fun x hx => hsub_mem x (by simp [hx])) with ⟨q0, hq0_m, hq0_p, hq0_q, hrest⟩
              by_cases hupd : it.1 * q0.2 + it.2 * (-q0.1) < 0
              · refine ⟨it, hit_mem, hit_p, hit_q, ?_⟩
                intro item hm; simp only [List.mem_cons] at hm
                rcases hm with rfl | hm
                · rw [Int.mul_neg, Int.mul_comm item.2 item.1]; omega
                · have hit2_p : item.1 < 0 := by simpa using (List.mem_filter.mp (hsub_mem item (by simp [hm]))).2
                  exact int_hi_step hit_p hq0_p hit2_p (hrest item (List.mem_cons.mpr hm)) hupd
              · refine ⟨q0, hq0_m, hq0_p, hq0_q, ?_⟩
                intro item hm; simp only [List.mem_cons] at hm
                rcases hm with rfl | hm
                · omega
                · exact hrest item (List.mem_cons.mpr hm)
        exact hsub hiCands hhi_nil (fun _ hx => hx)
      rcases hhi_ex with ⟨q0, hq0_m, hq0_p, hq0_q, hhi_all⟩
      by_cases hgap : (-lq) * (-q0.1) < q0.2 * lp
      · let u1_i := (-lq) * (-q0.1) + q0.2 * lp
        let u2_i := 2 * lp * (-q0.1)
        have hu1_pos : 0 < u1_i := by
          have p1 : (-lq) * (-q0.1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          have p2 : q0.2 * lp > 0 := Int.mul_pos hq0_q hlp
          omega
        have hu2_pos : 0 < u2_i := Int.mul_pos (Int.mul_pos (by decide) hlp) (by omega)
        refine Or.inl ⟨u1_i.toNat, u2_i.toNat, by omega, by omega, ?_⟩
        intro item hm
        have eu1 : (u1_i.toNat : Int) = u1_i := by omega
        have eu2 : (u2_i.toNat : Int) = u2_i := by omega
        rw [eu1, eu2]
        by_cases hp_pos : 0 < item.1
        · exact int_mid_lo hp_pos (hlo_all item (List.mem_filter.mpr ⟨hm, by simpa using hp_pos⟩)) hq0_p (by omega) rfl
        · by_cases hp_neg : item.1 < 0
          · exact int_mid_hi hp_neg (hhi_all item (List.mem_filter.mpr ⟨hm, by simpa using hp_neg⟩)) hlp (by omega) rfl
          · have hp0 : item.1 = 0 := by omega
            have hq_pos : 0 < item.2 := by
              rcases hall item hm with h | h
              · exact absurd h hp_pos
              · exact h
            rw [hp0, Int.zero_mul, Int.zero_add]
            exact Int.mul_pos hq_pos hu2_pos
      · cases po with
        | none =>
          have : q0.2 * lp > 0 := Int.mul_pos hq0_q hlp
          have : (-lq) * (-q0.1) = 0 := by rw [hpo.1]; simp
          omega
        | some p0 =>
          rcases hpo with ⟨hp0_m, rfl, hlq_neg⟩
          exact Or.inr (Or.inr ⟨(lp, lq), hp0_m, q0, hq0_m, hlp, hlq_neg, hq0_p, hq0_q, by rw [Int.mul_comm lp q0.2]; dsimp only; omega⟩)

/-- Exact 2D halfspace feasibility with `u > 0, v ≥ 0` vs singleton/pair obstruction on `(Int × Int)`. -/
theorem feas_2d_pos_nonneg_or_obs (L : List (Int × Int)) :
    (∃ u v : Nat, u > 0 ∧ ∀ p ∈ L, p.1 * u + p.2 * v > 0) ∨
    (∃ p ∈ L, p.1 ≤ 0 ∧ p.2 ≤ 0) ∨
    (∃ p ∈ L, ∃ q ∈ L, p.1 ≤ 0 ∧ p.2 > 0 ∧ q.1 > 0 ∧ q.2 < 0 ∧ (-p.1) * (-q.2) ≥ q.1 * p.2) := by
  by_cases hnonpos : ∃ p ∈ L, p.1 ≤ 0 ∧ p.2 ≤ 0
  · exact Or.inr (Or.inl hnonpos)
  · have hall : ∀ p ∈ L, 0 < p.1 ∨ 0 < p.2 := by
      intro p hp
      apply Classical.byContradiction
      intro hno
      exact hnonpos ⟨p, hp, by omega, by omega⟩
    let loCands := L.filter (fun p => decide (p.1 ≤ 0 ∧ 0 < p.2))
    let hiCands := L.filter (fun p => decide (0 < p.1 ∧ p.2 < 0))
    by_cases hlo_nil : loCands = []
    · refine Or.inl ⟨1, 0, Nat.zero_lt_one, ?_⟩
      intro p hp
      have hp_pos : 0 < p.1 := by
        apply Classical.byContradiction
        intro hnp
        have hq : 0 < p.2 := by
          rcases hall p hp with h | h
          · exact absurd h hnp
          · exact h
        have hmem : p ∈ loCands := List.mem_filter.mpr ⟨hp, by simp [show p.1 ≤ 0 by omega, hq]⟩
        rw [hlo_nil] at hmem; simp at hmem
      simp only [Int.ofNat_one, Int.ofNat_zero, Int.mul_one, Int.mul_zero, Int.add_zero]
      exact hp_pos
    · have hlo_ex : ∃ (p0 : Int × Int), p0 ∈ L ∧ p0.1 ≤ 0 ∧ 0 < p0.2 ∧
          (∀ item ∈ loCands, item.1 * p0.2 + item.2 * (-p0.1) ≥ 0) := by
        have hsub : ∀ sub : List (Int × Int), sub ≠ [] → (∀ it ∈ sub, it ∈ loCands) →
            ∃ p0 ∈ L, p0.1 ≤ 0 ∧ 0 < p0.2 ∧
              (∀ item ∈ sub, item.1 * p0.2 + item.2 * (-p0.1) ≥ 0) := by
          intro sub hne hsub_mem
          induction sub with
          | nil => exact absurd rfl hne
          | cons it rest ih =>
            have hit_lo : it ∈ loCands := hsub_mem it (by simp)
            have hit_mem : it ∈ L := (List.mem_filter.mp hit_lo).1
            have hit_f : it.1 ≤ 0 ∧ 0 < it.2 := by simpa using (List.mem_filter.mp hit_lo).2
            cases rest with
            | nil =>
              refine ⟨it, hit_mem, hit_f.1, hit_f.2, ?_⟩
              intro item hm; simp at hm; subst hm
              rw [Int.mul_neg, Int.mul_comm item.2 item.1]; omega
            | cons r0 rs =>
              rcases ih (by simp) (fun x hx => hsub_mem x (by simp [hx])) with ⟨p0, hp0_m, hp0_1, hp0_2, hrest⟩
              by_cases hupd : it.1 * p0.2 + it.2 * (-p0.1) < 0
              · refine ⟨it, hit_mem, hit_f.1, hit_f.2, ?_⟩
                intro item hm; simp only [List.mem_cons] at hm
                rcases hm with rfl | hm
                · rw [Int.mul_neg, Int.mul_comm item.2 item.1]; omega
                · have hit2_f : item.1 ≤ 0 ∧ 0 < item.2 := by
                    simpa using (List.mem_filter.mp (hsub_mem item (by simp [hm]))).2
                  have hm' : item ∈ r0 :: rs := List.mem_cons.mpr hm
                  have hro' : item.2 * (-p0.1) + item.1 * p0.2 ≥ 0 := by
                    have hro := hrest item hm'; omega
                  have hup' : it.2 * (-p0.1) + it.1 * p0.2 < 0 := by omega
                  have hres := int_lo_step hit_f.2 hp0_2 hit2_f.2 hro' hup'
                  omega
              · refine ⟨p0, hp0_m, hp0_1, hp0_2, ?_⟩
                intro item hm; simp only [List.mem_cons] at hm
                rcases hm with rfl | hm
                · omega
                · exact hrest item (List.mem_cons.mpr hm)
        exact hsub loCands hlo_nil (fun _ hx => hx)
      rcases hlo_ex with ⟨p0, hp0_m, hp0_1, hp0_2, hlo_all⟩
      by_cases hhi_nil : hiCands = []
      · let u := p0.2.toNat
        let v := (-p0.1 + 1).toNat
        refine Or.inl ⟨u, v, by omega, ?_⟩
        intro item hm
        have eu : (u : Int) = p0.2 := by omega
        have ev : (v : Int) = -p0.1 + 1 := by omega
        rw [eu, ev]
        by_cases hlo_c : item.1 ≤ 0
        · have hq : 0 < item.2 := by
            rcases hall item hm with h | h
            · exact absurd h (by omega)
            · exact h
          have hlo := hlo_all item (List.mem_filter.mpr ⟨hm, by simp [hlo_c, hq]⟩)
          rw [Int.mul_add, Int.mul_one]
          omega
        · have hpos1 : 0 < item.1 := by omega
          have hnonneg2 : 0 ≤ item.2 := by
            apply Classical.byContradiction; intro hneg2
            have hmem : item ∈ hiCands := List.mem_filter.mpr ⟨hm, by simp [hpos1, show item.2 < 0 by omega]⟩
            rw [hhi_nil] at hmem; simp at hmem
          have m1 : item.1 * p0.2 > 0 := Int.mul_pos hpos1 hp0_2
          have m2 : item.2 * (-p0.1 + 1) ≥ 0 := Int.mul_nonneg hnonneg2 (by omega)
          omega
      · have hhi_ex : ∃ q0 ∈ L, 0 < q0.1 ∧ q0.2 < 0 ∧
            (∀ item ∈ hiCands, item.1 * (-q0.2) + item.2 * q0.1 ≥ 0) := by
          have hsub : ∀ sub : List (Int × Int), sub ≠ [] → (∀ it ∈ sub, it ∈ hiCands) →
              ∃ q0 ∈ L, 0 < q0.1 ∧ q0.2 < 0 ∧
                (∀ item ∈ sub, item.1 * (-q0.2) + item.2 * q0.1 ≥ 0) := by
            intro sub hne hsub_mem
            induction sub with
            | nil => exact absurd rfl hne
            | cons it rest ih =>
              have hit_hi : it ∈ hiCands := hsub_mem it (by simp)
              have hit_mem : it ∈ L := (List.mem_filter.mp hit_hi).1
              have hit_f : 0 < it.1 ∧ it.2 < 0 := by simpa using (List.mem_filter.mp hit_hi).2
              cases rest with
              | nil =>
                refine ⟨it, hit_mem, hit_f.1, hit_f.2, ?_⟩
                intro item hm; simp at hm; subst hm
                rw [Int.mul_neg, Int.mul_comm item.2 item.1]; omega
              | cons r0 rs =>
                rcases ih (by simp) (fun x hx => hsub_mem x (by simp [hx])) with ⟨q0, hq0_m, hq0_1, hq0_2, hrest⟩
                by_cases hupd : it.1 * (-q0.2) + it.2 * q0.1 < 0
                · refine ⟨it, hit_mem, hit_f.1, hit_f.2, ?_⟩
                  intro item hm; simp only [List.mem_cons] at hm
                  rcases hm with rfl | hm
                  · rw [Int.mul_neg, Int.mul_comm item.2 item.1]; omega
                  · have hit2_f : 0 < item.1 ∧ item.2 < 0 := by
                      simpa using (List.mem_filter.mp (hsub_mem item (by simp [hm]))).2
                    have hm' : item ∈ r0 :: rs := List.mem_cons.mpr hm
                    have hro' : item.2 * q0.1 + item.1 * (-q0.2) ≥ 0 := by
                      have hro := hrest item hm'; omega
                    have hup' : it.2 * q0.1 + it.1 * (-q0.2) < 0 := by omega
                    have hres := int_hi_step hit_f.2 hq0_2 hit2_f.2 hro' hup'
                    omega
                · refine ⟨q0, hq0_m, hq0_1, hq0_2, ?_⟩
                  intro item hm; simp only [List.mem_cons] at hm
                  rcases hm with rfl | hm
                  · omega
                  · exact hrest item (List.mem_cons.mpr hm)
          exact hsub hiCands hhi_nil (fun _ hx => hx)
        rcases hhi_ex with ⟨q0, hq0_m, hq0_1, hq0_2, hhi_all⟩
        by_cases hgap : (-p0.1) * (-q0.2) < q0.1 * p0.2
        · let u_i := 2 * p0.2 * (-q0.2)
          let v_i := (-p0.1) * (-q0.2) + q0.1 * p0.2
          have hu_pos : 0 < u_i := Int.mul_pos (Int.mul_pos (by decide) hp0_2) (by omega)
          have hv_pos : 0 < v_i := by
            have p1 : (-p0.1) * (-q0.2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
            have p2 : q0.1 * p0.2 > 0 := Int.mul_pos hq0_1 hp0_2
            omega
          refine Or.inl ⟨u_i.toNat, v_i.toNat, by omega, ?_⟩
          intro item hm
          have eu : (u_i.toNat : Int) = u_i := by omega
          have ev : (v_i.toNat : Int) = v_i := by omega
          rw [eu, ev]
          by_cases hlo_c : item.1 ≤ 0
          · have hq : 0 < item.2 := by
              rcases hall item hm with h | h
              · exact absurd h (by omega)
              · exact h
            have hlo := hlo_all item (List.mem_filter.mpr ⟨hm, by simp [hlo_c, hq]⟩)
            have hlo' : item.2 * (-p0.1) + item.1 * p0.2 ≥ 0 := by omega
            have hv_gt : v_i > 2 * ((-p0.1) * (-q0.2)) := by omega
            have hu_eq : u_i = 2 * p0.2 * (-q0.2) := rfl
            rw [Int.add_comm (item.1 * u_i) (item.2 * v_i)]
            exact int_mid_lo hq hlo' hq0_2 hv_gt hu_eq
          · by_cases hhi_c : item.2 < 0
            · have hpos1 : 0 < item.1 := by omega
              have hhi := hhi_all item (List.mem_filter.mpr ⟨hm, by simp [hpos1, hhi_c]⟩)
              have hhi' : item.2 * q0.1 + item.1 * (-q0.2) ≥ 0 := by omega
              have hv_lt : v_i < 2 * (q0.1 * p0.2) := by omega
              have hu_eq : u_i = 2 * p0.2 * (-q0.2) := rfl
              rw [Int.add_comm (item.1 * u_i) (item.2 * v_i)]
              exact int_mid_hi hhi_c hhi' hp0_2 hv_lt hu_eq
            · have hp1 : 0 < item.1 := by omega
              have hp2 : 0 ≤ item.2 := by omega
              have m1 : item.1 * u_i > 0 := Int.mul_pos hp1 hu_pos
              have m2 : item.2 * v_i ≥ 0 := Int.mul_nonneg hp2 (Int.le_of_lt hv_pos)
              omega
        · exact Or.inr (Or.inr ⟨p0, hp0_m, q0, hq0_m, hp0_1, hp0_2, hq0_1, hq0_2, by omega⟩)

/-! ## Section 5: Complete Proof of Lemma 8.3 (`Lt3r2`) and Exact `2`-TR Characterization -/

/-- No `2`-partial-sum obstruction exists against `candYmax n m1 m2`. -/
def No2PsumObs (n m1 m2 : Vec3) : Prop :=
  ∀ a ∈ [m1, m2], ∀ b ∈ [m1, m2], ∀ y1 ∈ candYmax n m1 m2, ∀ y2 ∈ candYmax n m1 m2,
    ¬ (p1N a + p1N b ≤ p1N y1 + p1N y2 ∧
       p2N a + p2N b ≤ p2N y1 + p2N y2 ∧
       p3N a + p3N b ≤ p3N y1 + p3N y2)

theorem vectorTradeRobust2_iff_no2PsumObs (n m1 m2 : Vec3)
    (hm1 : InBox n m1) (hm2 : InBox n m2) :
    VectorTradeRobust n m1 m2 2 ↔ No2PsumObs n m1 m2 := by
  constructor
  · intro hVTR a ha b hb y1 hy1 y2 hy2 hle
    have ha_in : InBox n a ∧ Wins m1 m2 a := by
      simp at ha; rcases ha with rfl | rfl
      · exact ⟨hm1, Or.inl (shiftLe_refl _)⟩
      · exact ⟨hm2, Or.inr (shiftLe_refl _)⟩
    have hb_in : InBox n b ∧ Wins m1 m2 b := by
      simp at hb; rcases hb with rfl | rfl
      · exact ⟨hm1, Or.inl (shiftLe_refl _)⟩
      · exact ⟨hm2, Or.inr (shiftLe_refl _)⟩
    have hy1_l := candYmax_all_losing n m1 m2 y1 hy1
    have hy2_l := candYmax_all_losing n m1 m2 y2 hy2
    exact psum2_implies_not_2TR n m1 m2 a b y1 y2 ha_in hb_in hy1_l hy2_l hle.1 hle.2.1 hle.2.2 hVTR
  · intro hNo xs ys hpos hle hlen hxs hys hsum
    have hxs_le2 : xs.length = 1 ∨ xs.length = 2 := by omega
    rcases hxs_le2 with h1 | h2
    · have hy1 : ys.length = 1 := by omega
      cases xs with
      | nil => simp at h1
      | cons x xs' =>
        cases xs' with
        | cons _ _ => simp at h1
        | nil =>
          cases ys with
          | nil => simp at hy1
          | cons y ys' =>
            cases ys' with
            | cons _ _ => simp at hy1
            | nil =>
              have hx := hxs x (by simp)
              have hy := hys y (by simp)
              simp only [sumVec3_cons, sumVec3_nil, Vec3.add, Nat.add_zero] at hsum
              have hxy_eq : x = y := by cases x; cases y; exact hsum
              rw [hxy_eq] at hx
              exact hy.2 hx.2
    · have hy2 : ys.length = 2 := by omega
      cases xs with
      | nil => simp at h2
      | cons x1 xs1 =>
        cases xs1 with
        | nil => simp at h2
        | cons x2 xs2 =>
          cases xs2 with
          | cons _ _ => simp at h2
          | nil =>
            cases ys with
            | nil => simp at hy2
            | cons y1 ys1 =>
              cases ys1 with
              | nil => simp at hy2
              | cons y2 ys2 =>
                cases ys2 with
                | cons _ _ => simp at hy2
                | nil =>
                  have hx1 := hxs x1 (by simp)
                  have hx2 := hxs x2 (by simp)
                  have hy1 := hys y1 (by simp)
                  have hy2 := hys y2 (by simp)
                  rcases candYmax_dominates_all_losing n m1 m2 y1 hy1.1 hy1.2 with ⟨yc1, hyc1_m, hy1_sh⟩
                  rcases candYmax_dominates_all_losing n m1 m2 y2 hy2.1 hy2.2 with ⟨yc2, hyc2_m, hy2_sh⟩
                  have ha : ∃ a ∈ [m1, m2], ShiftLe a x1 := by
                    rcases hx1.2 with hs | hs
                    · exact ⟨m1, by simp, hs⟩
                    · exact ⟨m2, by simp, hs⟩
                  have hb : ∃ b ∈ [m1, m2], ShiftLe b x2 := by
                    rcases hx2.2 with hs | hs
                    · exact ⟨m1, by simp, hs⟩
                    · exact ⟨m2, by simp, hs⟩
                  rcases ha with ⟨a, ham, ha_sh⟩
                  rcases hb with ⟨b, hbm, hb_sh⟩
                  refine hNo a ham b hbm yc1 hyc1_m yc2 hyc2_m ?_
                  simp only [sumVec3_cons, sumVec3_nil, Vec3.add, Nat.add_zero] at hsum
                  have s1 : x1.c1 + x2.c1 = y1.c1 + y2.c1 := congrArg Vec3.c1 hsum
                  have s2 : x1.c2 + x2.c2 = y1.c2 + y2.c2 := congrArg Vec3.c2 hsum
                  have s3 : x1.c3 + x2.c3 = y1.c3 + y2.c3 := congrArg Vec3.c3 hsum
                  rcases ha_sh with ⟨ha1, ha2, ha3⟩
                  rcases hb_sh with ⟨hb1, hb2, hb3⟩
                  rcases hy1_sh with ⟨hy11, hy12, hy13⟩
                  rcases hy2_sh with ⟨hy21, hy22, hy23⟩
                  simp only [p1N, p2N, p3N] at *
                  exact ⟨by omega, by omega, by omega⟩

/-- First infinite family from Lemma 8.3 (`M_1` in Freixas–Freixas–Kurz). -/
def InFamily1 (n m1 m2 : Vec3) : Prop :=
  ∃ l k1 k2 k3 : Nat,
    n = ⟨3 + k1 + 2 * l, 3 + k2, 5 + k3 + 2 * l⟩ ∧
    m1 = ⟨n.c1 - (l + 1), n.c2 - 1, n.c3 - (l + 2)⟩ ∧
    m2 = ⟨n.c1 - 2 * (l + 1), n.c2 - 1, n.c3⟩

/-- Second infinite family from Lemma 8.3 (`M_2` in Freixas–Freixas–Kurz). -/
def InFamily2 (n m1 m2 : Vec3) : Prop :=
  ∃ l k1 k2 : Nat,
    n = ⟨3 + k1 + 2 * l, 3 + k2, 5 + 2 * l⟩ ∧
    m1 = ⟨l + 1, 1, l + 2⟩ ∧
    m2 = ⟨0, 1, 2 * (l + 2)⟩

theorem family1_valid (n m1 m2 : Vec3) (h : InFamily1 n m1 m2) : ValidT3R2 n m1 m2 := by
  rcases h with ⟨l, k1, k2, k3, rfl, rfl, rfl⟩
  simp only [ValidT3R2, InBox, ShiftLe, p1N, p2N, p3N]
  refine ⟨by omega, by omega, by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ?_, ?_, Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩, Or.inl (by omega)⟩
  · rintro ⟨_, _, h3⟩; omega
  · rintro ⟨h1, _⟩; omega

theorem family2_valid (n m1 m2 : Vec3) (h : InFamily2 n m1 m2) : ValidT3R2 n m1 m2 := by
  rcases h with ⟨l, k1, k2, rfl, rfl, rfl⟩
  simp only [ValidT3R2, InBox, ShiftLe, p1N, p2N, p3N]
  refine ⟨by omega, by omega, by omega, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ?_, ?_, Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩, Or.inl (by omega)⟩
  · rintro ⟨_, _, h3⟩; omega
  · rintro ⟨h1, _⟩; omega

private theorem family1_losing_bound (l k1 k2 k3 : Nat) (y : Vec3)
    (hin : InBox ⟨3 + k1 + 2 * l, 3 + k2, 5 + k3 + 2 * l⟩ y)
    (hlos : Loses ⟨k1 + l + 2, k2 + 2, k3 + l + 3⟩ ⟨k1 + 1, k2 + 2, 5 + k3 + 2 * l⟩ y) :
    p1N y ≤ k1 ∨
    (p1N y ≤ k1 + l + 1 ∧ p2N y ≤ k1 + k2 + 2) ∨
    (p1N y ≤ k1 + l + 1 ∧ p3N y ≤ k1 + k2 + k3 + 2 * l + 7) ∨
    (p2N y ≤ k1 + k2 + l + 3 ∧ p3N y ≤ k1 + k2 + k3 + 2 * l + 7) ∨
    p3N y ≤ k1 + k2 + k3 + 2 * l + 6 := by
  have hn1 : ¬ ShiftLe ⟨k1 + l + 2, k2 + 2, k3 + l + 3⟩ y := fun hw => hlos (Or.inl hw)
  have hn2 : ¬ ShiftLe ⟨k1 + 1, k2 + 2, 5 + k3 + 2 * l⟩ y := fun hw => hlos (Or.inr hw)
  rcases hin with ⟨hy1, hy2, hy3⟩
  dsimp only at hy1 hy2 hy3
  simp only [p1N, p2N, p3N]
  rcases not_shiftLe hn1 with h1a | h1b | h1c <;>
    rcases not_shiftLe hn2 with h2a | h2b | h2c <;>
    · dsimp only at *; omega

theorem family1_2TR (n m1 m2 : Vec3) (h : InFamily1 n m1 m2) : PlayerTradeRobust n m1 m2 2 := by
  have hv := family1_valid n m1 m2 h
  rw [playerTradeRobust_iff_vectorTradeRobust n m1 m2 ⟨hv.1, hv.2.1, hv.2.2.1⟩ 2]
  rw [vectorTradeRobust2_iff_no2PsumObs n m1 m2 hv.2.2.2.1 hv.2.2.2.2.1]
  rcases h with ⟨l, k1, k2, k3, rfl, rfl, rfl⟩
  have hm1_eq : (⟨(3 + k1 + 2 * l) - (l + 1), (3 + k2) - 1, (5 + k3 + 2 * l) - (l + 2)⟩ : Vec3) =
      ⟨k1 + l + 2, k2 + 2, k3 + l + 3⟩ := by congr 1 <;> omega
  have hm2_eq : (⟨(3 + k1 + 2 * l) - 2 * (l + 1), (3 + k2) - 1, 5 + k3 + 2 * l⟩ : Vec3) =
      ⟨k1 + 1, k2 + 2, 5 + k3 + 2 * l⟩ := by congr 1 <;> omega
  rw [hm1_eq, hm2_eq]
  intro a ha b hb y1 hy1 y2 hy2 hle
  have hy1_all := candYmax_all_losing _ _ _ y1 hy1
  have hy2_all := candYmax_all_losing _ _ _ y2 hy2
  have hy1_b := family1_losing_bound l k1 k2 k3 y1 hy1_all.1 hy1_all.2
  have hy2_b := family1_losing_bound l k1 k2 k3 y2 hy2_all.1 hy2_all.2
  rcases hy1_all.1 with ⟨hy1_1, hy1_2, hy1_3⟩
  rcases hy2_all.1 with ⟨hy2_1, hy2_2, hy2_3⟩
  dsimp only at hy1_1 hy1_2 hy1_3 hy2_1 hy2_2 hy2_3
  simp at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [p1N, p2N, p3N] at hle hy1_b hy2_b <;>
    rcases hy1_b with c1 | c1 | c1 | c1 | c1 <;> rcases hy2_b with c2 | c2 | c2 | c2 | c2 <;> omega

private theorem family2_losing_bound (l k1 k2 : Nat) (y : Vec3)
    (hin : InBox ⟨3 + k1 + 2 * l, 3 + k2, 5 + 2 * l⟩ y)
    (hlos : Loses ⟨l + 1, 1, l + 2⟩ ⟨0, 1, 2 * (l + 2)⟩ y) :
    (p1N y ≤ l ∧ p2N y = 0) ∨
    (p1N y ≤ l ∧ p3N y ≤ 2 * l + 4) ∨
    (p2N y ≤ l + 1 ∧ p3N y ≤ 2 * l + 4) ∨
    p3N y ≤ 2 * l + 3 := by
  have hn1 : ¬ ShiftLe ⟨l + 1, 1, l + 2⟩ y := fun hw => hlos (Or.inl hw)
  have hn2 : ¬ ShiftLe ⟨0, 1, 2 * (l + 2)⟩ y := fun hw => hlos (Or.inr hw)
  rcases hin with ⟨hy1, hy2, hy3⟩
  dsimp only at hy1 hy2 hy3
  simp only [p1N, p2N, p3N]
  rcases not_shiftLe hn1 with h1a | h1b | h1c <;>
    rcases not_shiftLe hn2 with h2a | h2b | h2c <;>
    · dsimp only at *; omega

theorem family2_2TR (n m1 m2 : Vec3) (h : InFamily2 n m1 m2) : PlayerTradeRobust n m1 m2 2 := by
  have hv := family2_valid n m1 m2 h
  rw [playerTradeRobust_iff_vectorTradeRobust n m1 m2 ⟨hv.1, hv.2.1, hv.2.2.1⟩ 2]
  rw [vectorTradeRobust2_iff_no2PsumObs n m1 m2 hv.2.2.2.1 hv.2.2.2.2.1]
  rcases h with ⟨l, k1, k2, rfl, rfl, rfl⟩
  intro a ha b hb y1 hy1 y2 hy2 hle
  have hy1_all := candYmax_all_losing _ _ _ y1 hy1
  have hy2_all := candYmax_all_losing _ _ _ y2 hy2
  have hy1_b := family2_losing_bound l k1 k2 y1 hy1_all.1 hy1_all.2
  have hy2_b := family2_losing_bound l k1 k2 y2 hy2_all.1 hy2_all.2
  rcases hy1_all.1 with ⟨hy1_1, hy1_2, hy1_3⟩
  rcases hy2_all.1 with ⟨hy2_1, hy2_2, hy2_3⟩
  dsimp only at hy1_1 hy1_2 hy1_3 hy2_1 hy2_2 hy2_3
  simp at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [p1N, p2N, p3N] at hle hy1_b hy2_b <;>
    rcases hy1_b with c1 | c1 | c1 | c1 <;> rcases hy2_b with c2 | c2 | c2 | c2 <;> omega

theorem family1_not_3TR (n m1 m2 : Vec3) (h : InFamily1 n m1 m2) : ¬ PlayerTradeRobust n m1 m2 3 := by
  have hv := family1_valid n m1 m2 h
  rw [playerTradeRobust_iff_vectorTradeRobust n m1 m2 ⟨hv.1, hv.2.1, hv.2.2.1⟩ 3]
  rcases h with ⟨l, k1, k2, k3, rfl, rfl, rfl⟩
  have hm1_eq : (⟨(3 + k1 + 2 * l) - (l + 1), (3 + k2) - 1, (5 + k3 + 2 * l) - (l + 2)⟩ : Vec3) =
      ⟨k1 + l + 2, k2 + 2, k3 + l + 3⟩ := by congr 1 <;> omega
  have hm2_eq : (⟨(3 + k1 + 2 * l) - 2 * (l + 1), (3 + k2) - 1, 5 + k3 + 2 * l⟩ : Vec3) =
      ⟨k1 + 1, k2 + 2, 5 + k3 + 2 * l⟩ := by congr 1 <;> omega
  rw [hm1_eq, hm2_eq]
  intro hVTR
  let n' : Vec3 := ⟨3 + k1 + 2 * l, 3 + k2, 5 + k3 + 2 * l⟩
  let m1' : Vec3 := ⟨k1 + l + 2, k2 + 2, k3 + l + 3⟩
  let m2' : Vec3 := ⟨k1 + 1, k2 + 2, 5 + k3 + 2 * l⟩
  let y1 : Vec3 := ⟨k1, k2 + 3, 5 + k3 + 2 * l⟩
  let y2 : Vec3 := ⟨3 + k1 + 2 * l, k2 + 3, k3⟩
  let y3 : Vec3 := ⟨3 + k1 + l, k2, k3 + l + 4⟩
  have hsum : sumVec3 [m1', m1', m1'] = sumVec3 [y1, y2, y3] := by
    simp only [sumVec3_cons, sumVec3_nil, Vec3.add, Nat.add_zero, m1', y1, y2, y3]
    congr 1 <;> omega
  have hm1_in : InBox n' m1' ∧ Wins m1' m2' m1' := by
    refine ⟨?_, Or.inl (shiftLe_refl _)⟩
    simp only [InBox, n', m1']; refine ⟨by omega, by omega, by omega⟩
  have hy1_l : InBox n' y1 ∧ Loses m1' m2' y1 := by
    refine ⟨by simp only [InBox, n', y1]; exact ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Loses, Wins, ShiftLe, p1N, p2N, p3N, y1, m1', m2']; omega
  have hy2_l : InBox n' y2 ∧ Loses m1' m2' y2 := by
    refine ⟨by simp only [InBox, n', y2]; exact ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Loses, Wins, ShiftLe, p1N, p2N, p3N, y2, m1', m2']; omega
  have hy3_l : InBox n' y3 ∧ Loses m1' m2' y3 := by
    refine ⟨by simp only [InBox, n', y3]; exact ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Loses, Wins, ShiftLe, p1N, p2N, p3N, y3, m1', m2']; omega
  exact hVTR [m1', m1', m1'] [y1, y2, y3] (by simp) (by simp) (by simp)
    (fun x hx => by simp at hx; rcases hx with rfl; exact hm1_in)
    (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl; exact hy1_l; exact hy2_l; exact hy3_l)
    hsum

theorem family2_not_3TR (n m1 m2 : Vec3) (h : InFamily2 n m1 m2) : ¬ PlayerTradeRobust n m1 m2 3 := by
  have hv := family2_valid n m1 m2 h
  rw [playerTradeRobust_iff_vectorTradeRobust n m1 m2 ⟨hv.1, hv.2.1, hv.2.2.1⟩ 3]
  rcases h with ⟨l, k1, k2, rfl, rfl, rfl⟩
  intro hVTR
  let n' : Vec3 := ⟨3 + k1 + 2 * l, 3 + k2, 5 + 2 * l⟩
  let m1' : Vec3 := ⟨l + 1, 1, l + 2⟩
  let m2' : Vec3 := ⟨0, 1, 2 * (l + 2)⟩
  let y1 : Vec3 := ⟨0, 0, 2 * l + 5⟩
  let y2 : Vec3 := ⟨2 * l + 3, 0, 0⟩
  let y3 : Vec3 := ⟨l, 3, l + 1⟩
  have hsum : sumVec3 [m1', m1', m1'] = sumVec3 [y1, y2, y3] := by
    simp only [sumVec3_cons, sumVec3_nil, Vec3.add, Nat.add_zero, m1', y1, y2, y3]
    congr 1 <;> omega
  have hm1_in : InBox n' m1' ∧ Wins m1' m2' m1' := by
    refine ⟨?_, Or.inl (shiftLe_refl _)⟩
    simp only [InBox, n', m1']; exact ⟨by omega, by omega, by omega⟩
  have hy1_l : InBox n' y1 ∧ Loses m1' m2' y1 := by
    refine ⟨by simp only [InBox, n', y1]; exact ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Loses, Wins, ShiftLe, p1N, p2N, p3N, y1, m1', m2']; omega
  have hy2_l : InBox n' y2 ∧ Loses m1' m2' y2 := by
    refine ⟨by simp only [InBox, n', y2]; exact ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Loses, Wins, ShiftLe, p1N, p2N, p3N, y2, m1', m2']; omega
  have hy3_l : InBox n' y3 ∧ Loses m1' m2' y3 := by
    refine ⟨by simp only [InBox, n', y3]; exact ⟨by omega, by omega, by omega⟩, ?_⟩
    simp only [Loses, Wins, ShiftLe, p1N, p2N, p3N, y3, m1', m2']; omega
  exact hVTR [m1', m1', m1'] [y1, y2, y3] (by simp) (by simp) (by simp)
    (fun x hx => by simp at hx; rcases hx with rfl; exact hm1_in)
    (fun y hy => by simp at hy; rcases hy with rfl | rfl | rfl; exact hy1_l; exact hy2_l; exact hy3_l)
    hsum

/-! ## Section 6: Exact 4-Sign-Case 2D-Slice Classification & Conjecture 8.4 -/

private theorem sum_ge_len_mul (q : Nat) :
    ∀ xs : List Nat, (∀ a ∈ xs, q ≤ a) → xs.length * q ≤ xs.sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx : q ≤ x := h x (by simp)
    have hrest := sum_ge_len_mul q xs (fun a ha => h a (by simp [ha]))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

private theorem sum_add_len_le_len_mul (q : Nat) :
    ∀ ys : List Nat, (∀ b ∈ ys, b + 1 ≤ q) → ys.sum + ys.length ≤ ys.length * q
  | [], _ => by simp
  | y :: ys, h => by
    have hy : y + 1 ≤ q := h y (by simp)
    have hrest := sum_add_len_le_len_mul q ys (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

private theorem wt_sumVec3 (w1 w2 w3 : Nat) :
    ∀ xs : List Vec3,
      w1 * (sumVec3 xs).c1 + w2 * (sumVec3 xs).c2 + w3 * (sumVec3 xs).c3 =
      (xs.map (fun x => w1 * x.c1 + w2 * x.c2 + w3 * x.c3)).sum
  | [] => by simp
  | x :: xs => by
    have hrest := wt_sumVec3 w1 w2 w3 xs
    simp only [sumVec3_cons, Vec3.add, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem weighted_implies_vectorTradeRobust (n m1 m2 : Vec3) (k : Nat)
    (hw : Weighted n m1 m2) : VectorTradeRobust n m1 m2 k := by
  rcases hw with ⟨w1, w2, w3, q, _, _, hwt⟩
  intro xs ys hpos _hlen_k hlen hxs hys hsum
  let f : Vec3 → Nat := fun x => w1 * x.c1 + w2 * x.c2 + w3 * x.c3
  have hx_ge : ∀ v ∈ xs.map f, q ≤ v := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    exact (hwt x (hxs x hx).1).mp (hxs x hx).2
  have hy_lt : ∀ v ∈ ys.map f, v + 1 ≤ q := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hn : ¬ (f y ≥ q) := fun hq => (hys y hy).2 ((hwt y (hys y hy).1).mpr hq)
    omega
  have hs1 := sum_ge_len_mul q (xs.map f) hx_ge
  have hs2 := sum_add_len_le_len_mul q (ys.map f) hy_lt
  rw [List.length_map] at hs1 hs2
  rw [← hlen] at hs2
  have hsum_wt : (xs.map f).sum = (ys.map f).sum := by
    rw [← wt_sumVec3 w1 w2 w3 xs, ← wt_sumVec3 w1 w2 w3 ys, hsum]
  omega

theorem weighted_implies_playerTradeRobust (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2) (k : Nat)
    (hw : Weighted n m1 m2) : PlayerTradeRobust n m1 m2 k :=
  (playerTradeRobust_iff_vectorTradeRobust n m1 m2 ⟨hv.1, hv.2.1, hv.2.2.1⟩ k).mpr
    (weighted_implies_vectorTradeRobust n m1 m2 k hw)

def candBound (n m1 m2 : Vec3) (i j : Nat) : Int × Int × Int :=
  let N : Int := (n.c1 : Int) + n.c2 + n.c3
  let a := upperBound3 N m1 i
  let b := upperBound3 N m2 j
  (min a.1 b.1, min a.2.1 b.2.1, min a.2.2 b.2.2)

theorem candYij_dom_of_le (n m1 m2 : Vec3) (i j i' j' : Nat)
    (hle : (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 i' j').1 ∧
           (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 i' j').2.1 ∧
           (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 i' j').2.2)
    (y : Vec3) (hy : candYij n m1 m2 i j = some y) :
    ∃ z, candYij n m1 m2 i' j' = some z ∧ ShiftLe y z := by
  have hy' : maxVecUnder n (candBound n m1 m2 i j).1 (candBound n m1 m2 i j).2.1
      (candBound n m1 m2 i j).2.2 = some y := hy
  have hsp := maxVecUnder_spec n _ _ _ y hy'
  have hp1 : p1 y ≤ (candBound n m1 m2 i' j').1 := by rw [hsp.2.1]; omega
  have hp2 : p2 y ≤ (candBound n m1 m2 i' j').2.1 := by rw [hsp.2.2.1]; omega
  have hp3 : p3 y ≤ (candBound n m1 m2 i' j').2.2 := by rw [hsp.2.2.2.1]; omega
  have hnotnone : candYij n m1 m2 i' j' ≠ none := by
    intro hnone
    exact (maxVecUnder_none_iff n _ _ _).mp hnone ⟨y, hsp.1, hp1, hp2, hp3⟩
  cases hopt : candYij n m1 m2 i' j' with
  | none => exact absurd hopt hnotnone
  | some z =>
    refine ⟨z, rfl, ?_⟩
    exact (maxVecUnder_spec n _ _ _ z hopt).2.2.2.2 y hsp.1 hp1 hp2 hp3

private theorem dot_anti_shiftLe {a b c d e f g h k : Int} {u1 u2 u3 : Nat}
    (hle1 : g ≤ d) (hle2 : h ≤ e) (hle3 : k ≤ f)
    (hpos : (a - d) * u1 + (b - e) * u2 + (c - f) * u3 > 0) :
    (a - g) * u1 + (b - h) * u2 + (c - k) * u3 > 0 := by
  have m1 : (a - d) * (u1 : Int) ≤ (a - g) * (u1 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg u1)
  have m2 : (b - e) * (u2 : Int) ≤ (b - h) * (u2 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg u2)
  have m3 : (c - f) * (u3 : Int) ≤ (c - k) * (u3 : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg u3)
  omega

theorem weighted_of_u_on_basis (n m1 m2 : Vec3) (S : List (Nat × Nat))
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ S,
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (u1 u2 u3 : Nat) (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hpos : ∀ p ∈ S, ∀ z, candYij n m1 m2 p.1 p.2 = some z → ∀ m ∈ [m1, m2],
      (p1 m - p1 z) * u1 + (p2 m - p2 z) * u2 + (p3 m - p3 z) * u3 > 0) :
    Weighted n m1 m2 := by
  apply weighted_of_u_on_candYmax n m1 m2 u1 u2 u3 hu1 hu2
  intro m hm y hy
  unfold candYmax at hy
  rw [List.mem_flatMap] at hy
  rcases hy with ⟨i, hi, hy2⟩
  rw [List.mem_filterMap] at hy2
  rcases hy2 with ⟨j, hj, hyij⟩
  rcases hdom i hi j hj with ⟨p, hpS, hle⟩
  rcases candYij_dom_of_le n m1 m2 i j p.1 p.2 hle y hyij with ⟨z, hz, hyz⟩
  have hp_pos := hpos p hpS z hz m hm
  rcases hyz with ⟨h1, h2, h3⟩
  have h1' : p1 y ≤ p1 z := Int.ofNat_le.mpr h1
  have h2' : p2 y ≤ p2 z := Int.ofNat_le.mpr h2
  have h3' : p3 y ≤ p3 z := Int.ofNat_le.mpr h3
  exact dot_anti_shiftLe h1' h2' h3' hp_pos

private theorem basis_case1_dom (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hdp2 : p2 m2 > p2 m1) (hdp3 : p3 m2 > p3 m1) :
    ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2 := by
  have hp1_le : p1 m2 ≤ p1 m1 := by
    rcases hv.2.2.2.2.2.2.2 with h | h <;> simp only [p1N, p1] at * <;> omega
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact ⟨(0, 0), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(0, 1), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(0, 2), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(0, 0), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(1, 1), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(1, 1), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · refine ⟨(0, 0), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · refine ⟨(2, 2), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(2, 2), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

private theorem basis_case2a_dom (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hdp2 : p2 m2 ≤ p2 m1) :
    ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2 := by
  have hp1_le : p1 m2 ≤ p1 m1 := by
    rcases hv.2.2.2.2.2.2.2 with h | h <;> simp only [p1N, p1] at * <;> omega
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact ⟨(0, 0), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(1, 1), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(0, 2), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(0, 0), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(1, 1), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(1, 2), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(0, 0), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · refine ⟨(1, 1), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(2, 2), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

private theorem basis_case2b_dom (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hdp2 : p2 m2 > p2 m1) (hdp3 : p3 m2 = p3 m1) :
    ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2 := by
  have hp1_le : p1 m2 ≤ p1 m1 := by
    rcases hv.2.2.2.2.2.2.2 with h | h <;> simp only [p1N, p1] at * <;> omega
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact ⟨(0, 0), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(0, 1), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(2, 2), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · refine ⟨(0, 0), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(1, 1), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(1, 1), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · refine ⟨(0, 0), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · refine ⟨(2, 2), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(2, 2), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

private theorem basis_case2c_dom (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hdp2 : p2 m2 > p2 m1) (hdp3 : p3 m2 < p3 m1) :
    ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2 := by
  have hp1_le : p1 m2 ≤ p1 m1 := by
    rcases hv.2.2.2.2.2.2.2 with h | h <;> simp only [p1N, p1] at * <;> omega
  intro i hi j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact ⟨(0, 0), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(0, 1), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(2, 2), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · refine ⟨(0, 0), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(1, 1), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · refine ⟨(1, 1), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · refine ⟨(0, 0), by simp, ?_, ?_, ?_⟩ <;> simp [candBound, upperBound3] <;> omega
  · exact ⟨(2, 1), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(2, 2), by simp, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

private theorem candYij_mem_candYmax (n m1 m2 : Vec3) (i j : Nat)
    (hi : i ∈ [0, 1, 2]) (hj : j ∈ [0, 1, 2]) (y : Vec3) (hy : candYij n m1 m2 i j = some y) :
    y ∈ candYmax n m1 m2 := by
  unfold candYmax
  rw [List.mem_flatMap]
  exact ⟨i, hi, List.mem_filterMap.mpr ⟨j, hj, hy⟩⟩

private theorem no2Psum_elim (n m1 m2 a b y1 y2 : Vec3)
    (hNo : No2PsumObs n m1 m2)
    (ha : a ∈ [m1, m2]) (hb : b ∈ [m1, m2])
    (hy1 : y1 ∈ candYmax n m1 m2) (hy2 : y2 ∈ candYmax n m1 m2)
    (h1 : p1 a + p1 b ≤ p1 y1 + p1 y2)
    (h2 : p2 a + p2 b ≤ p2 y1 + p2 y2)
    (h3 : p3 a + p3 b ≤ p3 y1 + p3 y2) : False := by
  apply hNo a ha b hb y1 hy1 y2 hy2
  simp only [p1N, p2N, p3N, p1, p2, p3] at *
  exact ⟨by omega, by omega, by omega⟩

private theorem maxVecUnder_eval_bounds (n : Vec3) (u1 u2 u3 : Int) (y : Vec3)
    (hy : maxVecUnder n u1 u2 u3 = some y) :
    InBox n y ∧
    p1 y = min (n.c1 : Int) (min u1 (min u2 u3)) ∧
    p2 y = min ((n.c1 : Int) + n.c2) (min (u1 + n.c2) (min u2 u3)) ∧
    p3 y = min ((n.c1 : Int) + n.c2 + n.c3) (min (u1 + n.c2 + n.c3) (min (u2 + n.c3) u3)) := by
  have hsp := maxVecUnder_spec n u1 u2 u3 y hy
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩

private theorem exists_large_M_pos : ∀ L : List (Int × Int), (∀ p ∈ L, p.1 > 0) →
    ∃ M : Nat, M > 0 ∧ ∀ p ∈ L, p.1 * (M : Int) + p.2 > 0
  | [], _ => ⟨1, Nat.zero_lt_one, by simp⟩
  | (a, b) :: xs, h => by
    have ha : 0 < a := h (a, b) (by simp)
    rcases exists_large_M_pos xs (fun q hq => h q (by simp [hq])) with ⟨M0, hM0, hxs⟩
    let B : Nat := (-b).toNat + 1
    let M : Nat := max M0 B
    refine ⟨M, Nat.lt_of_lt_of_le hM0 (Nat.le_max_left _ _), ?_⟩
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hqxs
    · dsimp only
      have h1 : (1 : Int) * (M : Int) ≤ a * (M : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg M)
      have hM_ge : (B : Int) ≤ (M : Int) := Int.ofNat_le.mpr (Nat.le_max_right _ _)
      have hB_gt : -b < (B : Int) := by simp [B]; omega
      omega
    · have hq1 : 0 < q.1 := h q (by simp [hqxs])
      have hqM := hxs q hqxs
      have hM_ge : (M0 : Int) ≤ (M : Int) := Int.ofNat_le.mpr (Nat.le_max_left _ _)
      have hmul : q.1 * (M0 : Int) ≤ q.1 * (M : Int) :=
        Int.mul_le_mul_of_nonneg_left hM_ge (by omega)
      omega

private theorem mul_triple_M_l {d1 d2 d3 M a b : Int} :
    d1 * (M * a) + d2 * (M * b) + d3 = (d1 * a + d2 * b) * M + d3 := by
  rw [← Int.mul_assoc d1 M a, ← Int.mul_assoc d2 M b, Int.mul_comm d1 M, Int.mul_comm d2 M,
      Int.mul_assoc M d1 a, Int.mul_assoc M d2 b, ← Int.mul_add, Int.mul_comm M _, Int.add_mul]

private theorem mul_triple_M_m {d1 d2 d3 M a c : Int} :
    d1 * (M * a) + d2 + d3 * (M * c) = (d1 * a + d3 * c) * M + d2 := by
  have hr : d1 * (M * a) + d2 + d3 * (M * c) = M * (d1 * a) + M * (d3 * c) + d2 := by
    rw [← Int.mul_assoc d1 M a, ← Int.mul_assoc d3 M c, Int.mul_comm d1 M, Int.mul_comm d3 M,
        Int.mul_assoc M d1 a, Int.mul_assoc M d3 c]
    omega
  rw [hr, ← Int.mul_add, Int.mul_comm M _, Int.add_mul]

private theorem mul_triple_M_r {d1 d2 d3 M b c : Int} :
    d1 + d2 * (M * b) + d3 * (M * c) = (d2 * b + d3 * c) * M + d1 := by
  have hr : d1 + d2 * (M * b) + d3 * (M * c) = M * (d2 * b) + M * (d3 * c) + d1 := by
    rw [← Int.mul_assoc d2 M b, ← Int.mul_assoc d3 M c, Int.mul_comm d2 M, Int.mul_comm d3 M,
        Int.mul_assoc M d2 b, Int.mul_assoc M d3 c]
    omega
  rw [hr, ← Int.mul_add, Int.mul_comm M _, Int.add_mul]

private theorem mul_triple_plane {d1 d2 d3 M a b A0 B0 s : Int} (hs : s = A0 * a + B0 * b) :
    d1 * (M * a) + d2 * (M * b) + d3 * (M * s - 1) =
    ((d1 + d3 * A0) * a + (d2 + d3 * B0) * b) * M + (-d3) := by
  subst hs
  have h1 : d3 * (M * (A0 * a + B0 * b) - 1) =
      (d3 * A0 * a) * M + (d3 * B0 * b) * M + (-d3) := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_add M (A0 * a) (B0 * b), Int.mul_add d3 _ _]
    have t1 : d3 * (M * (A0 * a)) = (d3 * A0 * a) * M := by
      rw [← Int.mul_assoc d3 M (A0 * a), Int.mul_comm d3 M, Int.mul_assoc M d3 (A0 * a),
          Int.mul_comm M _, Int.mul_assoc d3 A0 a]
    have t2 : d3 * (M * (B0 * b)) = (d3 * B0 * b) * M := by
      rw [← Int.mul_assoc d3 M (B0 * b), Int.mul_comm d3 M, Int.mul_assoc M d3 (B0 * b),
          Int.mul_comm M _, Int.mul_assoc d3 B0 b]
    omega
  have t0a : d1 * (M * a) = (d1 * a) * M := by
    rw [← Int.mul_assoc d1 M a, Int.mul_comm d1 M, Int.mul_assoc M d1 a, Int.mul_comm M _]
  have t0b : d2 * (M * b) = (d2 * b) * M := by
    rw [← Int.mul_assoc d2 M b, Int.mul_comm d2 M, Int.mul_assoc M d2 b, Int.mul_comm M _]
  have h2 : ((d1 + d3 * A0) * a + (d2 + d3 * B0) * b) * M =
      (d1 * a) * M + (d3 * A0 * a) * M + (d2 * b) * M + (d3 * B0 * b) * M := by
    simp only [Int.add_mul]
    omega
  omega

def basisDiffs (n m1 m2 : Vec3) (S : List (Nat × Nat)) : List (Int × Int × Int) :=
  [m1, m2].flatMap fun m =>
    S.filterMap fun p =>
      (candYij n m1 m2 p.1 p.2).map fun z =>
        (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z)

private theorem mem_basisDiffs (n m1 m2 : Vec3) (S : List (Nat × Nat)) (d : Int × Int × Int) :
    d ∈ basisDiffs n m1 m2 S ↔
      ∃ m ∈ [m1, m2], ∃ p ∈ S, ∃ z, candYij n m1 m2 p.1 p.2 = some z ∧
        d = (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) := by
  unfold basisDiffs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hd⟩
    rw [List.mem_filterMap] at hd
    rcases hd with ⟨p, hp, hmap⟩
    cases hopt : candYij n m1 m2 p.1 p.2 with
    | none => simp [hopt] at hmap
    | some z =>
      simp [hopt] at hmap
      exact ⟨m, hm, p, hp, z, hopt, hmap.symm⟩
  · rintro ⟨m, hm, p, hp, z, hz, rfl⟩
    refine ⟨m, hm, List.mem_filterMap.mpr ⟨p, hp, ?_⟩⟩
    simp [hz]

private theorem slice_lex_u3_M (n m1 m2 : Vec3) (S : List (Nat × Nat))
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ S,
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hnonneg : ∀ d ∈ basisDiffs n m1 m2 S, d.2.2 ≥ 0)
    (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hzero : ∀ d ∈ basisDiffs n m1 m2 S, d.2.2 = 0 → d.1 * (a : Int) + d.2.1 * (b : Int) > 0) :
    Weighted n m1 m2 := by
  let D := basisDiffs n m1 m2 S
  let pairs : List (Int × Int) :=
    (D.filter (fun d => decide (d.2.2 > 0))).map (fun d => (d.2.2, d.1 * (a : Int) + d.2.1 * (b : Int)))
  have hpairs : ∀ q ∈ pairs, q.1 > 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    have := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at this
    exact this
  rcases exists_large_M_pos pairs hpairs with ⟨M, hM, hposM⟩
  refine weighted_of_u_on_basis n m1 m2 S hdom a b M ha hb ?_
  intro p hpS z hz m hm
  have hd_mem : (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) ∈ D :=
    (mem_basisDiffs n m1 m2 S _).mpr ⟨m, hm, p, hpS, z, hz, rfl⟩
  have hge : p3 m - p3 z ≥ 0 := hnonneg _ hd_mem
  by_cases hgt : p3 m - p3 z > 0
  · have hpm : (p3 m - p3 z, (p1 m - p1 z) * (a : Int) + (p2 m - p2 z) * (b : Int)) ∈ pairs := by
      refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hd_mem, ?_⟩, rfl⟩
      simp only [decide_eq_true_eq]; exact hgt
    have := hposM _ hpm
    dsimp only at this
    omega
  · have heq0 : p3 m - p3 z = 0 := by omega
    have hz0 := hzero _ hd_mem heq0
    dsimp only at hz0
    rw [heq0]; simp only [Int.zero_mul, Int.add_zero]; exact hz0

private theorem slice_lex_u1_M (n m1 m2 : Vec3) (S : List (Nat × Nat))
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ S,
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hnonneg : ∀ d ∈ basisDiffs n m1 m2 S, d.1 ≥ 0)
    (b c : Nat) (hb : 0 < b)
    (hzero : ∀ d ∈ basisDiffs n m1 m2 S, d.1 = 0 → d.2.1 * (b : Int) + d.2.2 * (c : Int) > 0) :
    Weighted n m1 m2 := by
  let D := basisDiffs n m1 m2 S
  let pairs : List (Int × Int) :=
    (D.filter (fun d => decide (d.1 > 0))).map (fun d => (d.1, d.2.1 * (b : Int) + d.2.2 * (c : Int)))
  have hpairs : ∀ q ∈ pairs, q.1 > 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    have := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at this
    exact this
  rcases exists_large_M_pos pairs hpairs with ⟨M, hM, hposM⟩
  refine weighted_of_u_on_basis n m1 m2 S hdom M b c hM hb ?_
  intro p hpS z hz m hm
  have hd_mem : (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) ∈ D :=
    (mem_basisDiffs n m1 m2 S _).mpr ⟨m, hm, p, hpS, z, hz, rfl⟩
  have hge : p1 m - p1 z ≥ 0 := hnonneg _ hd_mem
  by_cases hgt : p1 m - p1 z > 0
  · have hpm : (p1 m - p1 z, (p2 m - p2 z) * (b : Int) + (p3 m - p3 z) * (c : Int)) ∈ pairs := by
      refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hd_mem, ?_⟩, rfl⟩
      simp only [decide_eq_true_eq]; exact hgt
    have := hposM _ hpm
    dsimp only at this
    omega
  · have heq0 : p1 m - p1 z = 0 := by omega
    have hz0 := hzero _ hd_mem heq0
    dsimp only at hz0
    rw [heq0]; simp only [Int.zero_mul, Int.zero_add]; exact hz0

private theorem slice_lex_u3_eps (n m1 m2 : Vec3) (S : List (Nat × Nat))
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ S,
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hpos : ∀ d ∈ basisDiffs n m1 m2 S, ¬ (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 > 0) →
      d.1 * (a : Int) + d.2.1 * (b : Int) > 0) :
    Weighted n m1 m2 := by
  let D := basisDiffs n m1 m2 S
  let pairs : List (Int × Int) :=
    (D.filter (fun d => decide (¬ (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 > 0)))).map
      (fun d => (d.1 * (a : Int) + d.2.1 * (b : Int), d.2.2))
  have hpairs : ∀ q ∈ pairs, q.1 > 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    have := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at this
    exact hpos d (List.mem_filter.mp hd).1 this
  rcases exists_large_M_pos pairs hpairs with ⟨M, hM, hposM⟩
  refine weighted_of_u_on_basis n m1 m2 S hdom (M * a) (M * b) 1 (Nat.mul_pos hM ha) (Nat.mul_pos hM hb) ?_
  intro p hpS z hz m hm
  have hd_mem : (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) ∈ D :=
    (mem_basisDiffs n m1 m2 S _).mpr ⟨m, hm, p, hpS, z, hz, rfl⟩
  by_cases htriv : (p1 m - p1 z) = 0 ∧ (p2 m - p2 z) = 0 ∧ (p3 m - p3 z) > 0
  · rw [htriv.1, htriv.2.1]; simp only [Int.zero_mul, Int.zero_add]; change (p3 m - p3 z) * 1 > 0; omega
  · have hpm : ((p1 m - p1 z) * (a : Int) + (p2 m - p2 z) * (b : Int), p3 m - p3 z) ∈ pairs := by
      refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hd_mem, ?_⟩, rfl⟩
      simp only [decide_eq_true_eq]; exact htriv
    have := hposM _ hpm
    dsimp only at this
    simp only [Int.natCast_mul]
    change (p1 m - p1 z) * ((M : Int) * (a : Int)) + (p2 m - p2 z) * ((M : Int) * (b : Int)) + (p3 m - p3 z) * 1 > 0
    rw [Int.mul_one, mul_triple_M_l]
    exact this

private theorem slice_lex_u2_eps (n m1 m2 : Vec3) (S : List (Nat × Nat))
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ S,
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (a c : Nat) (ha : 0 < a)
    (hpos : ∀ d ∈ basisDiffs n m1 m2 S, ¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0) →
      d.1 * (a : Int) + d.2.2 * (c : Int) > 0) :
    Weighted n m1 m2 := by
  let D := basisDiffs n m1 m2 S
  let pairs : List (Int × Int) :=
    (D.filter (fun d => decide (¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0)))).map
      (fun d => (d.1 * (a : Int) + d.2.2 * (c : Int), d.2.1))
  have hpairs : ∀ q ∈ pairs, q.1 > 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    have := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at this
    exact hpos d (List.mem_filter.mp hd).1 this
  rcases exists_large_M_pos pairs hpairs with ⟨M, hM, hposM⟩
  refine weighted_of_u_on_basis n m1 m2 S hdom (M * a) 1 (M * c) (Nat.mul_pos hM ha) Nat.zero_lt_one ?_
  intro p hpS z hz m hm
  have hd_mem : (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) ∈ D :=
    (mem_basisDiffs n m1 m2 S _).mpr ⟨m, hm, p, hpS, z, hz, rfl⟩
  by_cases htriv : (p1 m - p1 z) = 0 ∧ (p3 m - p3 z) = 0 ∧ (p2 m - p2 z) > 0
  · rw [htriv.1, htriv.2.1]; simp only [Int.zero_mul, Int.add_zero, Int.zero_add]
    have hgt := htriv.2.2; change (p2 m - p2 z) * ((1 : Nat) : Int) > 0; omega
  · have hpm : ((p1 m - p1 z) * (a : Int) + (p3 m - p3 z) * (c : Int), p2 m - p2 z) ∈ pairs := by
      refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hd_mem, ?_⟩, rfl⟩
      simp only [decide_eq_true_eq]; exact fun ⟨h1, h2, h3⟩ => htriv ⟨h1, h2, h3⟩
    have := hposM _ hpm
    dsimp only at this
    simp only [Int.natCast_mul]
    change (p1 m - p1 z) * ((M : Int) * (a : Int)) + (p2 m - p2 z) * 1 + (p3 m - p3 z) * ((M : Int) * (c : Int)) > 0
    rw [Int.mul_one, mul_triple_M_m]
    exact this

private theorem slice_lex_u1_eps (n m1 m2 : Vec3) (S : List (Nat × Nat))
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ S,
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (b c : Nat) (hb : 0 < b)
    (hpos : ∀ d ∈ basisDiffs n m1 m2 S, ¬ (d.2.1 = 0 ∧ d.2.2 = 0 ∧ d.1 > 0) →
      d.2.1 * (b : Int) + d.2.2 * (c : Int) > 0) :
    Weighted n m1 m2 := by
  let D := basisDiffs n m1 m2 S
  let pairs : List (Int × Int) :=
    (D.filter (fun d => decide (¬ (d.2.1 = 0 ∧ d.2.2 = 0 ∧ d.1 > 0)))).map
      (fun d => (d.2.1 * (b : Int) + d.2.2 * (c : Int), d.1))
  have hpairs : ∀ q ∈ pairs, q.1 > 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    have := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at this
    exact hpos d (List.mem_filter.mp hd).1 this
  rcases exists_large_M_pos pairs hpairs with ⟨M, hM, hposM⟩
  refine weighted_of_u_on_basis n m1 m2 S hdom 1 (M * b) (M * c) Nat.zero_lt_one (Nat.mul_pos hM hb) ?_
  intro p hpS z hz m hm
  have hd_mem : (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) ∈ D :=
    (mem_basisDiffs n m1 m2 S _).mpr ⟨m, hm, p, hpS, z, hz, rfl⟩
  by_cases htriv : (p2 m - p2 z) = 0 ∧ (p3 m - p3 z) = 0 ∧ (p1 m - p1 z) > 0
  · rw [htriv.1, htriv.2.1]; simp only [Int.zero_mul, Int.add_zero]; change (p1 m - p1 z) * 1 > 0; omega
  · have hpm : ((p2 m - p2 z) * (b : Int) + (p3 m - p3 z) * (c : Int), p1 m - p1 z) ∈ pairs := by
      refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hd_mem, ?_⟩, rfl⟩
      simp only [decide_eq_true_eq]; exact fun ⟨h1, h2, h3⟩ => htriv ⟨h1, h2, h3⟩
    have := hposM _ hpm
    dsimp only at this
    simp only [Int.natCast_mul]
    change (p1 m - p1 z) * 1 + (p2 m - p2 z) * ((M : Int) * (b : Int)) + (p3 m - p3 z) * ((M : Int) * (c : Int)) > 0
    rw [Int.mul_one, mul_triple_M_r]
    exact this

private theorem slice_plane_d0 (n m1 m2 : Vec3) (S : List (Nat × Nat))
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ S,
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (d0 : Int × Int × Int) (hd0_3 : d0.2.2 = -1) (hd0_1 : 0 ≤ d0.1) (hd0_2 : 0 ≤ d0.2.1)
    (hd0_pos : d0.1 + d0.2.1 > 0)
    (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hpos : ∀ d ∈ basisDiffs n m1 m2 S, d ≠ d0 →
      (d.1 + d.2.2 * d0.1) * (a : Int) + (d.2.1 + d.2.2 * d0.2.1) * (b : Int) > 0) :
    Weighted n m1 m2 := by
  let D := basisDiffs n m1 m2 S
  let pairs : List (Int × Int) :=
    (D.filter (fun d => decide (d ≠ d0))).map
      (fun d => ((d.1 + d.2.2 * d0.1) * (a : Int) + (d.2.1 + d.2.2 * d0.2.1) * (b : Int), -d.2.2))
  have hpairs : ∀ q ∈ pairs, q.1 > 0 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    have := (List.mem_filter.mp hd).2
    simp only [decide_eq_true_eq] at this
    exact hpos d (List.mem_filter.mp hd).1 this
  rcases exists_large_M_pos pairs hpairs with ⟨M, hM, hposM⟩
  have hs_pos : d0.1 * (a : Int) + d0.2.1 * (b : Int) ≥ 1 := by
    have m1 : d0.1 * 1 ≤ d0.1 * (a : Int) := Int.mul_le_mul_of_nonneg_left (by omega) hd0_1
    have m2 : d0.2.1 * 1 ≤ d0.2.1 * (b : Int) := Int.mul_le_mul_of_nonneg_left (by omega) hd0_2
    omega
  let sN : Nat := (d0.1 * (a : Int) + d0.2.1 * (b : Int)).toNat
  have hsN_pos : 0 < sN := by omega
  have hsN_cast : (sN : Int) = d0.1 * (a : Int) + d0.2.1 * (b : Int) := by omega
  have hMs_pos : 1 ≤ M * sN := Nat.mul_pos hM hsN_pos
  refine weighted_of_u_on_basis n m1 m2 S hdom (M * a) (M * b) (M * sN - 1)
    (Nat.mul_pos hM ha) (Nat.mul_pos hM hb) ?_
  intro p hpS z hz m hm
  have hd_mem : (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) ∈ D :=
    (mem_basisDiffs n m1 m2 S _).mpr ⟨m, hm, p, hpS, z, hz, rfl⟩
  have hcast_u3 : ((M * sN - 1 : Nat) : Int) = (M : Int) * (d0.1 * (a : Int) + d0.2.1 * (b : Int)) - 1 := by
    rw [Int.ofNat_sub hMs_pos, Int.natCast_mul, hsN_cast]; rfl
  rw [Int.natCast_mul, Int.natCast_mul, hcast_u3]
  rw [mul_triple_plane (s := d0.1 * (a : Int) + d0.2.1 * (b : Int)) rfl]
  by_cases heq : (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) = d0
  · have h1 : p1 m - p1 z = d0.1 := congrArg Prod.fst heq
    have h2 : p2 m - p2 z = d0.2.1 := congrArg (fun q => q.2.1) heq
    have h3 : p3 m - p3 z = d0.2.2 := congrArg (fun q => q.2.2) heq
    rw [h1, h2, h3, hd0_3]
    have t1 : d0.1 + (-1 : Int) * d0.1 = 0 := by omega
    have t2 : d0.2.1 + (-1 : Int) * d0.2.1 = 0 := by omega
    rw [t1, t2]
    simp only [Int.zero_mul]
    omega
  · have hpm : (((p1 m - p1 z) + (p3 m - p3 z) * d0.1) * (a : Int) +
        ((p2 m - p2 z) + (p3 m - p3 z) * d0.2.1) * (b : Int), -(p3 m - p3 z)) ∈ pairs := by
      refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hd_mem, ?_⟩, rfl⟩
      simp only [decide_eq_true_eq]; exact heq
    exact hposM _ hpm

private theorem neg_of_cross_nonneg {p1 p2 q1 q2 : Int}
    (hq1 : 0 < q1) (hp2 : 0 < p2) (hq2 : q2 < 0)
    (h : (-p1) * (-q2) ≥ q1 * p2) : p1 < 0 := by
  apply Classical.byContradiction
  intro hnp
  have hm1 : (-p1) * (-q2) ≤ 0 * (-q2) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hm2 : 1 * p2 ≤ q1 * p2 :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

private theorem lin_mul_sum_le_zero {a b x y : Int} (ha : 0 < a) (hb : 0 < b)
    (h : x * b + y * a ≤ 0) :
    (x ≥ 0 → y ≤ 0) ∧ (x > 0 → y < 0) ∧ (y ≥ 0 → x ≤ 0) ∧ (y > 0 → x < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hx
    apply Classical.byContradiction; intro hny
    have h1 : 0 * b ≤ x * b := Int.mul_le_mul_of_nonneg_right hx (by omega)
    have h2 : 1 * a ≤ y * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · intro hx
    apply Classical.byContradiction; intro hny
    have h1 : 1 * b ≤ x * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : 0 * a ≤ y * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · intro hy
    apply Classical.byContradiction; intro hnx
    have h1 : 1 * b ≤ x * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : 0 * a ≤ y * a := Int.mul_le_mul_of_nonneg_right hy (by omega)
    omega
  · intro hy
    apply Classical.byContradiction; intro hnx
    have h1 : 0 * b ≤ x * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : 1 * a ≤ y * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private theorem lin_mul_sum_lt_zero {a b x y : Int} (ha : 0 < a) (hb : 0 < b)
    (h : x * b + y * a < 0) : x < 0 ∨ y < 0 := by
  apply Classical.byContradiction
  intro hno
  have h1 : 0 * b ≤ x * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h2 : 0 * a ≤ y * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

private theorem lin_mul_ge_a_le_zero {a b x y : Int} (ha : 0 < a) (hb : 0 < b)
    (h : x * b + y * a ≤ 0) :
    (x ≥ a → y ≤ -b) ∧ (x > a → y < -b) := by
  constructor
  · intro hx
    apply Classical.byContradiction; intro hny
    have h1 : a * b ≤ x * b := Int.mul_le_mul_of_nonneg_right hx (by omega)
    have h2 : (-b + 1) * a ≤ y * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hexp : (-b + 1) * a = -(b * a) + a := by rw [Int.add_mul, Int.neg_mul, Int.one_mul]
    rw [hexp] at h2
    rw [Int.mul_comm a b] at h1
    omega
  · intro hx
    apply Classical.byContradiction; intro hny
    have h1 : (a + 1) * b ≤ x * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (-b) * a ≤ y * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hexp1 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
    have hexp2 : (-b) * a = -(a * b) := by rw [Int.neg_mul, Int.mul_comm b a]
    omega

private theorem lin_mul_ge_1_ge_1mb {a b x y : Int} (ha : 0 < a) (hb : 0 < b)
    (h : x * b + y * a ≤ 0) (hx : x ≥ 1) (hy : y ≥ 1 - b) : a ≥ 2 ∧ b ≥ 2 := by
  constructor
  · apply Classical.byContradiction; intro hna
    have ha1 : a = 1 := by omega
    rw [ha1, Int.mul_one] at h
    have h1 : 1 * b ≤ x * b := Int.mul_le_mul_of_nonneg_right hx (by omega)
    omega
  · apply Classical.byContradiction; intro hnb
    have hb1 : b = 1 := by omega
    rw [hb1, Int.mul_one] at h
    have h2 : 0 * a ≤ y * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private theorem mem_basisMap {α : Type} (n m1 m2 : Vec3) (f : Vec3 → α)
    (S : List (Nat × Nat)) (q : α) :
    q ∈ S.filterMap (fun ij => (candYij n m1 m2 ij.1 ij.2).map f) ↔
      ∃ ij ∈ S, ∃ z, candYij n m1 m2 ij.1 ij.2 = some z ∧ f z = q := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨ij, hij, hmap⟩
    cases hopt : candYij n m1 m2 ij.1 ij.2 with
    | none => simp [hopt] at hmap
    | some z => simp [hopt] at hmap; exact ⟨ij, hij, z, hopt, hmap⟩
  · rintro ⟨ij, hij, z, hz, rfl⟩
    exact ⟨ij, hij, by simp [hz]⟩

private theorem candYij_exists_of_le (n m1 m2 : Vec3) (i j : Nat)
    (h1 : (candBound n m1 m2 i j).1 ≥ 0)
    (h2 : (candBound n m1 m2 i j).2.1 ≥ 0)
    (h3 : (candBound n m1 m2 i j).2.2 ≥ 0) :
    ∃ z, candYij n m1 m2 i j = some z := by
  have hne : candYij n m1 m2 i j ≠ none := by
    intro hnone
    exact (maxVecUnder_none_iff n _ _ _).mp hnone
      ⟨⟨0, 0, 0⟩, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
        by simp [p1]; exact h1, by simp [p2]; exact h2, by simp [p3]; exact h3⟩
  cases hopt : candYij n m1 m2 i j with
  | none => exact absurd hopt hne
  | some z => exact ⟨z, rfl⟩

private theorem eval_candY01 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp1_lt : p1 m2 < p1 m1) (hp2_gt : p2 m2 > p2 m1) :
    ∃ z, candYij n m1 m2 0 1 = some z ∧
      p1 z = p1 m1 - 1 ∧ p2 z = p2 m2 - 1 ∧ p3 z = p2 m2 - 1 + n.c3 := by
  have hb1 : (candBound n m1 m2 0 1).1 ≥ 0 := by
    simp only [candBound, upperBound3, p1] at *; omega
  have hb2 : (candBound n m1 m2 0 1).2.1 ≥ 0 := by
    simp only [candBound, upperBound3, p2, p1] at *; omega
  have hb3 : (candBound n m1 m2 0 1).2.2 ≥ 0 := by
    simp only [candBound, upperBound3, p2] at *; omega
  rcases candYij_exists_of_le n m1 m2 0 1 hb1 hb2 hb3 with ⟨z, hz⟩
  have hev := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hev
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  simp only [p1, p2, p3] at *
  refine ⟨z, hz, by omega, by omega, by omega⟩

private theorem eval_candY00 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp1_lt : p1 m2 < p1 m1) (z : Vec3) (hz : candYij n m1 m2 0 0 = some z) :
    p1 z = p1 m2 - 1 ∧ p2 z = p1 m2 - 1 + n.c2 ∧ p3 z = p1 m2 - 1 + n.c2 + n.c3 := by
  have hev := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hev
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  simp only [p1, p2, p3] at *
  exact ⟨by omega, by omega, by omega⟩

private theorem eval_candY11 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp1_lt : p1 m2 < p1 m1) (hp2_gt : p2 m2 > p2 m1) :
    ∃ z, candYij n m1 m2 1 1 = some z ∧
      p1 z = min (n.c1 : Int) (p2 m1 - 1) ∧ p2 z = p2 m1 - 1 ∧ p3 z = p2 m1 - 1 + n.c3 := by
  have hb1 : (candBound n m1 m2 1 1).1 ≥ 0 := by
    simp only [candBound, upperBound3, p2, p1] at *; omega
  have hb2 : (candBound n m1 m2 1 1).2.1 ≥ 0 := by
    simp only [candBound, upperBound3, p2, p1] at *; omega
  have hb3 : (candBound n m1 m2 1 1).2.2 ≥ 0 := by
    simp only [candBound, upperBound3, p2] at *; omega
  rcases candYij_exists_of_le n m1 m2 1 1 hb1 hb2 hb3 with ⟨z, hz⟩
  have hev := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hev
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  simp only [p1, p2, p3] at *
  refine ⟨z, hz, by omega, by omega, by omega⟩

private theorem eval_candY22 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hq_pos : min (p3 m1) (p3 m2) ≥ 1) :
    ∃ z, candYij n m1 m2 2 2 = some z ∧
      p1 z = min (n.c1 : Int) (min (p3 m1 - 1) (p3 m2 - 1)) ∧
      p2 z = min ((n.c1 : Int) + n.c2) (min (p3 m1 - 1) (p3 m2 - 1)) ∧
      p3 z = min (p3 m1 - 1) (p3 m2 - 1) := by
  have hb1 : (candBound n m1 m2 2 2).1 ≥ 0 := by
    simp only [candBound, upperBound3] at *; omega
  have hb2 : (candBound n m1 m2 2 2).2.1 ≥ 0 := by
    simp only [candBound, upperBound3] at *; omega
  have hb3 : (candBound n m1 m2 2 2).2.2 ≥ 0 := by
    simp only [candBound, upperBound3] at *; omega
  rcases candYij_exists_of_le n m1 m2 2 2 hb1 hb2 hb3 with ⟨z, hz⟩
  have hev := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hev
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  simp only [p1, p2, p3] at *
  refine ⟨z, hz, by omega, by omega, by omega⟩

private theorem eval_candY21 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp1_lt : p1 m2 < p1 m1) (hp2_gt : p2 m2 > p2 m1) :
    ∃ z, candYij n m1 m2 2 1 = some z ∧
      p1 z = min (n.c1 : Int) (min (p2 m2 - 1) (p3 m1 - 1)) ∧
      p2 z = min (p2 m2 - 1) (p3 m1 - 1) ∧
      p3 z = min (p2 m2 - 1 + n.c3) (p3 m1 - 1) := by
  have hb1 : (candBound n m1 m2 2 1).1 ≥ 0 := by
    simp only [candBound, upperBound3, p1, p2, p3] at *; omega
  have hb2 : (candBound n m1 m2 2 1).2.1 ≥ 0 := by
    simp only [candBound, upperBound3, p1, p2, p3] at *; omega
  have hb3 : (candBound n m1 m2 2 1).2.2 ≥ 0 := by
    simp only [candBound, upperBound3, p1, p2, p3] at *; omega
  rcases candYij_exists_of_le n m1 m2 2 1 hb1 hb2 hb3 with ⟨z, hz⟩
  have hev := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hev
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  simp only [p1, p2, p3] at *
  refine ⟨z, hz, by omega, by omega, by omega⟩

private theorem case2b_dot_eq {x1 x2 x3 a b t u3 : Int} :
    x1 * (b * t) + x2 * (a * t) + x3 * u3 = (x1 * b + x2 * a) * t + x3 * u3 := by
  have t1 : x1 * (b * t) = (x1 * b) * t := by rw [Int.mul_assoc]
  have t2 : x2 * (a * t) = (x2 * a) * t := by rw [Int.mul_assoc]
  rw [t1, t2, ← Int.add_mul]

private theorem case2b_dot_eq_m2 {x1 x2 x3 a b t u3 : Int} :
    (x1 - a) * (b * t) + (x2 + b) * (a * t) + x3 * u3 = (x1 * b + x2 * a) * t + x3 * u3 := by
  have t1 : (x1 - a) * b + (x2 + b) * a = x1 * b + x2 * a := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_comm a b]; omega
  rw [case2b_dot_eq, t1]

theorem case2b_weighted (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2) (hNo : No2PsumObs n m1 m2)
    (hdp2 : p2 m2 > p2 m1) (hdp3 : p3 m2 = p3 m1) : Weighted n m1 m2 := by
  have hp1_lt : p1 m2 < p1 m1 := by
    rcases hv.2.2.2.2.2.2.2 with h | h <;> simp only [p1N, p2N, p1, p2] at * <;> omega
  let a : Int := p1 m1 - p1 m2
  let b : Int := p2 m2 - p2 m1
  have ha : 0 < a := by simp only [a]; omega
  have hb : 0 < b := by simp only [b]; omega
  let aN : Nat := a.toNat
  let bN : Nat := b.toNat
  have haN_cast : (aN : Int) = a := by omega
  have hbN_cast : (bN : Int) = b := by omega
  have haN_pos : 0 < aN := by omega
  have hbN_pos : 0 < bN := by omega
  let S2b : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 1)]
  let f2b : Vec3 → Int × Int := fun z => ((p1 m1 - p1 z) * b + (p2 m1 - p2 z) * a, p3 m1 - p3 z)
  let L := S2b.filterMap (fun ij => (candYij n m1 m2 ij.1 ij.2).map f2b)
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  have hm1_p : p1 m1 ≤ n.c1 ∧ p2 m1 - p1 m1 ≤ n.c2 ∧ p3 m1 - p2 m1 ≤ n.c3 ∧
      p1 m1 ≤ p2 m1 ∧ p2 m1 ≤ p3 m1 ∧ p2 m1 ≤ (n.c1 : Int) + n.c2 := by
    simp only [p1, p2, p3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hm2_p : p1 m2 ≤ n.c1 ∧ p2 m2 - p1 m2 ≤ n.c2 ∧ p3 m2 - p2 m2 ≤ n.c3 ∧
      p1 m2 ≤ p2 m2 ∧ p2 m2 ≤ p3 m2 ∧ p2 m2 ≤ (n.c1 : Int) + n.c2 := by
    simp only [p1, p2, p3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases eval_candY01 n m1 m2 hv hp1_lt hdp2 with ⟨y01, hy01, hp01_1, hp01_2, hp01_3⟩
  have hy01_mem : y01 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 1 (by simp) (by simp) y01 hy01
  rcases eval_candY22 n m1 m2 hv (by simp only [p3, p1] at hp1_lt hdp3 ⊢; omega) with
    ⟨y22, hy22, hp22_1_raw, hp22_2_raw, hp22_3_raw⟩
  have hp22_1 : p1 y22 = min (n.c1 : Int) (p3 m1 - 1) := by rw [hp22_1_raw]; omega
  have hp22_2 : p2 y22 = min ((n.c1 : Int) + n.c2) (p3 m1 - 1) := by rw [hp22_2_raw]; omega
  have hp22_3 : p3 y22 = p3 m1 - 1 := by rw [hp22_3_raw]; omega
  clear hp22_1_raw hp22_2_raw hp22_3_raw
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  rcases eval_candY11 n m1 m2 hv hp1_lt hdp2 with ⟨y11, hy11, hp11_1, hp11_2, hp11_3⟩
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  rcases feas_2d_pos_nonneg_or_obs L with ⟨t, u3, ht, hpos⟩ | ⟨q, hq_mem, hq1, hq2⟩ |
      ⟨q1, hq1_mem, q2, hq2_mem, hq1_le, hq1_pos, hq2_pos, hq2_neg, hcross⟩
  · refine weighted_of_u_on_basis n m1 m2 S2b (basis_case2b_dom n m1 m2 hv hdp2 hdp3)
      (bN * t) (aN * t) u3 (Nat.mul_pos hbN_pos ht) (Nat.mul_pos haN_pos ht) ?_
    intro ij hij z hz m hm
    have hfm : f2b z ∈ L := (mem_basisMap n m1 m2 f2b S2b _).mpr ⟨ij, hij, z, hz, rfl⟩
    have hp := hpos (f2b z) hfm
    dsimp only [f2b] at hp
    simp only [Int.natCast_mul, hbN_cast, haN_cast]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm1 | hm2
    · rw [hm1, case2b_dot_eq]; exact hp
    · have h1m : p1 m2 - p1 z = (p1 m1 - p1 z) - a := by simp only [a]; omega
      have h2m : p2 m2 - p2 z = (p2 m1 - p2 z) + b := by simp only [b]; omega
      have h3m : p3 m2 - p3 z = p3 m1 - p3 z := by omega
      rw [hm2, h1m, h2m, h3m, case2b_dot_eq_m2]; exact hp
  · rcases (mem_basisMap n m1 m2 f2b S2b q).mp hq_mem with ⟨ij, hij, z, hz, rfl⟩
    dsimp only [f2b] at hq1 hq2
    simp only [S2b, List.mem_cons, List.not_mem_nil, or_false] at hij
    rcases hij with rfl | rfl | rfl | rfl
    · have ⟨hz1, hz2, hz3⟩ := eval_candY00 n m1 m2 hv hp1_lt z hz
      have hz_mem : z ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) z hz
      have h2b := (lin_mul_ge_a_le_zero ha hb hq1).2 (by dsimp only [a]; omega)
      have hb_eq : b = p2 m2 - p2 m1 := rfl
      exfalso
      apply no2Psum_elim n m1 m2 m2 m2 z y22 hNo (by simp) (by simp) hz_mem hy22_mem
      · omega
      · omega
      · omega
    · rw [hy11] at hz; injection hz with hzeq; subst hzeq
      have hlin := (lin_mul_sum_le_zero ha hb hq1).2.2.2 (by omega : p2 m1 - p2 y11 > 0)
      exfalso
      apply no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
      · omega
      · omega
      · omega
    · rw [hy22] at hz; injection hz with hzeq; subst hzeq
      omega
    · rw [hy01] at hz; injection hz with hzeq; subst hzeq
      have hlin := lin_mul_ge_1_ge_1mb ha hb hq1 (by omega) (by dsimp only [b]; omega)
      exfalso
      apply no2Psum_elim n m1 m2 m1 m2 y01 y01 hNo (by simp) (by simp) hy01_mem hy01_mem
      · dsimp only [a] at hlin; omega
      · dsimp only [b] at hlin; omega
      · omega
  · have hq1_lt : q1.1 < 0 := neg_of_cross_nonneg hq2_pos hq1_pos hq2_neg hcross
    rcases (mem_basisMap n m1 m2 f2b S2b q1).mp hq1_mem with ⟨ij1, hij1, z1, hz1, rfl⟩
    rcases (mem_basisMap n m1 m2 f2b S2b q2).mp hq2_mem with ⟨ij2, hij2, z2, hz2, rfl⟩
    dsimp only [f2b] at hq1_lt hq1_pos hq2_pos hq2_neg
    simp only [S2b, List.mem_cons, List.not_mem_nil, or_false] at hij1 hij2
    have hq1_le0 : (p1 m1 - p1 z1) * b + (p2 m1 - p2 z1) * a ≤ 0 := Int.le_of_lt hq1_lt
    clear hq1_mem hq2_mem L S2b f2b hcross hq1_le hq2_pos aN bN haN_cast hbN_cast haN_pos hbN_pos
    exfalso
    rcases hij1 with rfl | rfl | rfl | rfl
    · have ⟨hz1a, hz1b, hz1c⟩ := eval_candY00 n m1 m2 hv hp1_lt z1 hz1
      have h2b := (lin_mul_ge_a_le_zero ha hb hq1_le0).2 (by dsimp only [a]; omega)
      dsimp only [b] at h2b
      omega
    · rw [hy11] at hz1; injection hz1 with hzeq1; subst hzeq1
      have hlin1 := (lin_mul_sum_le_zero ha hb hq1_le0).2.2.2 (by omega : p2 m1 - p2 y11 > 0)
      rcases hij2 with rfl | rfl | rfl | rfl
      · have ⟨hz2a, hz2b, hz2c⟩ := eval_candY00 n m1 m2 hv hp1_lt z2 hz2
        have hz2_mem : z2 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) z2 hz2
        apply no2Psum_elim n m1 m2 m1 m2 z2 y22 hNo (by simp) (by simp) hz2_mem hy22_mem
        · omega
        · omega
        · omega
      · rw [hy11] at hz2; injection hz2 with hzeq2; subst hzeq2
        apply no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
        · omega
        · omega
        · omega
      · rw [hy22] at hz2; injection hz2 with hzeq2; subst hzeq2; omega
      · rw [hy01] at hz2; injection hz2 with hzeq2; subst hzeq2
        apply no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
        · omega
        · omega
        · omega
    · rw [hy22] at hz1; injection hz1 with hzeq1; subst hzeq1
      have h_d2_neg : p1 y22 ≤ p1 m1 → p2 y22 ≥ p2 m1 + 1 := fun h => by
        by_cases hgt : p1 m1 - p1 y22 > 0
        · have := (lin_mul_sum_le_zero ha hb hq1_le0).2.1 hgt; omega
        · have heq : p1 m1 - p1 y22 = 0 := by omega
          have := (lin_mul_sum_lt_zero ha hb hq1_lt).resolve_left (by omega)
          omega
      rcases hij2 with rfl | rfl | rfl | rfl
      · have ⟨hz2a, hz2b, hz2c⟩ := eval_candY00 n m1 m2 hv hp1_lt z2 hz2
        have hz2_mem : z2 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) z2 hz2
        by_cases hp01_3gt : p3 y01 ≥ p3 m1 + 1
        · by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
          · apply no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
            · omega
            · omega
            · omega
          · have h22_2 := h_d2_neg (by omega)
            apply no2Psum_elim n m1 m2 m1 m2 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
            · omega
            · omega
            · omega
        · by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
          · apply no2Psum_elim n m1 m2 m1 m2 z2 y22 hNo (by simp) (by simp) hz2_mem hy22_mem
            · omega
            · omega
            · omega
          · have h22_2 := h_d2_neg (by omega)
            apply no2Psum_elim n m1 m2 m2 m2 z2 y22 hNo (by simp) (by simp) hz2_mem hy22_mem
            · omega
            · omega
            · omega
      · rw [hy11] at hz2; injection hz2 with hzeq2; subst hzeq2
        by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
        · apply no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
          · omega
          · omega
          · omega
        · have h22_2 := h_d2_neg (by omega)
          apply no2Psum_elim n m1 m2 m1 m2 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
          · omega
          · omega
          · omega
      · rw [hy22] at hz2; injection hz2 with hzeq2; subst hzeq2; omega
      · rw [hy01] at hz2; injection hz2 with hzeq2; subst hzeq2
        by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
        · apply no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
          · omega
          · omega
          · omega
        · have h22_2 := h_d2_neg (by omega)
          apply no2Psum_elim n m1 m2 m1 m2 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
          · omega
          · omega
          · omega
    · rw [hy01] at hz1; injection hz1 with hzeq1; subst hzeq1
      have hlin := lin_mul_ge_1_ge_1mb ha hb hq1_le0 (by omega) (by dsimp only [b]; omega)
      dsimp only [b] at hlin
      omega

private theorem case2c_dot_eq {x1 x2 x3 a b c t s : Int} :
    x1 * (b * t) + x2 * (a * t + c * s) + x3 * (b * s) =
    (x1 * b + x2 * a) * t + (x3 * b + x2 * c) * s := by
  have h1 : x1 * (b * t) = (x1 * b) * t := by rw [Int.mul_assoc]
  have h2 : x2 * (a * t + c * s) = (x2 * a) * t + (x2 * c) * s := by
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  have h3 : x3 * (b * s) = (x3 * b) * s := by rw [Int.mul_assoc]
  have hr : (x1 * b) * t + ((x2 * a) * t + (x2 * c) * s) + (x3 * b) * s =
      ((x1 * b) * t + (x2 * a) * t) + ((x3 * b) * s + (x2 * c) * s) := by omega
  rw [h1, h2, h3, hr, ← Int.add_mul (x1 * b) (x2 * a) t, ← Int.add_mul (x3 * b) (x2 * c) s]

private theorem case2c_dot_eq_m2 {x1 x2 x3 a b c t s : Int} :
    (x1 - a) * (b * t) + (x2 + b) * (a * t + c * s) + (x3 - c) * (b * s) =
    (x1 * b + x2 * a) * t + (x3 * b + x2 * c) * s := by
  have t1 : (x1 - a) * b + (x2 + b) * a = x1 * b + x2 * a := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_comm a b]; omega
  have t2 : (x3 - c) * b + (x2 + b) * c = x3 * b + x2 * c := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_comm c b]; omega
  rw [case2c_dot_eq, t1, t2]

private theorem case2c_v1_shift {x1 y1 x2 y2 a b : Int} (hx : x2 = x1 - a) (hy : y2 = y1 + b) :
    x1 * b + y1 * a = x2 * b + y2 * a := by
  subst hx; subst hy
  rw [Int.sub_mul, Int.add_mul, Int.mul_comm a b]; omega

private theorem case2c_v2_shift {x1 y1 x2 y2 b c : Int} (hx : x2 = x1 - c) (hy : y2 = y1 + b) :
    x1 * b + y1 * c = x2 * b + y2 * c := by
  subst hx; subst hy
  rw [Int.sub_mul, Int.add_mul, Int.mul_comm c b]; omega

private theorem case2c_pair_00_p3_ge {b c p3m1 p3z p2m1 p2z n3 : Int}
    (hb : 0 < b) (hc : 0 < c) (hp3 : p3z - p2z = n3) (hm1c : p3m1 - p2m1 ≤ n3)
    (hlt : (p3m1 - p3z) * b + (p2m1 - p2z) * c < 0) : p3z ≥ p3m1 + 1 := by
  by_cases h2 : p2z < p2m1
  · have := (lin_mul_sum_lt_zero hc hb hlt).resolve_right (by omega); omega
  · have hge : p3z ≥ p3m1 := by omega
    apply Classical.byContradiction
    intro hne
    have heq : p3z = p3m1 := by omega
    rw [heq] at hlt
    have := (lin_mul_sum_lt_zero hc hb hlt).resolve_left (by omega)
    omega

private theorem case2c_pair_01_p3_lt_elim {b c p3m1 p3m2 p3z p2m1 p2m2 p2z n3 : Int}
    (hb : 0 < b) (_hc : 0 < c) (hb_eq : b = p2m2 - p2m1) (hc_eq : c = p3m1 - p3m2)
    (hm1c : p3m1 - p2m1 ≤ n3) (hp2z : p2z = p2m2 - 1) (hp3z : p3z = p2m2 - 1 + n3)
    (hlt : (p3m1 - p3z) * b + (p2m1 - p2z) * c < 0) : p3z ≥ p3m1 + 1 := by
  by_cases hb1 : b = 1
  · have h2m : (p3m2 - p3z) * 1 + 1 * c < 0 := by
      rw [case2c_v2_shift (x2 := p3m2 - p3z) (y2 := 1) (by omega) (by omega), hb1] at hlt
      exact hlt
    omega
  · omega

private theorem case2c_d2_neg_of_le {a b x1 x2 y1 y2 : Int} (ha : 0 < a) (hb : 0 < b)
    (hlt : (x1 - y1) * b + (x2 - y2) * a < 0) (hle : y1 ≤ x1) : y2 ≥ x2 + 1 := by
  by_cases hgt : x1 - y1 > 0
  · have := (lin_mul_sum_le_zero ha hb (Int.le_of_lt hlt)).2.1 hgt; omega
  · have heq : x1 - y1 = 0 := by omega
    rw [heq, Int.zero_mul, Int.zero_add] at hlt
    apply Classical.byContradiction
    intro hny
    have hmul : 0 * a ≤ (x2 - y2) * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private theorem case2c_obs_01_21 (n m1 m2 y01 y21 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01 : y01 ∈ candYmax n m1 m2) (hy21 : y21 ∈ candYmax n m1 m2)
    (h1 : 2 * p1 m1 ≤ p1 y01 + p1 y21) (h2 : 2 * p2 m1 ≤ p2 y01 + p2 y21)
    (h3 : 2 * p3 m1 ≤ p3 y01 + p3 y21) : False :=
  no2Psum_elim n m1 m2 m1 m1 y01 y21 hNo (by simp) (by simp) hy01 hy21
    (by omega) (by omega) (by omega)

private theorem case2c_obs_01_22 (n m1 m2 y01 y22 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01 : y01 ∈ candYmax n m1 m2) (hy22 : y22 ∈ candYmax n m1 m2)
    (h1 : p1 m1 + p1 m2 ≤ p1 y01 + p1 y22) (h2 : p2 m1 + p2 m2 ≤ p2 y01 + p2 y22)
    (h3 : p3 m1 + p3 m2 ≤ p3 y01 + p3 y22) : False :=
  no2Psum_elim n m1 m2 m1 m2 y01 y22 hNo (by simp) (by simp) hy01 hy22 h1 h2 h3

private theorem case2c_pair_11 (n m1 m2 y01 y11 y21 y22 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01_mem : y01 ∈ candYmax n m1 m2) (hy21_mem : y21 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m1 - p3 m2)
    (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int)) (hp11_1_le : p1 y11 ≤ p2 m1 - 1) (hp11_2 : p2 y11 = p2 m1 - 1)
    (hp21_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m2 - 1 → k ≤ p3 m1 - 1 → k ≤ p1 y21)
    (hp21_2_ge : p2 y21 ≥ p2 m1) (_hp21_2_le : p2 y21 ≤ p2 m2 - 1)
    (hp21_3_ge : p3 y21 ≥ p3 m2) (hp21_3_eq : p3 y01 ≥ p3 m1 + 1 → p3 y21 = p3 m1 - 1)
    (hm2_23 : p2 m2 ≤ p3 m2)
    (hp22_1_ge : p1 y22 ≥ p1 m1) (_hp22_2_le : p2 y22 ≤ p3 m2 - 1) (hp22_3 : p3 y22 = p3 m2 - 1)
    (hq1_lt : (p1 m1 - p1 y11) * b + (p2 m1 - p2 y11) * a < 0)
    (ij2 : Nat × Nat) (hij2 : ij2 ∈ ([(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)] : List (Nat × Nat)))
    (z2 : Vec3) (hq2_pos : (p1 m1 - p1 z2) * b + (p2 m1 - p2 z2) * a > 0)
    (hz2_00 : ij2 = (0, 0) → p1 z2 = p1 m2 - 1 ∧ p2 z2 = p1 m2 - 1 + n.c2 ∧ p3 z2 = p1 m2 - 1 + n.c2 + n.c3)
    (hz2_mem : z2 ∈ candYmax n m1 m2)
    (hz2_eq : ∀ y, ij2 ≠ (0, 0) → candYij n m1 m2 ij2.1 ij2.2 = some y → z2 = y)
    (h_11 : candYij n m1 m2 1 1 = some y11) (h_22 : candYij n m1 m2 2 2 = some y22)
    (h_01 : candYij n m1 m2 0 1 = some y01) (h_21 : candYij n m1 m2 2 1 = some y21)
    (hq2_neg : (p3 m1 - p3 z2) * b + (p2 m1 - p2 z2) * c < 0) : False := by
  have hlin1 := (lin_mul_sum_le_zero ha hb (Int.le_of_lt hq1_lt)).2.2.2 (by omega : p2 m1 - p2 y11 > 0)
  have hp21_1gt : p1 y21 ≥ p1 m1 + 1 := hp21_1_lb (p1 m1 + 1) (by omega) (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hij2
  rcases hij2 with rfl | rfl | rfl | rfl | rfl
  · have ⟨hz2a, hz2b, hz2c⟩ := hz2_00 rfl
    have hp3_00 := case2c_pair_00_p3_ge hb hc (by omega) hm1_3 hq2_neg
    by_cases hp01_gt : p3 y01 ≥ p3 m1 + 1
    · have hp21_3eq := hp21_3_eq hp01_gt
      exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem
        (by omega) (by omega) (by omega)
    · exact no2Psum_elim n m1 m2 m1 m2 z2 y21 hNo (by simp) (by simp) hz2_mem hy21_mem
        (by omega) (by omega) (by omega)
  · have heq := hz2_eq y11 (by simp) h_11
    rw [heq] at hq2_pos; omega
  · have heq := hz2_eq y22 (by simp) h_22
    rw [heq] at hq2_neg hq2_pos
    rw [case2c_v2_shift (x2 := p3 m2 - p3 y22) (y2 := p2 m2 - p2 y22)
      (by omega) (by omega)] at hq2_neg
    have h22_2 := (lin_mul_sum_lt_zero hc hb hq2_neg).resolve_left (by omega)
    have h1 : (p1 m1 - p1 y22) * b ≤ 0 * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (p2 m1 - p2 y22) * a ≤ (-1) * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · have heq := hz2_eq y01 (by simp) h_01
    rw [heq] at hq2_neg
    have hp3_01 := case2c_pair_01_p3_lt_elim hb hc hb_eq hc_eq hm1_3 hp01_2 hp01_3 hq2_neg
    have hp21_3eq := hp21_3_eq hp3_01
    exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem
      (by omega) (by omega) (by omega)
  · have heq := hz2_eq y21 (by simp) h_21
    rw [heq] at hq2_pos
    have h1 : (p1 m1 - p1 y21) * b ≤ (-1) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (p2 m1 - p2 y21) * a ≤ 0 * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private theorem case2c_pair_22 (n m1 m2 y01 y11 y21 y22 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01_mem : y01 ∈ candYmax n m1 m2) (hy21_mem : y21 ∈ candYmax n m1 m2)
    (hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m1 - p3 m2)
    (hm1_3 : p3 m1 - p2 m1 ≤ n.c3) (hm1_le12 : p1 m1 ≤ p2 m1) (hm1_le23 : p2 m1 ≤ p3 m1)
    (hm2_23 : p2 m2 ≤ p3 m2)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp21_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m2 - 1 → k ≤ p3 m1 - 1 → k ≤ p1 y21)
    (hp21_1_ge : p1 y21 ≥ p1 m1)
    (hp21_2_ge : p2 y21 ≥ p2 m1) (hp21_3_eq : p3 y01 ≥ p3 m1 + 1 → p3 y21 = p3 m1 - 1)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_1_ge : p1 y22 ≥ p1 m1)
    (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1) (hp22_2_le : p2 y22 ≤ p3 m2 - 1)
    (hp22_3 : p3 y22 = p3 m2 - 1)
    (hq1_lt : (p1 m1 - p1 y22) * b + (p2 m1 - p2 y22) * a < 0)
    (ij2 : Nat × Nat) (hij2 : ij2 ∈ ([(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)] : List (Nat × Nat)))
    (z2 : Vec3) (hq2_pos : (p1 m1 - p1 z2) * b + (p2 m1 - p2 z2) * a > 0)
    (hz2_00 : ij2 = (0, 0) → p1 z2 = p1 m2 - 1 ∧ p2 z2 = p1 m2 - 1 + n.c2 ∧ p3 z2 = p1 m2 - 1 + n.c2 + n.c3)
    (hz2_mem : z2 ∈ candYmax n m1 m2)
    (hz2_eq : ∀ y, ij2 ≠ (0, 0) → candYij n m1 m2 ij2.1 ij2.2 = some y → z2 = y)
    (h_11 : candYij n m1 m2 1 1 = some y11) (h_22 : candYij n m1 m2 2 2 = some y22)
    (h_01 : candYij n m1 m2 0 1 = some y01) (h_21 : candYij n m1 m2 2 1 = some y21)
    (hq2_neg : (p3 m1 - p3 z2) * b + (p2 m1 - p2 z2) * c < 0) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hij2
  rcases hij2 with rfl | rfl | rfl | rfl | rfl
  · have ⟨hz2a, hz2b, hz2c⟩ := hz2_00 rfl
    have hp3_00 := case2c_pair_00_p3_ge hb hc (by omega) hm1_3 hq2_neg
    by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
    · by_cases hp01_gt : p3 y01 ≥ p3 m1 + 1
      · by_cases hp22_2gt : p2 y22 ≥ p2 m1 + 1
        · exact case2c_obs_01_22 n m1 m2 y01 y22 hNo hy01_mem hy22_mem
            (by omega) (by omega) (by omega)
        · have hp21_1gt : p1 y21 ≥ p1 m1 + 1 := hp21_1_lb (p1 m1 + 1) (by omega) (by omega) (by omega)
          have hp21_3eq := hp21_3_eq hp01_gt
          exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem
            (by omega) (by omega) (by omega)
      · exact no2Psum_elim n m1 m2 m1 m2 z2 y22 hNo (by simp) (by simp) hz2_mem hy22_mem
          (by omega) (by omega) (by omega)
    · have h22_2 := case2c_d2_neg_of_le ha hb hq1_lt (by omega)
      by_cases hp01_gt : p3 y01 ≥ p3 m1 + 1
      · exact case2c_obs_01_22 n m1 m2 y01 y22 hNo hy01_mem hy22_mem
          (by omega) (by omega) (by omega)
      · exact no2Psum_elim n m1 m2 m2 m2 z2 y22 hNo (by simp) (by simp) hz2_mem hy22_mem
          (by omega) (by omega) (by omega)
  · have heq := hz2_eq y11 (by simp) h_11
    rw [heq] at hq2_neg
    have hlin2 := (lin_mul_sum_lt_zero hc hb hq2_neg).resolve_right (by omega : ¬ p2 m1 - p2 y11 < 0)
    by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
    · by_cases hp22_2gt : p2 y22 ≥ p2 m1 + 1
      · exact case2c_obs_01_22 n m1 m2 y01 y22 hNo hy01_mem hy22_mem
          (by omega) (by omega) (by omega)
      · have hp21_1gt : p1 y21 ≥ p1 m1 + 1 := hp21_1_lb (p1 m1 + 1) (by omega) (by omega) (by omega)
        have hp21_3eq := hp21_3_eq (by omega)
        exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem
          (by omega) (by omega) (by omega)
    · have h22_2 := case2c_d2_neg_of_le ha hb hq1_lt (by omega)
      exact case2c_obs_01_22 n m1 m2 y01 y22 hNo hy01_mem hy22_mem
        (by omega) (by omega) (by omega)
  · have heq := hz2_eq y22 (by simp) h_22
    rw [heq] at hq2_pos; omega
  · have heq := hz2_eq y01 (by simp) h_01
    rw [heq] at hq2_neg
    have hp3_01 := case2c_pair_01_p3_lt_elim hb hc hb_eq hc_eq hm1_3 hp01_2 hp01_3 hq2_neg
    by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
    · by_cases hp22_2gt : p2 y22 ≥ p2 m1 + 1
      · exact case2c_obs_01_22 n m1 m2 y01 y22 hNo hy01_mem hy22_mem
          (by omega) (by omega) (by omega)
      · have hp21_1gt : p1 y21 ≥ p1 m1 + 1 := hp21_1_lb (p1 m1 + 1) (by omega) (by omega) (by omega)
        have hp21_3eq := hp21_3_eq hp3_01
        exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem
          (by omega) (by omega) (by omega)
    · have h22_2 := case2c_d2_neg_of_le ha hb hq1_lt (by omega)
      exact case2c_obs_01_22 n m1 m2 y01 y22 hNo hy01_mem hy22_mem
        (by omega) (by omega) (by omega)
  · have heq := hz2_eq y21 (by simp) h_21
    rw [heq] at hq2_pos
    have h1 : (p1 m1 - p1 y21) * b ≤ 0 * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (p2 m1 - p2 y21) * a ≤ 0 * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

private theorem case2c_pair_21 (n m1 m2 y01 y11 y21 y22 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01_mem : y01 ∈ candYmax n m1 m2) (hy21_mem : y21 ∈ candYmax n m1 m2)
    (_hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m1 - p3 m2)
    (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp21_1_ge : p1 y21 ≥ p1 m1)
    (hp21_2_ge : p2 y21 ≥ p2 m1) (hp21_2_le : p2 y21 ≤ p2 m2 - 1)
    (hp21_3_ge : p3 y21 ≥ p3 m2) (hp21_3_eq : p3 y01 ≥ p3 m1 + 1 → p3 y21 = p3 m1 - 1)
    (hp22_1_ge : p1 y22 ≥ p1 m1) (_hp22_2_le : p2 y22 ≤ p3 m2 - 1) (hp22_3 : p3 y22 = p3 m2 - 1)
    (hq1_lt : (p1 m1 - p1 y21) * b + (p2 m1 - p2 y21) * a < 0)
    (ij2 : Nat × Nat) (hij2 : ij2 ∈ ([(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)] : List (Nat × Nat)))
    (z2 : Vec3) (hq2_pos : (p1 m1 - p1 z2) * b + (p2 m1 - p2 z2) * a > 0)
    (hz2_00 : ij2 = (0, 0) → p1 z2 = p1 m2 - 1 ∧ p2 z2 = p1 m2 - 1 + n.c2 ∧ p3 z2 = p1 m2 - 1 + n.c2 + n.c3)
    (hz2_mem : z2 ∈ candYmax n m1 m2)
    (hz2_eq : ∀ y, ij2 ≠ (0, 0) → candYij n m1 m2 ij2.1 ij2.2 = some y → z2 = y)
    (h_11 : candYij n m1 m2 1 1 = some y11) (h_22 : candYij n m1 m2 2 2 = some y22)
    (h_01 : candYij n m1 m2 0 1 = some y01) (h_21 : candYij n m1 m2 2 1 = some y21)
    (hq2_neg : (p3 m1 - p3 z2) * b + (p2 m1 - p2 z2) * c < 0) : False := by
  have hq1' : (p1 m2 - p1 y21) * b + (p2 m2 - p2 y21) * a ≤ 0 := by
    rw [← case2c_v1_shift (x1 := p1 m1 - p1 y21) (y1 := p2 m1 - p2 y21) (by omega) (by omega)]
    exact Int.le_of_lt hq1_lt
  have h21_1 := (lin_mul_sum_le_zero ha hb hq1').2.2.2 (by omega : p2 m2 - p2 y21 > 0)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hij2
  rcases hij2 with rfl | rfl | rfl | rfl | rfl
  · have ⟨hz2a, hz2b, hz2c⟩ := hz2_00 rfl
    have hp3_00 := case2c_pair_00_p3_ge hb hc (by omega) hm1_3 hq2_neg
    by_cases hp01_gt : p3 y01 ≥ p3 m1 + 1
    · have hp21_3eq := hp21_3_eq hp01_gt
      by_cases hp21_1gt : p1 y21 ≥ p1 m1 + 1
      · exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem (by omega) (by omega) (by omega)
      · have h21_d2 := case2c_d2_neg_of_le ha hb hq1_lt (by omega)
        exact no2Psum_elim n m1 m2 m1 m2 y01 y21 hNo (by simp) (by simp) hy01_mem hy21_mem
          (by omega) (by omega) (by omega)
    · have hp21_1gt : p1 y21 ≥ p1 m1 + 1 := Classical.byContradiction fun hle => by
        have := case2c_d2_neg_of_le ha hb hq1_lt (by omega); omega
      exact no2Psum_elim n m1 m2 m1 m2 z2 y21 hNo (by simp) (by simp) hz2_mem hy21_mem
        (by omega) (by omega) (by omega)
  · have heq := hz2_eq y11 (by simp) h_11
    rw [heq] at hq2_neg
    have hlin2 := (lin_mul_sum_lt_zero hc hb hq2_neg).resolve_right (by omega : ¬ p2 m1 - p2 y11 < 0)
    have hp21_3eq := hp21_3_eq (by omega)
    by_cases hp21_1gt : p1 y21 ≥ p1 m1 + 1
    · exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem (by omega) (by omega) (by omega)
    · have h21_d2 := case2c_d2_neg_of_le ha hb hq1_lt (by omega)
      exact no2Psum_elim n m1 m2 m1 m2 y01 y21 hNo (by simp) (by simp) hy01_mem hy21_mem
        (by omega) (by omega) (by omega)
  · have heq := hz2_eq y22 (by simp) h_22
    rw [heq] at hq2_neg hq2_pos
    rw [case2c_v2_shift (x2 := p3 m2 - p3 y22) (y2 := p2 m2 - p2 y22)
      (by omega) (by omega)] at hq2_neg
    have h22_2 := (lin_mul_sum_lt_zero hc hb hq2_neg).resolve_left (by omega)
    have h1 : (p1 m1 - p1 y22) * b ≤ 0 * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (p2 m1 - p2 y22) * a ≤ (-1) * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · have heq := hz2_eq y01 (by simp) h_01
    rw [heq] at hq2_neg
    have hp3_01 := case2c_pair_01_p3_lt_elim hb hc hb_eq hc_eq hm1_3 hp01_2 hp01_3 hq2_neg
    have hp21_3eq := hp21_3_eq hp3_01
    by_cases hp21_1le : p1 y21 ≤ p1 m1
    · have h21_d2 := case2c_d2_neg_of_le ha hb hq1_lt hp21_1le
      exact no2Psum_elim n m1 m2 m1 m2 y01 y21 hNo (by simp) (by simp) hy01_mem hy21_mem
        (by omega) (by omega) (by omega)
    · exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem (by omega) (by omega) (by omega)
  · have heq := hz2_eq y21 (by simp) h_21
    rw [heq] at hq2_pos; omega

theorem case2c_weighted (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2) (hNo : No2PsumObs n m1 m2)
    (hdp2 : p2 m2 > p2 m1) (hdp3 : p3 m2 < p3 m1) : Weighted n m1 m2 := by
  have hp1_lt : p1 m2 < p1 m1 := by
    rcases hv.2.2.2.2.2.2.2 with h | h <;> simp only [p1N, p2N, p1, p2] at * <;> omega
  let a : Int := p1 m1 - p1 m2
  let b : Int := p2 m2 - p2 m1
  let c : Int := p3 m1 - p3 m2
  have ha : 0 < a := by simp only [a]; omega
  have hb : 0 < b := by simp only [b]; omega
  have hc : 0 < c := by simp only [c]; omega
  let aN : Nat := a.toNat
  let bN : Nat := b.toNat
  let cN : Nat := c.toNat
  have haN_cast : (aN : Int) = a := by omega
  have hbN_cast : (bN : Int) = b := by omega
  have hcN_cast : (cN : Int) = c := by omega
  have haN_pos : 0 < aN := by omega
  have hbN_pos : 0 < bN := by omega
  let S2c : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)]
  let f2c : Vec3 → Int × Int := fun z =>
    ((p1 m1 - p1 z) * b + (p2 m1 - p2 z) * a, (p3 m1 - p3 z) * b + (p2 m1 - p2 z) * c)
  let L := S2c.filterMap (fun ij => (candYij n m1 m2 ij.1 ij.2).map f2c)
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  have hm1_p : p1 m1 ≤ n.c1 ∧ p2 m1 - p1 m1 ≤ n.c2 ∧ p3 m1 - p2 m1 ≤ n.c3 ∧
      p1 m1 ≤ p2 m1 ∧ p2 m1 ≤ p3 m1 ∧ p2 m1 ≤ (n.c1 : Int) + n.c2 := by
    simp only [p1, p2, p3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hm2_p : p1 m2 ≤ n.c1 ∧ p2 m2 - p1 m2 ≤ n.c2 ∧ p3 m2 - p2 m2 ≤ n.c3 ∧
      p1 m2 ≤ p2 m2 ∧ p2 m2 ≤ p3 m2 ∧ p2 m2 ≤ (n.c1 : Int) + n.c2 := by
    simp only [p1, p2, p3]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases eval_candY01 n m1 m2 hv hp1_lt hdp2 with ⟨y01, hy01, hp01_1, hp01_2, hp01_3⟩
  have hy01_mem : y01 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 1 (by simp) (by simp) y01 hy01
  rcases eval_candY22 n m1 m2 hv (by simp only [p3, p2, p1] at hp1_lt hdp2 ⊢; omega) with
    ⟨y22, hy22, hp22_1_raw, hp22_2_raw, hp22_3_raw⟩
  have hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int) := by rw [hp22_1_raw]; omega
  have hp22_1_le : p1 y22 ≤ p3 m2 - 1 := by rw [hp22_1_raw]; omega
  have hp22_1_ge : p1 y22 ≥ p1 m1 := by rw [hp22_1_raw]; omega
  have hp22_12 : p1 y22 ≤ p2 y22 := by simp only [p1, p2]; omega
  have hp22_2_ge : p2 y22 ≥ p2 m1 := by rw [hp22_2_raw]; omega
  have hp22_2_ge_m2m1 : p2 y22 ≥ p2 m2 - 1 := by rw [hp22_2_raw]; omega
  have hp22_2_le : p2 y22 ≤ p3 m2 - 1 := by rw [hp22_2_raw]; omega
  have hp22_3 : p3 y22 = p3 m2 - 1 := by rw [hp22_3_raw]; omega
  clear hp22_1_raw hp22_2_raw hp22_3_raw
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  rcases eval_candY11 n m1 m2 hv hp1_lt hdp2 with ⟨y11, hy11, hp11_1_raw, hp11_2, hp11_3⟩
  have hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int) := by rw [hp11_1_raw]; omega
  have hp11_1_le : p1 y11 ≤ p2 m1 - 1 := by rw [hp11_1_raw]; omega
  clear hp11_1_raw
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  rcases eval_candY21 n m1 m2 hv hp1_lt hdp2 with ⟨y21, hy21, hp21_1_raw, hp21_2_raw, hp21_3_raw⟩
  have hp21_1_ge : p1 y21 ≥ p1 m1 := by rw [hp21_1_raw]; omega
  have hp21_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m2 - 1 → k ≤ p3 m1 - 1 → k ≤ p1 y21 :=
    fun k h1 h2 h3 => by rw [hp21_1_raw]; omega
  have hp21_2_ge : p2 y21 ≥ p2 m1 := by rw [hp21_2_raw]; omega
  have hp21_2_le : p2 y21 ≤ p2 m2 - 1 := by rw [hp21_2_raw]; omega
  have hp21_3_ge : p3 y21 ≥ p3 m2 := by rw [hp21_3_raw]; omega
  have hp21_3_le : p3 y21 ≤ p3 m1 - 1 := by rw [hp21_3_raw]; omega
  have hp21_3_eq : p3 y01 ≥ p3 m1 + 1 → p3 y21 = p3 m1 - 1 := fun h => by rw [hp21_3_raw]; omega
  clear hp21_1_raw hp21_2_raw hp21_3_raw
  have hy21_mem : y21 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 1 (by simp) (by simp) y21 hy21
  rcases feas_2d_pos_nonneg_or_obs L with ⟨t, s, ht, hpos⟩ | ⟨q, hq_mem, hq1, hq2⟩ |
      ⟨q1, hq1_mem, q2, hq2_mem, hq1_le, hq1_pos, hq2_pos, hq2_neg, hcross⟩
  · have hat_pos : 0 < aN * t := Nat.mul_pos haN_pos ht
    refine weighted_of_u_on_basis n m1 m2 S2c (basis_case2c_dom n m1 m2 hv hdp2 hdp3)
      (bN * t) (aN * t + cN * s) (bN * s) (Nat.mul_pos hbN_pos ht) (by omega) ?_
    intro ij hij z hz m hm
    have hfm : f2c z ∈ L := (mem_basisMap n m1 m2 f2c S2c _).mpr ⟨ij, hij, z, hz, rfl⟩
    have hp := hpos (f2c z) hfm
    dsimp only [f2c] at hp
    simp only [Int.natCast_add, Int.natCast_mul, hbN_cast, haN_cast, hcN_cast]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm1 | hm2
    · rw [hm1, case2c_dot_eq]; exact hp
    · have h1m : p1 m2 - p1 z = (p1 m1 - p1 z) - a := by simp only [a]; omega
      have h2m : p2 m2 - p2 z = (p2 m1 - p2 z) + b := by simp only [b]; omega
      have h3m : p3 m2 - p3 z = (p3 m1 - p3 z) - c := by simp only [c]; omega
      rw [hm2, h1m, h2m, h3m, case2c_dot_eq_m2]; exact hp
  · rcases (mem_basisMap n m1 m2 f2c S2c q).mp hq_mem with ⟨ij, hij, z, hz, rfl⟩
    dsimp only [f2c] at hq1 hq2
    simp only [S2c, List.mem_cons, List.not_mem_nil, or_false] at hij
    exfalso
    rcases hij with rfl | rfl | rfl | rfl | rfl
    · have ⟨hz1, hz2, hz3⟩ := eval_candY00 n m1 m2 hv hp1_lt z hz
      have hz_mem : z ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) z hz
      have h2b := (lin_mul_ge_a_le_zero ha hb hq1).2 (by dsimp only [a]; omega)
      dsimp only [b] at h2b
      apply no2Psum_elim n m1 m2 m2 m2 z y22 hNo (by simp) (by simp) hz_mem hy22_mem
      · omega
      · omega
      · omega
    · rw [hy11] at hz; injection hz with hzeq; subst hzeq
      have hlin1 := (lin_mul_sum_le_zero ha hb hq1).2.2.2 (by omega : p2 m1 - p2 y11 > 0)
      have hlin2 := (lin_mul_sum_le_zero hc hb hq2).2.2.2 (by omega : p2 m1 - p2 y11 > 0)
      have hp21_1gt : p1 y21 ≥ p1 m1 + 1 := hp21_1_lb (p1 m1 + 1) (by omega) (by omega) (by omega)
      have hp21_3eq : p3 y21 = p3 m1 - 1 := hp21_3_eq (by omega)
      exact case2c_obs_01_21 n m1 m2 y01 y21 hNo hy01_mem hy21_mem (by omega) (by omega) (by omega)
    · rw [hy22] at hz; injection hz with hzeq; subst hzeq
      rw [case2c_v2_shift (x2 := p3 m2 - p3 y22) (y2 := p2 m2 - p2 y22)
        (by dsimp only [c]; omega) (by dsimp only [b]; omega)] at hq2
      have hlin2 := (lin_mul_sum_le_zero hc hb hq2).2.1 (by omega : p3 m2 - p3 y22 > 0)
      apply no2Psum_elim n m1 m2 m2 m2 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
      · omega
      · omega
      · omega
    · rw [hy01] at hz; injection hz with hzeq; subst hzeq
      have hlin := lin_mul_ge_1_ge_1mb ha hb hq1 (by omega) (by dsimp only [b]; omega)
      dsimp only [a, b] at hlin
      apply no2Psum_elim n m1 m2 m1 m2 y01 y01 hNo (by simp) (by simp) hy01_mem hy01_mem
      · omega
      · omega
      · omega
    · rw [hy21] at hz; injection hz with hzeq; subst hzeq
      have hq1' := hq1
      rw [case2c_v1_shift (x2 := p1 m2 - p1 y21) (y2 := p2 m2 - p2 y21)
        (by dsimp only [a]; omega) (by dsimp only [b]; omega)] at hq1'
      have hlin1 := (lin_mul_sum_le_zero ha hb hq1').2.2.2 (by omega : p2 m2 - p2 y21 > 0)
      have hlin2a := (lin_mul_sum_le_zero hc hb hq2).2.1 (by omega : p3 m1 - p3 y21 > 0)
      have hq2' := hq2
      rw [case2c_v2_shift (x2 := p3 m2 - p3 y21) (y2 := p2 m2 - p2 y21)
        (by dsimp only [c]; omega) (by dsimp only [b]; omega)] at hq2'
      have hlin2b := (lin_mul_sum_le_zero hc hb hq2').2.2.2 (by omega : p2 m2 - p2 y21 > 0)
      apply no2Psum_elim n m1 m2 m1 m2 y01 y21 hNo (by simp) (by simp) hy01_mem hy21_mem
      · omega
      · omega
      · omega
  · have hq1_lt : q1.1 < 0 := neg_of_cross_nonneg hq2_pos hq1_pos hq2_neg hcross
    rcases (mem_basisMap n m1 m2 f2c S2c q1).mp hq1_mem with ⟨ij1, hij1, z1, hz1, rfl⟩
    rcases (mem_basisMap n m1 m2 f2c S2c q2).mp hq2_mem with ⟨ij2, hij2, z2, hz2, rfl⟩
    dsimp only [f2c] at hq1_lt hq1_pos hq2_pos hq2_neg
    simp only [S2c] at hij1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hij1
    have hij2_bounds : ij2.1 ∈ [0, 1, 2] ∧ ij2.2 ∈ [0, 1, 2] := by
      have hmem : ij2 ∈ ([(0, 0), (1, 1), (2, 2), (0, 1), (2, 1)] : List (Nat × Nat)) := hij2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h <;> rw [h] <;> decide
    have hz2_mem : z2 ∈ candYmax n m1 m2 :=
      candYij_mem_candYmax n m1 m2 ij2.1 ij2.2 hij2_bounds.1 hij2_bounds.2 z2 hz2
    have hz2_00 : ij2 = (0, 0) → p1 z2 = p1 m2 - 1 ∧ p2 z2 = p1 m2 - 1 + n.c2 ∧ p3 z2 = p1 m2 - 1 + n.c2 + n.c3 := by
      intro heq; subst heq; exact eval_candY00 n m1 m2 hv hp1_lt z2 hz2
    have hz2_eq : ∀ y, ij2 ≠ (0, 0) → candYij n m1 m2 ij2.1 ij2.2 = some y → z2 = y := by
      intro y _ hy; rw [hz2] at hy; injection hy
    exfalso
    rcases hij1 with rfl | rfl | rfl | rfl | rfl
    · have ⟨hz1a, hz1b, hz1c⟩ := eval_candY00 n m1 m2 hv hp1_lt z1 hz1
      have h2b := (lin_mul_ge_a_le_zero ha hb (Int.le_of_lt hq1_lt)).2 (by dsimp only [a]; omega)
      dsimp only [b] at h2b
      have h1 : (p3 m2 - p3 z1) * b ≤ (-1) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : (p2 m2 - p2 z1) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [case2c_v2_shift (x2 := p3 m2 - p3 z1) (y2 := p2 m2 - p2 z1)
        (by dsimp only [c]; omega) (by dsimp only [b]; omega)] at hq1_pos
      omega
    · rw [hy11] at hz1; injection hz1 with hzeq1; subst hzeq1
      exact case2c_pair_11 n m1 m2 y01 y11 y21 y22 hNo hy01_mem hy21_mem
        a b c ha hb hc rfl rfl rfl hm1_p.2.2.1 hp01_1 hp01_2 hp01_3
        hp11_1_le_n1 hp11_1_le hp11_2 hp21_1_lb hp21_2_ge hp21_2_le hp21_3_ge hp21_3_eq
        hm2_p.2.2.2.2.1 hp22_1_ge hp22_2_le hp22_3
        hq1_lt ij2 hij2 z2 hq2_pos hz2_00 hz2_mem hz2_eq hy11 hy22 hy01 hy21 hq2_neg
    · rw [hy22] at hz1; injection hz1 with hzeq1; subst hzeq1
      exact case2c_pair_22 n m1 m2 y01 y11 y21 y22 hNo hy01_mem hy21_mem hy22_mem
        a b c ha hb hc rfl rfl rfl hm1_p.2.2.1 hm1_p.2.2.2.1 hm1_p.2.2.2.2.1 hm2_p.2.2.2.2.1
        hp01_1 hp01_2 hp01_3 hp11_2 hp11_3 hp21_1_lb hp21_1_ge hp21_2_ge hp21_3_eq
        hp22_1_le_n1 hp22_1_ge hp22_12 hp22_2_ge hp22_2_le hp22_3
        hq1_lt ij2 hij2 z2 hq2_pos hz2_00 hz2_mem hz2_eq hy11 hy22 hy01 hy21 hq2_neg
    · rw [hy01] at hz1; injection hz1 with hzeq1; subst hzeq1
      have hlin := lin_mul_ge_1_ge_1mb ha hb (Int.le_of_lt hq1_lt) (by omega) (by dsimp only [b]; omega)
      dsimp only [a, b, c] at hlin
      rw [case2c_v2_shift (x2 := p3 m2 - p3 y01) (y2 := p2 m2 - p2 y01)
        (by dsimp only [c]; omega) (by dsimp only [b]; omega)] at hq1_pos
      have hm_le : (p3 m2 - p3 y01) * b + 1 * c > 0 := by
        have : p2 m2 - p2 y01 = 1 := by omega
        rw [this] at hq1_pos; exact hq1_pos
      have hmul : (p3 m2 - p3 y01) * b ≤ (-c - 1) * b :=
        Int.mul_le_mul_of_nonneg_right (by dsimp only [c]; omega) (by omega)
      have hexp : (-c - 1) * b = -(c * b) - b := by rw [Int.sub_mul, Int.neg_mul, Int.one_mul]
      have hc2 : c * 2 ≤ c * b := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hc2' : c * 2 = c + c := by rw [show (2 : Int) = 1 + 1 by rfl, Int.mul_add, Int.mul_one]
      omega
    · rw [hy21] at hz1; injection hz1 with hzeq1; subst hzeq1
      exact case2c_pair_21 n m1 m2 y01 y11 y21 y22 hNo hy01_mem hy21_mem hy22_mem
        a b c ha hb hc rfl rfl rfl hm1_p.2.2.1 hp01_1 hp01_2 hp01_3 hp11_2 hp11_3
        hp21_1_ge hp21_2_ge hp21_2_le hp21_3_ge hp21_3_eq hp22_1_ge hp22_2_le hp22_3
        hq1_lt ij2 hij2 z2 hq2_pos hz2_00 hz2_mem hz2_eq hy11 hy22 hy01 hy21 hq2_neg

-- ===========================================================================
-- Sub-block 6C: Case 1 (dp1 < 0, dp2 > 0, dp3 > 0)
-- ===========================================================================

private theorem eval_candY02 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp1_lt : p1 m2 < p1 m1) (hp3_gt : p3 m2 > p3 m1) :
    ∃ z, candYij n m1 m2 0 2 = some z ∧
      p1 z = p1 m1 - 1 ∧ p2 z = min (p1 m1 - 1 + n.c2) (p3 m2 - 1) ∧ p3 z = p3 m2 - 1 := by
  have hb1 : (candBound n m1 m2 0 2).1 ≥ 0 := by
    simp only [candBound, upperBound3, p1] at *; omega
  have hb2 : (candBound n m1 m2 0 2).2.1 ≥ 0 := by
    simp only [candBound, upperBound3, p1, p3] at *; omega
  have hb3 : (candBound n m1 m2 0 2).2.2 ≥ 0 := by
    simp only [candBound, upperBound3, p1, p3] at *; omega
  rcases candYij_exists_of_le n m1 m2 0 2 hb1 hb2 hb3 with ⟨z, hz⟩
  have hev := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hev
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  simp only [p1, p2, p3] at *
  refine ⟨z, hz, by omega, by omega, by omega⟩

private theorem case1_dot_eq {x1 x2 x3 a b c t s : Int} :
    x1 * (b * t + c * s) + x2 * (a * t) + x3 * (a * s) =
    (x1 * b + x2 * a) * t + (x1 * c + x3 * a) * s := by
  have h1 : x1 * (b * t + c * s) = (x1 * b) * t + (x1 * c) * s := by
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  have h2 : x2 * (a * t) = (x2 * a) * t := by rw [Int.mul_assoc]
  have h3 : x3 * (a * s) = (x3 * a) * s := by rw [Int.mul_assoc]
  have hr : ((x1 * b) * t + (x1 * c) * s) + (x2 * a) * t + (x3 * a) * s =
      ((x1 * b) * t + (x2 * a) * t) + ((x1 * c) * s + (x3 * a) * s) := by omega
  rw [h1, h2, h3, hr, ← Int.add_mul (x1 * b) (x2 * a) t, ← Int.add_mul (x1 * c) (x3 * a) s]

private theorem case1_dot_eq_m2 {x1 x2 x3 a b c t s : Int} :
    (x1 - a) * (b * t + c * s) + (x2 + b) * (a * t) + (x3 + c) * (a * s) =
    (x1 * b + x2 * a) * t + (x1 * c + x3 * a) * s := by
  have t1 : (x1 - a) * b + (x2 + b) * a = x1 * b + x2 * a := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_comm a b]; omega
  have t2 : (x1 - a) * c + (x3 + c) * a = x1 * c + x3 * a := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_comm a c]; omega
  rw [case1_dot_eq, t1, t2]

private theorem try_no2Psum (n m1 m2 a1 a2 y1 y2 : Vec3) (hNo : No2PsumObs n m1 m2)
    (ha1 : a1 ∈ [m1, m2]) (ha2 : a2 ∈ [m1, m2])
    (hy1 : y1 ∈ candYmax n m1 m2) (hy2 : y2 ∈ candYmax n m1 m2) :
    p1 a1 + p1 a2 > p1 y1 + p1 y2 ∨ p2 a1 + p2 a2 > p2 y1 + p2 y2 ∨ p3 a1 + p3 a2 > p3 y1 + p3 y2 := by
  by_cases h1 : p1 a1 + p1 a2 ≤ p1 y1 + p1 y2
  · by_cases h2 : p2 a1 + p2 a2 ≤ p2 y1 + p2 y2
    · by_cases h3 : p3 a1 + p3 a2 ≤ p3 y1 + p3 y2
      · exact False.elim (no2Psum_elim n m1 m2 a1 a2 y1 y2 hNo ha1 ha2 hy1 hy2 h1 h2 h3)
      · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

private theorem case1_obs_01_contra (n m1 m2 y01 y02 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01 : y01 ∈ candYmax n m1 m2) (hy02 : y02 ∈ candYmax n m1 m2)
    (a b : Int) (ha : 0 < a) (hb : 0 < b)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1)
    (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1) (hp02_2_ge : p2 y02 ≥ p2 m1 + 1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hle : (p1 m1 - p1 y01) * b + (p2 m1 - p2 y01) * a ≤ 0) : False := by
  have hlin := lin_mul_ge_1_ge_1mb ha hb hle (by omega) (by omega)
  exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01 hy02
    (by omega) (by omega) (by omega)

private theorem case1_obs_02_contra (n m1 m2 y02 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy02 : y02 ∈ candYmax n m1 m2)
    (a c : Int) (ha : 0 < a) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hc_eq : c = p3 m2 - p3 m1)
    (hdp2 : p2 m2 > p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp02_1 : p1 y02 = p1 m1 - 1) (hp02_2_ge_m2 : p2 y02 ≥ p2 m2 - 1)
    (hp02_2_ge_m2p1 : p3 m2 ≥ p2 m2 + 1 → p2 y02 ≥ p2 m2)
    (hp02_3 : p3 y02 = p3 m2 - 1)
    (hle : (p1 m1 - p1 y02) * c + (p3 m1 - p3 y02) * a ≤ 0) : False := by
  have hlin := lin_mul_ge_1_ge_1mb ha hc hle (by omega) (by omega)
  have hb2 : p2 m2 - p2 m1 ≥ 2 ∨ p3 m2 ≥ p2 m2 + 1 := by omega
  rcases hb2 with hb2 | hp3_gt
  · exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02 hy02
      (by omega) (by omega) (by omega)
  · have h2 := hp02_2_ge_m2p1 hp3_gt
    exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02 hy02
      (by omega) (by omega) (by omega)

private theorem case1_obs_11_quad_contra (n m1 m2 y01 y11 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01 : y01 ∈ candYmax n m1 m2) (hy11 : y11 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_3 : p3 m1 - p2 m1 ≤ n.c3) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hq1_lt : (p1 m1 - p1 y11) * b + (p2 m1 - p2 y11) * a < 0)
    (hq2_pos : (p1 m1 - p1 y11) * c + (p3 m1 - p3 y11) * a > 0) : False := by
  have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := by
    have := (lin_mul_sum_le_zero ha hb (Int.le_of_lt hq1_lt)).2.2.2 (by omega : p2 m1 - p2 y11 > 0); omega
  have hp11_3lt : p3 y11 ≤ p3 m1 - 1 := by
    apply Classical.byContradiction; intro hge
    have h1 : (p1 m1 - p1 y11) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (p3 m1 - p3 y11) * a ≤ 0 * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hc_le_b : c ≤ b := by omega
  have hb_gt_c : b ≥ c + 1 := by
    apply Classical.byContradiction; intro hle
    have hbc : b = c := by omega
    rw [hbc, hp11_2] at hq1_lt
    rw [hp11_3] at hq2_pos
    have heq2 : p2 m1 - (p2 m1 - 1) = 1 := by omega
    have heq3 : p3 m1 - (p2 m1 - 1 + n.c3) = 1 := by omega
    rw [heq2] at hq1_lt
    rw [heq3] at hq2_pos
    omega
  exact no2Psum_elim n m1 m2 m1 m1 y01 y11 hNo (by simp) (by simp) hy01 hy11
    (by omega) (by omega) (by omega)

private theorem case1_obs_22_quad_contra (n m1 m2 y02 y11 y22 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy02 : y02 ∈ candYmax n m1 m2) (hy11 : y11 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (hm2_23 : p2 m2 ≤ p3 m2) (hm2_2 : p2 m2 - p1 m2 ≤ n.c2)
    (hp02_1 : p1 y02 = p1 m1 - 1) (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (_hp22_2_le : p2 y22 ≤ p3 m1 - 1)
    (hp22_3 : p3 y22 = p3 m1 - 1)
    (hq2_pos : (p1 m1 - p1 y22) * b + (p2 m1 - p2 y22) * a > 0)
    (hq2_neg : (p1 m1 - p1 y22) * c + (p3 m1 - p3 y22) * a < 0) : False := by
  have hp22_1gt : p1 y22 ≥ p1 m1 + 1 := by
    have := (lin_mul_sum_lt_zero ha hc hq2_neg).resolve_right (by omega : ¬ p3 m1 - p3 y22 < 0)
    omega
  have hp22_2lt : p2 y22 ≤ p2 m1 - 1 := by
    apply Classical.byContradiction; intro hge
    have h1 : (p1 m1 - p1 y22) * b ≤ (-1) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (p2 m1 - p2 y22) * a ≤ 0 * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hp22_2eq : p2 y22 = p2 m1 - 1 := by omega
  have hp3m1_eq : p3 m1 = p2 m1 := by
    apply Classical.byContradiction; intro hne
    have : p2 y22 ≥ p2 m1 := hp22_2_lb (p2 m1) (by omega) (by omega)
    omega
  have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := hp11_1_lb (p1 m1 + 1) (by omega) (by omega)
  have hc_gt_b : c ≥ b + 1 := by
    apply Classical.byContradiction; intro hle
    have h1 : (p1 m1 - p1 y22) * c ≥ (p1 m1 - p1 y22) * b := by
      have hm : (p1 y22 - p1 m1) * c ≤ (p1 y22 - p1 m1) * b :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hneg1 : (p1 m1 - p1 y22) * c = -((p1 y22 - p1 m1) * c) := by
        rw [← Int.neg_mul]; congr 1; omega
      have hneg2 : (p1 m1 - p1 y22) * b = -((p1 y22 - p1 m1) * b) := by
        rw [← Int.neg_mul]; congr 1; omega
      omega
    have heq2 : p2 m1 - p2 y22 = 1 := by omega
    have heq3 : p3 m1 - p3 y22 = 1 := by omega
    rw [heq2] at hq2_pos
    rw [heq3] at hq2_neg
    omega
  have hp02_2gt : p2 y02 ≥ p2 m1 + 1 := hp02_2_lb (p2 m1 + 1) (by omega) (by omega)
  exact no2Psum_elim n m1 m2 m1 m1 y02 y11 hNo (by simp) (by simp) hy02 hy11
    (by omega) (by omega) (by omega)

private theorem case1_pair_00 (n m1 m2 z1 y01 y02 y11 y22 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hz1_mem : z1 ∈ candYmax n m1 m2) (hy01_mem : y01 ∈ candYmax n m1 m2)
    (hy02_mem : y02 ∈ candYmax n m1 m2) (hy11_mem : y11 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (hpz1_1 : p1 z1 = p1 m2 - 1) (hpz1_2 : p2 z1 = p1 m2 - 1 + n.c2) (hpz1_3 : p3 z1 = p1 m2 - 1 + n.c2 + n.c3)
    (hq1_lt : (p1 m1 - p1 z1) * b + (p2 m1 - p2 z1) * a < 0)
    (hq1_pos : (p1 m1 - p1 z1) * c + (p3 m1 - p3 z1) * a > 0)
    (ij2 : Nat × Nat) (hij2 : ij2 ∈ ([(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)] : List (Nat × Nat)))
    (z2 : Vec3) (hq2_pos : (p1 m1 - p1 z2) * b + (p2 m1 - p2 z2) * a > 0)
    (hq2_neg : (p1 m1 - p1 z2) * c + (p3 m1 - p3 z2) * a < 0)
    (hz2_eq : ∀ y, ij2 ≠ (0, 0) → candYij n m1 m2 ij2.1 ij2.2 = some y → z2 = y)
    (h_00_z2 : ij2 = (0, 0) → candYij n m1 m2 0 0 = some z2)
    (h_00 : candYij n m1 m2 0 0 = some z1) (h_11 : candYij n m1 m2 1 1 = some y11)
    (h_22 : candYij n m1 m2 2 2 = some y22) (h_01 : candYij n m1 m2 0 1 = some y01)
    (h_02 : candYij n m1 m2 0 2 = some y02) : False := by
  have hz1_2gt : p2 z1 ≥ p2 m2 + 1 := by
    have := (lin_mul_ge_a_le_zero ha hb (Int.le_of_lt hq1_lt)).2 (by omega : p1 m1 - p1 z1 > a); omega
  have hp3m2_gt : p3 m2 ≥ p2 m2 + 1 := by
    apply Classical.byContradiction; intro hle
    have hcb : c ≤ b := by omega
    have h1 : (p1 m1 - p1 z1) * c ≤ (p1 m1 - p1 z1) * b :=
      Int.mul_le_mul_of_nonneg_left hcb (by omega)
    have h2 : (p3 m1 - p3 z1) * a ≤ (p2 m1 - p2 z1) * a :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hij2
  rcases hij2 with rfl | rfl | rfl | rfl | rfl
  · have hz := h_00_z2 rfl
    rw [h_00] at hz; injection hz with heq
    rw [← heq] at hq2_pos; omega
  · have heq := hz2_eq y11 (by simp) h_11
    rw [heq] at hq2_pos hq2_neg
    have hp02_2 : p2 y02 ≥ p2 m2 := hp02_2_lb (p2 m2) (by omega) (by omega)
    rcases try_no2Psum n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem with h1 | h2 | h3
    · have hp11_le : p1 y11 ≤ p1 m1 := by omega
      have hp11_3gt : p3 y11 ≥ p3 m1 + 1 := by
        have := (lin_mul_sum_lt_zero ha hc hq2_neg).resolve_left (by omega : ¬ p1 m1 - p1 y11 < 0); omega
      by_cases ha2 : a ≥ 2
      · have hp11_1ge : p1 y11 ≥ p1 m2 + 1 := hp11_1_lb (p1 m2 + 1) (by omega) (by omega)
        exact no2Psum_elim n m1 m2 m2 m2 z1 y11 hNo (by simp) (by simp) hz1_mem hy11_mem
          (by omega) (by omega) (by omega)
      · have ha1 : a = 1 := by omega
        by_cases hp2_eq : p2 m1 ≥ p1 m1 + 1
        · have hp11_1ge : p1 y11 ≥ p1 m2 + 1 := hp11_1_lb (p1 m2 + 1) (by omega) (by omega)
          exact no2Psum_elim n m1 m2 m2 m2 z1 y11 hNo (by simp) (by simp) hz1_mem hy11_mem
            (by omega) (by omega) (by omega)
        · have hp2_eq1 : p2 m1 = p1 m1 := by omega
          have hp11_1eq : p1 y11 = p1 m2 := by
            have h1 := hp11_1_lb (p1 m2) (by omega) (by omega)
            omega
          have hp11_3gt2 : p3 y11 ≥ p3 m2 + 1 := by
            have h1c : (p1 m1 - p1 y11) * c = c := by rw [show p1 m1 - p1 y11 = 1 by omega, Int.one_mul]
            rw [ha1, Int.mul_one, h1c] at hq2_neg
            omega
          have hpz1_2gt : p2 z1 ≥ p2 m1 + 2 * b + 1 := by
            rw [ha1, Int.mul_one] at hq1_lt
            have h2b : (p1 m1 - p1 z1) * b = 2 * b := by rw [show p1 m1 - p1 z1 = 2 by omega]
            omega
          have hc_gt : c ≥ b + 2 := by
            rw [ha1, Int.mul_one] at hq1_pos
            have h2c : (p1 m1 - p1 z1) * c = 2 * c := by rw [show p1 m1 - p1 z1 = 2 by omega]
            omega
          have hp02_2gt : p2 y02 ≥ p2 m2 + 1 := hp02_2_lb (p2 m2 + 1) (by omega) (by omega)
          exact no2Psum_elim n m1 m2 m2 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
            (by omega) (by omega) (by omega)
    · by_cases ha2 : a ≥ 2
      · exact no2Psum_elim n m1 m2 m2 m2 z1 y02 hNo (by simp) (by simp) hz1_mem hy02_mem
          (by omega) (by omega) (by omega)
      · have ha1 : a = 1 := by omega
        have hpz1_2gt : p2 z1 ≥ p2 m1 + 2 * b + 1 := by
          rw [ha1, Int.mul_one] at hq1_lt
          have h2b : (p1 m1 - p1 z1) * b = 2 * b := by rw [show p1 m1 - p1 z1 = 2 by omega]
          omega
        have hc_gt : c ≥ b + 2 := by
          rw [ha1, Int.mul_one] at hq1_pos
          have h2c : (p1 m1 - p1 z1) * c = 2 * c := by rw [show p1 m1 - p1 z1 = 2 by omega]
          omega
        have hp02_2gt : p2 y02 ≥ p2 m2 + 1 := hp02_2_lb (p2 m2 + 1) (by omega) (by omega)
        omega
    · have hp11_3_le : p3 y11 ≤ p3 m1 := by omega
      have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := by
        have := (lin_mul_sum_lt_zero ha hc hq2_neg).resolve_right (by omega : ¬ p3 m1 - p3 y11 < 0); omega
      exact no2Psum_elim n m1 m2 m1 m2 z1 y11 hNo (by simp) (by simp) hz1_mem hy11_mem
        (by omega) (by omega) (by omega)
  · have heq := hz2_eq y22 (by simp) h_22
    rw [heq] at hq2_pos hq2_neg
    exact case1_obs_22_quad_contra n m1 m2 y02 y11 y22 hNo hy02_mem hy11_mem
      a b c ha hb hc ha_eq hb_eq hc_eq hm1_23 hm1_3 hm2_12 hm2_23 _hm2_2
      hp02_1 hp02_2_lb hp02_3 hp11_1_lb hp11_2 hp11_3
      hp22_1_le_n1 hp22_12 hp22_2_lb hp22_2_ge hp22_2_le hp22_3 hq2_pos hq2_neg
  · have heq := hz2_eq y01 (by simp) h_01
    rw [heq] at hq2_pos hq2_neg
    by_cases ha2 : a ≥ 2
    · exact no2Psum_elim n m1 m2 m2 m2 z1 y01 hNo (by simp) (by simp) hz1_mem hy01_mem
        (by omega) (by omega) (by omega)
    · have ha1 : a = 1 := by omega
      have h01_3 : p3 y01 ≥ p3 m2 + 1 := by
        have h1c : (p1 m1 - p1 y01) * c = c := by rw [show p1 m1 - p1 y01 = 1 by omega, Int.one_mul]
        rw [ha1, Int.mul_one, h1c] at hq2_neg; omega
      have hpz1_2gt : p2 z1 ≥ p2 m1 + 2 * b + 1 := by
        rw [ha1, Int.mul_one] at hq1_lt
        have h2b : (p1 m1 - p1 z1) * b = 2 * b := by rw [show p1 m1 - p1 z1 = 2 by omega]
        omega
      have hc_gt : c ≥ b + 4 := by
        rw [ha1, Int.mul_one] at hq1_pos
        have h2c : (p1 m1 - p1 z1) * c = 2 * c := by rw [show p1 m1 - p1 z1 = 2 by omega]
        omega
      have hp02_2gt : p2 y02 ≥ p2 m2 + 1 := hp02_2_lb (p2 m2 + 1) (by omega) (by omega)
      exact no2Psum_elim n m1 m2 m2 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
        (by omega) (by omega) (by omega)
  · have heq := hz2_eq y02 (by simp) h_02
    rw [heq] at hq2_neg
    have hp02_2 : p2 y02 ≥ p2 m2 - 1 := hp02_2_lb (p2 m2 - 1) (by omega) (by omega)
    have hp02_2gt : p3 m2 ≥ p2 m2 + 1 → p2 y02 ≥ p2 m2 := fun _ => hp02_2_lb (p2 m2) (by omega) (by omega)
    exact case1_obs_02_contra n m1 m2 y02 hNo hy02_mem a c ha hc ha_eq hc_eq (by omega) hm1_23 hm2_23
      hp02_1 hp02_2 hp02_2gt hp02_3 (Int.le_of_lt hq2_neg)

private theorem case1_pair_02_00 (n m1 m2 y01 y02 y22 z2 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01_mem : y01 ∈ candYmax n m1 m2) (hy02_mem : y02 ∈ candYmax n m1 m2)
    (hy22_mem : y22 ∈ candYmax n m1 m2) (hz2_mem : z2 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_2gt : p2 y02 ≥ p2 m1 + 1) (hp02_2_le : p2 y02 ≤ p3 m2 - 1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_3 : p3 y22 = p3 m1 - 1)
    (hz2a : p1 z2 = p1 m2 - 1) (hz2b : p2 z2 = p1 m2 - 1 + n.c2) (hz2c : p3 z2 = p1 m2 - 1 + n.c2 + n.c3)
    (hq1_lt : (p1 m1 - p1 y02) * b + (p2 m1 - p2 y02) * a < 0)
    (hq2_pos : (p1 m1 - p1 z2) * b + (p2 m1 - p2 z2) * a > 0)
    (hq2_neg : (p1 m1 - p1 z2) * c + (p3 m1 - p3 z2) * a < 0)
    (ha1_or_c1 : a = 1 ∨ c = 1) : False := by
  have hz2_3gt : p3 z2 ≥ p3 m2 + 1 := by
    have := (lin_mul_ge_a_le_zero ha hc (Int.le_of_lt hq2_neg)).2 (by omega : p1 m1 - p1 z2 > a); omega
  by_cases ha1 : a = 1
  · have hp02_2m2 : p2 y02 ≥ p2 m2 + 1 := by
      have h1b : (p1 m1 - p1 y02) * b = b := by rw [show p1 m1 - p1 y02 = 1 by omega, Int.one_mul]
      rw [ha1, Int.mul_one, h1b] at hq1_lt; omega
    have hp3m2_ge : p3 m2 ≥ p2 m2 + 2 := by omega
    by_cases hy01_3 : p3 y01 ≥ p3 m2 + 1
    · exact no2Psum_elim n m1 m2 m2 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
        (by omega) (by omega) (by omega)
    · have hz2_3_ge : p3 z2 ≥ p3 m2 + c + 1 := by
        have h2c : (p1 m1 - p1 z2) * c = 2 * c := by rw [show p1 m1 - p1 z2 = 2 by omega]
        rw [ha1, Int.mul_one, h2c] at hq2_neg; omega
      have hz2_2_le : p2 z2 ≤ p2 m2 + b - 1 := by
        have h2b : (p1 m1 - p1 z2) * b = 2 * b := by rw [show p1 m1 - p1 z2 = 2 by omega]
        rw [ha1, Int.mul_one, h2b] at hq2_pos; omega
      have hz2_2_ge : p2 z2 ≥ p2 m2 + c := by omega
      have hc_le : c ≤ b - 1 := by omega
      have hp22_1_ge : p1 y22 ≥ p1 m2 + 1 := hp22_1_lb (p1 m2 + 1) (by omega) (by omega)
      have hp22_2_ge' : p2 y22 ≥ p2 m2 - c := hp22_2_lb (p2 m2 - c) (by omega) (by omega)
      exact no2Psum_elim n m1 m2 m2 m2 z2 y22 hNo (by simp) (by simp) hz2_mem hy22_mem
        (by omega) (by omega) (by omega)
  · have ha2 : a ≥ 2 := by omega
    have hc1 : c = 1 := by omega
    rcases try_no2Psum n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem with h1 | h2 | h3
    · omega
    · omega
    · have hp3m2_gt : p3 m2 ≥ p2 m2 + 1 := by
        apply Classical.byContradiction; intro hle; omega
      have hp02_2m2 : p2 y02 ≥ p2 m2 := hp02_2_lb (p2 m2) (by omega) (by omega)
      have hz2_3_ge : p3 z2 ≥ p3 m1 + 2 := by
        apply Classical.byContradiction; intro hle
        have hm1 : (p3 m1 - p3 z2) * a ≥ (-1) * a :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h1c : (p1 m1 - p1 z2) * c = p1 m1 - p1 z2 := by rw [hc1, Int.mul_one]
        omega
      exact no2Psum_elim n m1 m2 m2 m2 z2 y02 hNo (by simp) (by simp) hz2_mem hy02_mem
        (by omega) (by omega) (by omega)

private theorem case1_pair_02 (n m1 m2 y01 y02 y11 y22 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01_mem : y01 ∈ candYmax n m1 m2) (hy02_mem : y02 ∈ candYmax n m1 m2)
    (hy11_mem : y11 ∈ candYmax n m1 m2) (hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_2_le : p2 y02 ≤ p3 m2 - 1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (hq1_lt : (p1 m1 - p1 y02) * b + (p2 m1 - p2 y02) * a < 0)
    (hq1_pos : (p1 m1 - p1 y02) * c + (p3 m1 - p3 y02) * a > 0)
    (ij2 : Nat × Nat) (hij2 : ij2 ∈ ([(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)] : List (Nat × Nat)))
    (z2 : Vec3) (hq2_pos : (p1 m1 - p1 z2) * b + (p2 m1 - p2 z2) * a > 0)
    (hq2_neg : (p1 m1 - p1 z2) * c + (p3 m1 - p3 z2) * a < 0)
    (hz2_00 : ij2 = (0, 0) → p1 z2 = p1 m2 - 1 ∧ p2 z2 = p1 m2 - 1 + n.c2 ∧ p3 z2 = p1 m2 - 1 + n.c2 + n.c3)
    (hz2_mem : z2 ∈ candYmax n m1 m2)
    (hz2_eq : ∀ y, ij2 ≠ (0, 0) → candYij n m1 m2 ij2.1 ij2.2 = some y → z2 = y)
    (h_11 : candYij n m1 m2 1 1 = some y11) (h_22 : candYij n m1 m2 2 2 = some y22)
    (h_01 : candYij n m1 m2 0 1 = some y01) (h_02 : candYij n m1 m2 0 2 = some y02) : False := by
  have hp02_2gt : p2 y02 ≥ p2 m1 + 1 := by
    have := (lin_mul_sum_lt_zero ha hb hq1_lt).resolve_left (by omega : ¬ p1 m1 - p1 y02 < 0); omega
  have ha1_or_c1 : a = 1 ∨ c = 1 := by
    by_cases ha2 : a ≥ 2
    · by_cases hc2 : c ≥ 2
      · exfalso
        have h1 : 1 * c ≤ (c - 1) * a := by
          have : c ≤ (c - 1) * 2 := by omega
          have hm : (c - 1) * 2 ≤ (c - 1) * a := Int.mul_le_mul_of_nonneg_left ha2 (by omega)
          omega
        have h2 : p3 m1 - p3 y02 = 1 - c := by omega
        have h3 : p1 m1 - p1 y02 = 1 := by omega
        rw [h2, h3, Int.one_mul] at hq1_pos
        have h4 : (1 - c) * a = -((c - 1) * a) := by rw [← Int.neg_mul]; congr 1; omega
        omega
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hij2
  rcases hij2 with rfl | rfl | rfl | rfl | rfl
  · have ⟨hz2a, hz2b, hz2c⟩ := hz2_00 rfl
    exact case1_pair_02_00 n m1 m2 y01 y02 y22 z2 hNo hy01_mem hy02_mem hy22_mem hz2_mem
      a b c ha hb hc ha_eq hb_eq hc_eq hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 _hm2_2 hm2_3 hm2_23
      hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_2gt hp02_2_le hp02_3
      hp22_1_lb hp22_2_lb hp22_3 hz2a hz2b hz2c hq1_lt hq2_pos hq2_neg ha1_or_c1
  · have heq := hz2_eq y11 (by simp) h_11
    rw [heq] at hq2_pos hq2_neg
    by_cases ha1 : a = 1
    · have hp02_2m2p : p2 y02 ≥ p2 m2 + 1 := by
        have h1b : (p1 m1 - p1 y02) * b = b := by rw [show p1 m1 - p1 y02 = 1 by omega, Int.one_mul]
        rw [ha1, Int.mul_one, h1b] at hq1_lt; omega
      by_cases hp11_le : p1 y11 ≤ p1 m2
      · have hp11_1eq : p1 y11 = p1 m2 := by
          have := hp11_1_lb (p1 m2) (by omega) (by omega); omega
        have h1c : (p1 m1 - p1 y11) * c = c := by rw [show p1 m1 - p1 y11 = 1 by omega, Int.one_mul]
        have hp11_3gt : p3 y11 ≥ p3 m2 + 1 := by rw [ha1, Int.mul_one, h1c] at hq2_neg; omega
        exact no2Psum_elim n m1 m2 m2 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
          (by omega) (by omega) (by omega)
      · have hp11_eq : p1 y11 = p1 m1 := by
          apply Classical.byContradiction; intro hne
          have hle : (p1 m1 - p1 y11) * b ≤ (-1) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          have h2eq : (p2 m1 - p2 y11) * a = 1 := by rw [show p2 m1 - p2 y11 = 1 by omega, ha1, Int.one_mul]
          omega
        have hp11_3gt : p3 y11 ≥ p3 m1 + 1 := by
          rw [show p1 m1 - p1 y11 = 0 by omega, Int.zero_mul, ha1, Int.mul_one] at hq2_neg
          omega
        exact no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
          (by omega) (by omega) (by omega)
    · have ha2 : a ≥ 2 := by omega
      have hc1 : c = 1 := by omega
      by_cases hp11_3_le : p3 y11 ≤ p3 m1
      · have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := by
          have := (lin_mul_sum_lt_zero ha hc hq2_neg).resolve_right (by omega : ¬ p3 m1 - p3 y11 < 0); omega
        have hp11_3_eq : p3 y11 = p3 m1 := by
          apply Classical.byContradiction; intro hne
          have hp3_1 : p3 m1 - p3 y11 = 1 := by omega
          have h1c : (p1 m1 - p1 y11) * c = p1 m1 - p1 y11 := by rw [hc1, Int.mul_one]
          have h1a : (p3 m1 - p3 y11) * a = a := by rw [hp3_1, Int.one_mul]
          have hp1_gt : p1 y11 ≥ p1 m1 + a + 1 := by omega
          have h2b : (p1 m1 - p1 y11) * b ≤ (-a - 1) * 1 := by
            have hneg1 : (p1 m1 - p1 y11) * b ≤ (-a - 1) * b :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            have hneg2 : (a + 1) * 1 ≤ (a + 1) * b :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            have h1 : (-a - 1) * b = -((a + 1) * b) := by rw [← Int.neg_mul]; congr 1; omega
            omega
          have h12 : (p2 m1 - p2 y11) * a = a := by rw [show p2 m1 - p2 y11 = 1 by omega, Int.one_mul]
          omega
        exact no2Psum_elim n m1 m2 m1 m1 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
          (by omega) (by omega) (by omega)
      · exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
          (by omega) (by omega) (by omega)
  · have heq := hz2_eq y22 (by simp) h_22
    rw [heq] at hq2_pos hq2_neg
    exact case1_obs_22_quad_contra n m1 m2 y02 y11 y22 hNo hy02_mem hy11_mem
      a b c ha hb hc ha_eq hb_eq hc_eq hm1_23 hm1_3 hm2_12 hm2_23 _hm2_2
      hp02_1 hp02_2_lb hp02_3 hp11_1_lb hp11_2 hp11_3
      hp22_1_le_n1 hp22_12 hp22_2_lb hp22_2_ge hp22_2_le hp22_3 hq2_pos hq2_neg
  · have heq := hz2_eq y01 (by simp) h_01
    rw [heq] at hq2_pos hq2_neg
    have h01_3 : p3 y01 ≥ p3 m1 + 1 := by
      have := (lin_mul_sum_lt_zero ha hc hq2_neg).resolve_left (by omega : ¬ p1 m1 - p1 y01 < 0); omega
    by_cases ha2 : a ≥ 2
    · exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
        (by omega) (by omega) (by omega)
    · have ha1 : a = 1 := by omega
      have h01_3b : p3 y01 ≥ p3 m2 + 1 := by
        have h1c : (p1 m1 - p1 y01) * c = c := by rw [show p1 m1 - p1 y01 = 1 by omega, Int.one_mul]
        rw [ha1, Int.mul_one, h1c] at hq2_neg; omega
      have hp02_2m2 : p2 y02 ≥ p2 m2 + 1 := by
        have h1b : (p1 m1 - p1 y02) * b = b := by rw [show p1 m1 - p1 y02 = 1 by omega, Int.one_mul]
        rw [ha1, Int.mul_one, h1b] at hq1_lt; omega
      exact no2Psum_elim n m1 m2 m2 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
        (by omega) (by omega) (by omega)
  · have heq := hz2_eq y02 (by simp) h_02
    rw [heq] at hq2_neg
    have hp02_2 : p2 y02 ≥ p2 m2 - 1 := hp02_2_lb (p2 m2 - 1) (by omega) (by omega)
    have hp02_2gt : p3 m2 ≥ p2 m2 + 1 → p2 y02 ≥ p2 m2 := fun _ => hp02_2_lb (p2 m2) (by omega) (by omega)
    exact case1_obs_02_contra n m1 m2 y02 hNo hy02_mem a c ha hc ha_eq hc_eq (by omega) hm1_23 hm2_23
      hp02_1 hp02_2 hp02_2gt hp02_3 (Int.le_of_lt hq2_neg)

private theorem candYij_isSome (n m1 m2 : Vec3) (i j : Nat)
    (h1 : 0 ≤ (candBound n m1 m2 i j).1)
    (h2 : 0 ≤ (candBound n m1 m2 i j).2.1)
    (h3 : 0 ≤ (candBound n m1 m2 i j).2.2) :
    ∃ y, candYij n m1 m2 i j = some y := by
  cases h : candYij n m1 m2 i j with
  | some y => exact ⟨y, rfl⟩
  | none =>
    exfalso
    exact (maxVecUnder_none_iff n _ _ _).mp h
      ⟨⟨0, 0, 0⟩, ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
        by simp [p1]; exact h1, by simp [p2]; exact h2, by simp [p3]; exact h3⟩

private theorem case1_dot_split (d1 d2 d3 lam mu a b c : Int) :
    d1 * (lam * b + mu * c) + d2 * (lam * a) + d3 * (mu * a) =
    lam * (d1 * b + d2 * a) + mu * (d1 * c + d3 * a) := by
  rw [Int.mul_add d1 (lam * b) (mu * c), Int.mul_add lam (d1 * b) (d2 * a),
      Int.mul_add mu (d1 * c) (d3 * a)]
  have t1 : d1 * (lam * b) = lam * (d1 * b) := by rw [← Int.mul_assoc, Int.mul_comm d1 lam, Int.mul_assoc]
  have t2 : d1 * (mu * c) = mu * (d1 * c) := by rw [← Int.mul_assoc, Int.mul_comm d1 mu, Int.mul_assoc]
  have t3 : d2 * (lam * a) = lam * (d2 * a) := by rw [← Int.mul_assoc, Int.mul_comm d2 lam, Int.mul_assoc]
  have t4 : d3 * (mu * a) = mu * (d3 * a) := by rw [← Int.mul_assoc, Int.mul_comm d3 mu, Int.mul_assoc]
  omega

private theorem case1_m2_q_eq (a b c d1 d2 d3 : Int) (ha : a = p1 m1 - p1 m2) (hb : b = p2 m2 - p2 m1)
    (hc : c = p3 m2 - p3 m1) :
    ((p1 m2 - d1) * b + (p2 m2 - d2) * a = (p1 m1 - d1) * b + (p2 m1 - d2) * a) ∧
    ((p1 m2 - d1) * c + (p3 m2 - d3) * a = (p1 m1 - d1) * c + (p3 m1 - d3) * a) := by
  subst ha hb hc
  constructor
  · have e1 : (p1 m2 - d1) * (p2 m2 - p2 m1) = (p1 m1 - d1) * (p2 m2 - p2 m1) - (p1 m1 - p1 m2) * (p2 m2 - p2 m1) := by
      rw [show p1 m2 - d1 = (p1 m1 - d1) - (p1 m1 - p1 m2) by omega, Int.sub_mul]
    have e2 : (p2 m2 - d2) * (p1 m1 - p1 m2) = (p2 m1 - d2) * (p1 m1 - p1 m2) + (p2 m2 - p2 m1) * (p1 m1 - p1 m2) := by
      rw [show p2 m2 - d2 = (p2 m1 - d2) + (p2 m2 - p2 m1) by omega, Int.add_mul]
    have e3 : (p1 m1 - p1 m2) * (p2 m2 - p2 m1) = (p2 m2 - p2 m1) * (p1 m1 - p1 m2) := Int.mul_comm _ _
    omega
  · have e1 : (p1 m2 - d1) * (p3 m2 - p3 m1) = (p1 m1 - d1) * (p3 m2 - p3 m1) - (p1 m1 - p1 m2) * (p3 m2 - p3 m1) := by
      rw [show p1 m2 - d1 = (p1 m1 - d1) - (p1 m1 - p1 m2) by omega, Int.sub_mul]
    have e2 : (p3 m2 - d3) * (p1 m1 - p1 m2) = (p3 m1 - d3) * (p1 m1 - p1 m2) + (p3 m2 - p3 m1) * (p1 m1 - p1 m2) := by
      rw [show p3 m2 - d3 = (p3 m1 - d3) + (p3 m2 - p3 m1) by omega, Int.add_mul]
    have e3 : (p1 m1 - p1 m2) * (p3 m2 - p3 m1) = (p3 m2 - p3 m1) * (p1 m1 - p1 m2) := Int.mul_comm _ _
    omega

private theorem case1_obs01' (n m1 m2 y01 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01_mem : y01 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_3 : p3 m1 - p2 m1 ≤ n.c3) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hq_le : (p1 m1 - p1 y01) * b + (p2 m1 - p2 y01) * a ≤ 0) : False := by
  have ha2 : a ≥ 2 := by
    apply Classical.byContradiction; intro h
    have ha1 : a = 1 := by omega
    have h1 : p1 m1 - p1 y01 = 1 := by omega
    have h2 : p2 m1 - p2 y01 = 1 - b := by omega
    rw [h1, h2, Int.one_mul, ha1, Int.mul_one] at hq_le
    omega
  have hb2 : b ≥ 2 := by
    apply Classical.byContradiction; intro h
    have hb1 : b = 1 := by omega
    have h1 : p1 m1 - p1 y01 = 1 := by omega
    have h2 : p2 m1 - p2 y01 = 0 := by omega
    rw [h1, h2, hb1, Int.one_mul, Int.zero_mul] at hq_le
    omega
  have hp01_3ge : 2 * p3 y01 ≥ p3 m1 + p3 m2 := by
    by_cases hc1 : c = 1
    · have : n.c3 ≥ p3 m2 - p2 m2 + 1 := by omega
      omega
    · have : p3 y01 ≥ p3 m2 - 1 := by omega
      omega
  exact no2Psum_elim n m1 m2 m1 m2 y01 y01 hNo (by simp) (by simp) hy01_mem hy01_mem
    (by omega) (by omega) (by omega)

private theorem case1_obs11' (n m1 m2 y01 y11 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01_mem : y01 ∈ candYmax n m1 m2) (hy11_mem : y11 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hb_eq : b = p2 m2 - p2 m1)
    (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hq_lt : (p1 m1 - p1 y11) * b + (p2 m1 - p2 y11) * a < 0)
    (hq_pos : (p1 m1 - p1 y11) * c + (p3 m1 - p3 y11) * a > 0) : False := by
  have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := by
    have := (lin_mul_sum_lt_zero ha hb hq_lt).resolve_right (by omega : ¬ p2 m1 - p2 y11 < 0); omega
  have hp11_3lt : p3 y11 ≤ p3 m1 - 1 := by
    apply Classical.byContradiction; intro hge
    have hm1 : (p1 m1 - p1 y11) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hm2 : (p3 m1 - p3 y11) * a ≤ 0 * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  have hp11_3eq : p3 y11 = p3 m1 - 1 := by omega
  have hb_gt_c : b ≥ c + 1 := by
    apply Classical.byContradiction; intro hle
    have : (p1 y11 - p1 m1) * b ≤ (p1 y11 - p1 m1) * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have n1 : (p1 m1 - p1 y11) * b = -((p1 y11 - p1 m1) * b) := by rw [← Int.neg_mul]; congr 1; omega
    have n2 : (p1 m1 - p1 y11) * c = -((p1 y11 - p1 m1) * c) := by rw [← Int.neg_mul]; congr 1; omega
    have hj : (p2 m1 - p2 y11) * a = a := by rw [show p2 m1 - p2 y11 = 1 by omega, Int.one_mul]
    have hk : (p3 m1 - p3 y11) * a = a := by rw [show p3 m1 - p3 y11 = 1 by omega, Int.one_mul]
    omega
  exact no2Psum_elim n m1 m2 m1 m1 y01 y11 hNo (by simp) (by simp) hy01_mem hy11_mem
    (by omega) (by omega) (by omega)

private theorem case1_pair_22 (n m1 m2 y01 y02 y11 y22 : Vec3) (hNo : No2PsumObs n m1 m2)
    (hy01_mem : y01 ∈ candYmax n m1 m2) (hy02_mem : y02 ∈ candYmax n m1 m2)
    (hy11_mem : y11 ∈ candYmax n m1 m2) (hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (_hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (_hp02_2_le : p2 y02 ≤ p3 m2 - 1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int)) (hp11_12 : p1 y11 ≤ p2 m1 - 1)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (hq1_lt : (p1 m1 - p1 y22) * b + (p2 m1 - p2 y22) * a < 0)
    (hq1_pos : (p1 m1 - p1 y22) * c + (p3 m1 - p3 y22) * a > 0)
    (ij2 : Nat × Nat) (hij2 : ij2 ∈ ([(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)] : List (Nat × Nat)))
    (z2 : Vec3) (hq2_pos : (p1 m1 - p1 z2) * b + (p2 m1 - p2 z2) * a > 0)
    (hq2_neg : (p1 m1 - p1 z2) * c + (p3 m1 - p3 z2) * a < 0)
    (hz2_00 : ij2 = (0, 0) → p1 z2 = p1 m2 - 1 ∧ p2 z2 = p1 m2 - 1 + n.c2 ∧ p3 z2 = p1 m2 - 1 + n.c2 + n.c3)
    (hz2_mem : z2 ∈ candYmax n m1 m2)
    (hz2_eq : ∀ y, ij2 ≠ (0, 0) → candYij n m1 m2 ij2.1 ij2.2 = some y → z2 = y)
    (h_11 : candYij n m1 m2 1 1 = some y11) (h_22 : candYij n m1 m2 2 2 = some y22)
    (h_01 : candYij n m1 m2 0 1 = some y01) (h_02 : candYij n m1 m2 0 2 = some y02) : False := by
  have hp22_case : (p2 y22 = p2 m1 - 1 ∧ p1 y22 ≥ p1 m1 + 1 ∧ b ≥ c + 1) ∨
                   (p2 y22 ≥ p2 m1 ∧ p2 y02 ≥ p2 m1 + 1 ∧ p1 y22 ≥ p1 m1) := by
    by_cases hle : p2 y22 ≤ p2 m1 - 1
    · have hp2eq : p2 y22 = p2 m1 - 1 := by omega
      have hp1gt : p1 y22 ≥ p1 m1 + 1 := by
        have := (lin_mul_sum_lt_zero ha hb hq1_lt).resolve_right (by omega : ¬ p2 m1 - p2 y22 < 0); omega
      have hbc : b ≥ c + 1 := by
        apply Classical.byContradiction; intro hle2
        have h1 : (p1 y22 - p1 m1) * b ≤ (p1 y22 - p1 m1) * c := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have n1 : (p1 m1 - p1 y22) * b = -((p1 y22 - p1 m1) * b) := by rw [← Int.neg_mul]; congr 1; omega
        have n2 : (p1 m1 - p1 y22) * c = -((p1 y22 - p1 m1) * c) := by rw [← Int.neg_mul]; congr 1; omega
        rw [show p2 m1 - p2 y22 = 1 by omega, Int.one_mul] at hq1_lt
        rw [show p3 m1 - p3 y22 = 1 by omega, Int.one_mul] at hq1_pos
        omega
      exact Or.inl ⟨hp2eq, hp1gt, hbc⟩
    · have hp2ge : p2 y22 ≥ p2 m1 := by omega
      have hp02_ge : p2 y02 ≥ p2 m1 + 1 := hp02_2_lb (p2 m1 + 1) (by omega) (by omega)
      have hp1ge : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega)
      exact Or.inr ⟨hp2ge, hp02_ge, hp1ge⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hij2
  rcases hij2 with rfl | rfl | rfl | rfl | rfl
  · have ⟨hz2a, hz2b, hz2c⟩ := hz2_00 rfl
    have hz2_3gt : p3 z2 ≥ p3 m2 + 1 := by
      have := (lin_mul_ge_a_le_zero ha hc (Int.le_of_lt hq2_neg)).2 (by omega : p1 m1 - p1 z2 > a); omega
    rcases hp22_case with ⟨hp2eq, hp1gt, hbc⟩ | ⟨hp2ge, hp02_ge, hp1ge⟩
    · have ha2 : a ≥ 2 := by
        apply Classical.byContradiction; intro hle; have ha1 : a = 1 := by omega
        rw [ha1, Int.mul_one] at hq1_pos
        have : (p1 m1 - p1 y22) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hp02_ge : p2 y02 ≥ p2 m1 + 1 := hp02_2_lb (p2 m1 + 1) (by omega) (by omega)
      exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
        (by omega) (by omega) (by omega)
    · by_cases ha1 : a = 1
      · have hp2gt : p2 y22 ≥ p2 m1 + 1 := by
          apply Classical.byContradiction; intro hle
          have hp2eq' : p2 y22 = p2 m1 := by omega
          rw [hp2eq'] at hq1_lt
          have hp1gt' : p1 y22 ≥ p1 m1 + 1 := by
            apply Classical.byContradiction; intro hle2
            have : (p1 m1 - p1 y22) * b ≥ 0 := Int.mul_nonneg (by omega) (by omega)
            omega
          rw [ha1, Int.mul_one] at hq1_pos
          have : (p1 m1 - p1 y22) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        by_cases hy01_3 : p3 y01 ≥ p3 m2 + 1
        · exact no2Psum_elim n m1 m2 m1 m2 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
            (by omega) (by omega) (by omega)
        · have hz2_3_ge : p3 z2 ≥ p3 m2 + c + 1 := by
            rw [ha1, Int.mul_one] at hq2_neg
            have h2c : (p1 m1 - p1 z2) * c = 2 * c := by rw [show p1 m1 - p1 z2 = 2 by omega]
            omega
          have hz2_2_le : p2 z2 ≤ p2 m2 + b - 1 := by
            rw [ha1, Int.mul_one] at hq2_pos
            have h2b : (p1 m1 - p1 z2) * b = 2 * b := by rw [show p1 m1 - p1 z2 = 2 by omega]
            omega
          have hz2_2_ge : p2 z2 ≥ p2 m2 + c := by omega
          have hbc' : b ≤ c + 1 := by omega
          exact no2Psum_elim n m1 m2 m2 m2 z2 y22 hNo (by simp) (by simp) hz2_mem hy22_mem
            (by omega) (by omega) (by omega)
      · have ha2 : a ≥ 2 := by omega
        by_cases hy01_3 : p3 y01 ≥ p3 m1 + 1
        · exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
            (by omega) (by omega) (by omega)
        · have hb1 : b = 1 := by omega
          have hz2_2_ge : p2 z2 ≥ p2 m2 + c := by omega
          have hz2_2_le : p2 z2 ≤ p2 m1 + 1 := by
            apply Classical.byContradiction; intro hgt
            have : (p2 m1 - p2 z2) * a ≤ (-2) * a := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            rw [hb1, Int.mul_one] at hq2_pos
            omega
          omega
  · have heq := hz2_eq y11 (by simp) h_11
    rw [heq] at hq2_pos hq2_neg
    rcases hp22_case with ⟨hp2eq, _, _⟩ | ⟨hp2ge, hp02_ge, hp1ge⟩
    · have hp11_ge : p1 y11 ≥ p1 y22 := hp11_1_lb (p1 y22) hp22_1_le_n1 (by omega)
      have hm1 : (p1 m1 - p1 y11) * b ≤ (p1 m1 - p1 y22) * b := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [show p2 m1 - p2 y22 = 1 by omega, Int.one_mul] at hq1_lt
      rw [show p2 m1 - p2 y11 = 1 by omega, Int.one_mul] at hq2_pos
      omega
    · have hp11_le_22 : p1 y11 ≤ p1 y22 := hp22_1_lb (p1 y11) hp11_1_le_n1 (by omega)
      rcases try_no2Psum n m1 m2 m1 m1 y11 y22 hNo (by simp) (by simp) hy11_mem hy22_mem with h1 | h2 | h3
      · have hp11_le : p1 y11 ≤ p1 m1 - 1 := by omega
        have hy01_3 : p3 y01 ≥ p3 m1 + 2 := by
          have : (p1 m1 - p1 y11) * c ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          have hp11_3gt : p3 y11 ≥ p3 m1 + 1 := by
            apply Classical.byContradiction; intro hle
            have : (p3 m1 - p3 y11) * a ≥ 0 := Int.mul_nonneg (by omega) (by omega)
            omega
          omega
        by_cases ha2 : a ≥ 2
        · exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
            (by omega) (by omega) (by omega)
        · have ha1 : a = 1 := by omega
          have hy01_3b : p3 y01 ≥ p3 m2 + 2 := by
            have h1c : (p1 m1 - p1 y11) * c ≥ c := by
              have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ p1 m1 - p1 y11) (by omega : (0 : Int) ≤ c)
              rw [Int.one_mul] at this; exact this
            rw [ha1, Int.mul_one] at hq2_neg
            have : p3 y11 ≥ p3 m1 + c + 1 := by omega
            omega
          have hp2gt : p2 y22 ≥ p2 m1 + 1 := by
            apply Classical.byContradiction; intro hle; have hp2eq' : p2 y22 = p2 m1 := by omega
            rw [hp2eq'] at hq1_lt
            have hp1_gt : p1 y22 ≥ p1 m1 + 1 := by
              apply Classical.byContradiction; intro hle2
              have : (p1 m1 - p1 y22) * b ≥ 0 := Int.mul_nonneg (by omega) (by omega)
              omega
            rw [ha1, Int.mul_one] at hq1_pos
            have : (p1 m1 - p1 y22) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
          exact no2Psum_elim n m1 m2 m1 m2 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
            (by omega) (by omega) (by omega)
      · have hp22_eq : p2 y22 = p2 m1 := by omega
        rw [hp22_eq] at hq1_lt
        have hp1_22gt : p1 y22 ≥ p1 m1 + 1 := by
          apply Classical.byContradiction; intro hle; have : (p1 m1 - p1 y22) * b ≥ 0 := Int.mul_nonneg (by omega) (by omega); omega
        have ha2 : a ≥ 2 := by
          apply Classical.byContradiction; intro hle; have ha1 : a = 1 := by omega
          rw [ha1, Int.mul_one] at hq1_pos
          have : (p1 m1 - p1 y22) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega); omega
        have hm1c3 : p3 m1 - 1 = p2 m1 := by
          apply Classical.byContradiction; intro hne
          have : p2 y22 ≥ p2 m1 + 1 := hp22_2_lb (p2 m1 + 1) (by omega) (by omega)
          omega
        by_cases hp11_3gt : p3 y11 ≥ p3 m1 + 1
        · exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
            (by omega) (by omega) (by omega)
        · have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := by
            have := (lin_mul_sum_lt_zero ha hc hq2_neg).resolve_right (by omega : ¬ p3 m1 - p3 y11 < 0); omega
          by_cases hp11_3eq : p3 y11 = p3 m1
          · exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
              (by omega) (by omega) (by omega)
          · have hm1 : (p1 m1 - p1 y22) * c ≤ (p1 m1 - p1 y11) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            have ha_le : (p3 m1 - p3 y11) * a ≥ a := by
              have t := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ p3 m1 - p3 y11) (by omega : (0 : Int) ≤ a)
              rw [Int.one_mul] at t; exact t
            rw [show p3 m1 - p3 y22 = 1 by omega, Int.one_mul] at hq1_pos
            omega
      · have hp11_3_le : p3 y11 ≤ p3 m1 := by omega
        have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := by
          have := (lin_mul_sum_lt_zero ha hc hq2_neg).resolve_right (by omega : ¬ p3 m1 - p3 y11 < 0); omega
        have hp11_3_eq : p3 y11 = p3 m1 := by
          apply Classical.byContradiction; intro hne
          have hm1 : (p1 m1 - p1 y22) * c ≤ (p1 m1 - p1 y11) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          have ha_le : (p3 m1 - p3 y11) * a ≥ a := by
            have t := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ p3 m1 - p3 y11) (by omega : (0 : Int) ≤ a)
            rw [Int.one_mul] at t; exact t
          rw [show p3 m1 - p3 y22 = 1 by omega, Int.one_mul] at hq1_pos
          omega
        have ha2 : a ≥ 2 := by
          apply Classical.byContradiction; intro hle; have ha1 : a = 1 := by omega
          rw [ha1, Int.mul_one] at hq1_pos
          have : (p1 m1 - p1 y22) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega); omega
        exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
          (by omega) (by omega) (by omega)
  · have heq := hz2_eq y22 (by simp) h_22
    rw [heq] at hq2_pos; omega
  · have heq := hz2_eq y01 (by simp) h_01
    rw [heq] at hq2_pos hq2_neg
    have h01_3 : p3 y01 ≥ p3 m1 + 1 := by
      have := (lin_mul_sum_lt_zero ha hc hq2_neg).resolve_left (by omega : ¬ p1 m1 - p1 y01 < 0); omega
    rcases hp22_case with ⟨hp2eq, hp1gt, hbc⟩ | ⟨hp2ge, hp02_ge, hp1ge⟩
    · exact no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
        (by omega) (by omega) (by omega)
    · by_cases ha2 : a ≥ 2
      · exact no2Psum_elim n m1 m2 m1 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
          (by omega) (by omega) (by omega)
      · have ha1 : a = 1 := by omega
        have h01_3b : p3 y01 ≥ p3 m2 + 1 := by
          have h1c : (p1 m1 - p1 y01) * c = c := by rw [show p1 m1 - p1 y01 = 1 by omega, Int.one_mul]
          rw [ha1, Int.mul_one, h1c] at hq2_neg; omega
        have hp2gt : p2 y22 ≥ p2 m1 + 1 := by
          apply Classical.byContradiction; intro hle; have hp2eq' : p2 y22 = p2 m1 := by omega
          rw [hp2eq'] at hq1_lt
          have hp1_gt : p1 y22 ≥ p1 m1 + 1 := by
            apply Classical.byContradiction; intro hle2; have : (p1 m1 - p1 y22) * b ≥ 0 := Int.mul_nonneg (by omega) (by omega); omega
          rw [ha1, Int.mul_one] at hq1_pos
          have : (p1 m1 - p1 y22) * c ≤ (-1) * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega); omega
        exact no2Psum_elim n m1 m2 m1 m2 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
          (by omega) (by omega) (by omega)
  · have heq := hz2_eq y02 (by simp) h_02
    rw [heq] at hq2_neg
    have hp02_2 : p2 y02 ≥ p2 m2 - 1 := hp02_2_lb (p2 m2 - 1) (by omega) (by omega)
    have hp02_2gt : p3 m2 ≥ p2 m2 + 1 → p2 y02 ≥ p2 m2 := fun _ => hp02_2_lb (p2 m2) (by omega) (by omega)
    exact case1_obs_02_contra n m1 m2 y02 hNo hy02_mem a c ha hc ha_eq hc_eq (by omega) hm1_23 hm2_23
      hp02_1 hp02_2 hp02_2gt hp02_3 (Int.le_of_lt hq2_neg)

private theorem case1_u3_eps_of_y11_gt (n m1 m2 y01 y02 y11 y22 : Vec3)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hNo : No2PsumObs n m1 m2) (hy11_mem : y11 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_2_le : p2 y02 ≤ p2 m1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int)) (hp11_12 : p1 y11 ≤ p2 m1 - 1)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp11_1gt : p1 y11 ≥ p1 m1 + 1)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (eval00 : ∀ z, candYij n m1 m2 0 0 = some z →
      p1 z = p1 m2 - 1 ∧ p2 z = p1 m2 - 1 + n.c2 ∧ p3 z = p1 m2 - 1 + n.c2 + n.c3)
    (h_11 : candYij n m1 m2 1 1 = some y11) (h_22 : candYij n m1 m2 2 2 = some y22)
    (h_01 : candYij n m1 m2 0 1 = some y01) (h_02 : candYij n m1 m2 0 2 = some y02) :
    Weighted n m1 m2 := by
  have hb1 : b = 1 := by
    apply Classical.byContradiction; intro hne
    have : p2 y02 ≥ p2 m1 + 1 := hp02_2_lb (p2 m1 + 1) (by omega) (by omega)
    omega
  have hp3m2_eq : p3 m2 = p2 m2 := by
    apply Classical.byContradiction; intro hne
    have : p2 y02 ≥ p2 m1 + 1 := hp02_2_lb (p2 m1 + 1) (by omega) (by omega)
    omega
  have hc1 : c = 1 := by omega
  have hp3m1_eq : p3 m1 = p2 m1 := by omega
  have hp22_2eq : p2 y22 = p2 m1 - 1 := by omega
  have hp22_1eq : p1 y22 = p1 y11 := by
    have h1 : p1 y11 ≤ p1 y22 := hp22_1_lb (p1 y11) hp11_1_le_n1 (by omega)
    have h2 : p1 y22 ≤ p1 y11 := hp11_1_lb (p1 y22) hp22_1_le_n1 (by omega)
    omega
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)]
  let D3 := (basisDiffs n m1 m2 S).filter (fun d => decide (¬ (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 > 0)))
  let L3 := D3.map (fun d => (d.1, d.2.1))
  rcases feas_2d_pos_or_obs L3 with ⟨u1, u2, hu1, hu2, hpos⟩ | ⟨q, hq, hq1, hq2⟩ | ⟨q1, hq1_mem, q2, hq2_mem, h1p, h1n, h2n, h2p, hcr⟩
  · refine slice_lex_u3_eps n m1 m2 S hdom u1 u2 hu1 hu2 ?_
    intro d hd hnot
    exact hpos (d.1, d.2.1) (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hnot]⟩, rfl⟩)
  · exfalso
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    have hd_flt := List.mem_filter.mp hd
    have hd_not : ¬ (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 > 0) := by
      have := hd_flt.2; simp only [decide_eq_true_eq] at this; exact this
    rcases (mem_basisDiffs n m1 m2 S d).mp hd_flt.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
    dsimp only at hq1 hq2 hd_not
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl
    · have ⟨hza, hzb, _⟩ := eval00 z hz
      rcases hm with rfl | rfl <;> omega
    · rw [h_11] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl <;> omega
    · rw [h_22] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl <;> omega
    · rw [h_01] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl <;> omega
    · rw [h_02] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl <;> omega
  · exfalso
    rcases List.mem_map.mp hq1_mem with ⟨d1, hd1, rfl⟩
    rcases List.mem_map.mp hq2_mem with ⟨d2, hd2, rfl⟩
    rcases (mem_basisDiffs n m1 m2 S d1).mp (List.mem_filter.mp hd1).1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
    rcases (mem_basisDiffs n m1 m2 S d2).mp (List.mem_filter.mp hd2).1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
    dsimp only at h1p h1n h2n h2p hcr
    have hzA_mem : zA ∈ candYmax n m1 m2 :=
      candYij_mem_candYmax n m1 m2 pA.1 pA.2 (by simp [S] at hpAS; rcases hpAS with rfl | rfl | rfl | rfl | rfl <;> simp)
        (by simp [S] at hpAS; rcases hpAS with rfl | rfl | rfl | rfl | rfl <;> simp) zA hzA
    have hzA_00 : pA = (0, 0) := by
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmA hpAS
      rcases hpAS with rfl | rfl | rfl | rfl | rfl
      · rfl
      · rw [h_11] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
      · rw [h_22] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
      · rw [h_01] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
      · rw [h_02] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
    subst hzA_00
    have ⟨hzAa, hzAb, hzAc⟩ := eval00 zA hzA
    have hpzA_2gt : p2 zA ≥ p2 m1 + 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
      rcases hmA with rfl | rfl <;> omega
    by_cases hzA_m2 : p2 zA ≥ p2 m2 + 1
    · exact no2Psum_elim n m1 m2 m1 m2 zA y11 hNo (by simp) (by simp) hzA_mem hy11_mem
        (by omega) (by omega) (by omega)
    · have hzA_2eq : p2 zA = p2 m2 := by omega
      have hmA_eq : mA = m1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
        rcases hmA with rfl | rfl
        · rfl
        · omega
      subst mA
      have hd1_1 : p1 m1 - p1 zA = a + 1 := by omega
      have hd1_2 : p2 m1 - p2 zA = -1 := by omega
      rw [hd1_1, hd1_2] at hcr
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmB hpBS
      have hp3m1_eq_u3 : p3 m1 = p2 m1 := by
        apply Classical.byContradiction; intro hne
        have hp3m2_gt : p3 m2 - 1 ≥ p2 m1 + 1 := by omega
        have : p2 y02 ≥ p2 m1 + 1 := hp02_2_lb (p2 m1 + 1) (by omega) (by omega)
        omega
      have hp11_ge_ap1 : p1 y11 ≥ p1 m1 + a + 1 := by
        rcases hpBS with rfl | rfl | rfl | rfl | rfl
        · have ⟨hzBa, _, _⟩ := eval00 zB hzB
          rcases hmB with hmB | hmB <;> rw [hmB] at h2n <;> omega
        · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
          rcases hmB with hmB | hmB <;> rw [hmB] at h2p hcr
          · rw [show p2 m1 - p2 y11 = 1 by omega, Int.mul_one] at hcr; omega
          · have hm : (a + 1) * (2 : Int) ≤ (a + 1) * (p2 m2 - p2 y11) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
        · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
          have hp22_le : p2 y22 ≤ p2 m1 - 1 := by omega
          have hp11_ge_22 : p1 y11 ≥ p1 y22 := hp11_1_lb (p1 y22) hp22_1_le_n1 (by omega)
          rcases hmB with hmB | hmB <;> rw [hmB] at h2p hcr
          · rw [show p2 m1 - p2 y22 = 1 by omega, Int.mul_one] at hcr; omega
          · have hm : (a + 1) * (2 : Int) ≤ (a + 1) * (p2 m2 - p2 y22) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            omega
        · rw [h_01] at hzB; rcases Option.some.inj hzB with rfl
          rcases hmB with hmB | hmB <;> rw [hmB] at h2n h2p hcr
          · omega
          · rw [show p2 m2 - p2 y01 = 1 by omega, Int.mul_one] at hcr; omega
        · rw [h_02] at hzB; rcases Option.some.inj hzB with rfl
          rcases hmB with hmB | hmB <;> rw [hmB] at h2n h2p hcr
          · omega
          · have hm : (a + 1) * (1 : Int) ≤ (a + 1) * (p2 m2 - p2 y02) :=
              Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
            rw [Int.mul_one] at hm; omega
      exact no2Psum_elim n m1 m2 m1 m1 zA y11 hNo (by simp) (by simp) hzA_mem hy11_mem
        (by omega) (by omega) (by omega)

private theorem case1_slice_11 (n m1 m2 y01 y02 y11 y22 : Vec3)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hNo : No2PsumObs n m1 m2) (hy01_mem : y01 ∈ candYmax n m1 m2) (hy02_mem : y02 ∈ candYmax n m1 m2)
    (hy11_mem : y11 ∈ candYmax n m1 m2) (hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int)) (hp11_12 : p1 y11 ≤ p2 m1 - 1)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (eval00 : ∀ z, candYij n m1 m2 0 0 = some z →
      p1 z = p1 m2 - 1 ∧ p2 z = p1 m2 - 1 + n.c2 ∧ p3 z = p1 m2 - 1 + n.c2 + n.c3)
    (hq1 : (p1 m1 - p1 y11) * b + (p2 m1 - p2 y11) * a ≤ 0)
    (h_11 : candYij n m1 m2 1 1 = some y11) (h_22 : candYij n m1 m2 2 2 = some y22)
    (h_01 : candYij n m1 m2 0 1 = some y01) (h_02 : candYij n m1 m2 0 2 = some y02) :
    Weighted n m1 m2 := by
  have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := by
    apply Classical.byContradiction; intro hle
    have : (p1 m1 - p1 y11) * b ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h1a : (p2 m1 - p2 y11) * a = a := by rw [show p2 m1 - p2 y11 = 1 by omega, Int.one_mul]
    omega
  by_cases hy02_le : p2 y02 ≤ p2 m1
  · exact case1_u3_eps_of_y11_gt n m1 m2 y01 y02 y11 y22 hdom hNo hy11_mem a b c ha hb hc
      ha_eq hb_eq hc_eq hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 _hm2_2 hm2_3 hm2_23
      hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hy02_le hp02_3
      hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3 hp11_1gt
      hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_ge hp22_2_le hp22_3 eval00 h_11 h_22 h_01 h_02
  · have hy02_gt : p2 y02 ≥ p2 m1 + 1 := by omega
    by_cases hy11_3ge : p3 y11 ≥ p3 m1
    · exfalso
      exact no2Psum_elim n m1 m2 m1 m1 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
        (by omega) (by omega) (by omega)
    · have hy11_3eq : p3 y11 = p3 m1 - 1 := by omega
      have hnc3_eq : n.c3 = p3 m1 - p2 m1 := by omega
      by_cases hb2 : b ≥ 2
      · exfalso
        exact no2Psum_elim n m1 m2 m1 m1 y01 y11 hNo (by simp) (by simp) hy01_mem hy11_mem
          (by omega) (by omega) (by omega)
      · have hb1 : b = 1 := by omega
        have hc1 : c = 1 := by omega
        let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)]
        let D2 := (basisDiffs n m1 m2 S).filter (fun d => decide (¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0)))
        let L2 := D2.map (fun d => (d.1, d.2.2))
        rcases feas_2d_pos_or_obs L2 with ⟨u1, u3, hu1, hu3, hpos⟩ | ⟨q, hq, hq1, hq2⟩ | ⟨q1, hq1_mem, q2, hq2_mem, h1p, h1n, h2n, h2p, hcr⟩
        · refine slice_lex_u2_eps n m1 m2 S hdom u1 u3 hu1 ?_
          intro d hd hnot
          exact hpos (d.1, d.2.2) (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hnot]⟩, rfl⟩)
        · exfalso
          rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
          have hd_flt := List.mem_filter.mp hd
          have hd_not : ¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0) := by
            have := hd_flt.2; simp only [decide_eq_true_eq] at this; exact this
          rcases (mem_basisDiffs n m1 m2 S d).mp hd_flt.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
          dsimp only at hq1 hq2 hd_not
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · have ⟨hza, hzb, hzc⟩ := eval00 z hz
            rcases hm with rfl | rfl <;> omega
          · rw [h_11] at hz; rcases Option.some.inj hz with rfl
            rcases hm with rfl | rfl <;> omega
          · rw [h_22] at hz; rcases Option.some.inj hz with rfl
            rcases hm with rfl | rfl <;> omega
          · rw [h_01] at hz; rcases Option.some.inj hz with rfl
            rcases hm with rfl | rfl <;> omega
          · rw [h_02] at hz; rcases Option.some.inj hz with rfl
            rcases hm with rfl | rfl <;> omega
        · exfalso
          rcases List.mem_map.mp hq1_mem with ⟨d1, hd1, rfl⟩
          rcases List.mem_map.mp hq2_mem with ⟨d2, hd2, rfl⟩
          rcases (mem_basisDiffs n m1 m2 S d1).mp (List.mem_filter.mp hd1).1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
          rcases (mem_basisDiffs n m1 m2 S d2).mp (List.mem_filter.mp hd2).1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
          dsimp only at h1p h1n h2n h2p hcr
          have hzA_mem : zA ∈ candYmax n m1 m2 :=
            candYij_mem_candYmax n m1 m2 pA.1 pA.2 (by simp [S] at hpAS; rcases hpAS with rfl | rfl | rfl | rfl | rfl <;> simp)
              (by simp [S] at hpAS; rcases hpAS with rfl | rfl | rfl | rfl | rfl <;> simp) zA hzA
          have hzA_00 : pA = (0, 0) := by
            simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmA hpAS
            rcases hpAS with rfl | rfl | rfl | rfl | rfl
            · rfl
            · rw [h_11] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
            · rw [h_22] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
            · rw [h_01] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
            · rw [h_02] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
          subst hzA_00
          have ⟨hzAa, hzAb, hzAc⟩ := eval00 zA hzA
          have hzA_3gt : p3 zA ≥ p3 m1 + 1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
            rcases hmA with rfl | rfl <;> omega
          by_cases hzA_m2 : p3 zA ≥ p3 m2 + 1
          · exact no2Psum_elim n m1 m2 m1 m2 zA y11 hNo (by simp) (by simp) hzA_mem hy11_mem
              (by omega) (by omega) (by omega)
          · have hzA_3eq : p3 zA = p3 m2 := by omega
            have hzA_2eq : p2 zA = p2 m2 := by omega
            have hmA_eq : mA = m1 := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
              rcases hmA with rfl | rfl
              · rfl
              · omega
            subst mA
            have hd1_1 : p1 m1 - p1 zA = a + 1 := by omega
            have hd1_3 : p3 m1 - p3 zA = -1 := by omega
            rw [hd1_1, hd1_3] at hcr
            simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmB hpBS
            rcases hpBS with rfl | rfl | rfl | rfl | rfl
            · have ⟨hzBa, _, hzBc⟩ := eval00 zB hzB
              rcases hmB with hmB | hmB <;> rw [hmB] at h2n <;> omega
            · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
              have hp11_ge : p1 y11 ≥ p1 m1 + a + 1 := by
                rcases hmB with hmB | hmB <;> rw [hmB] at h2p hcr
                · rw [show p3 m1 - p3 y11 = 1 by omega, Int.mul_one] at hcr; omega
                · have hm : (a + 1) * (2 : Int) ≤ (a + 1) * (p3 m2 - p3 y11) :=
                    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                  omega
              exact no2Psum_elim n m1 m2 m1 m1 zA y11 hNo (by simp) (by simp) hzA_mem hy11_mem
                (by omega) (by omega) (by omega)
            · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
              have hp22_ge : p1 y22 ≥ p1 m1 + a + 1 := by
                rcases hmB with hmB | hmB <;> rw [hmB] at h2p hcr
                · rw [show p3 m1 - p3 y22 = 1 by omega, Int.mul_one] at hcr; omega
                · have hm : (a + 1) * (2 : Int) ≤ (a + 1) * (p3 m2 - p3 y22) :=
                    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                  omega
              exact no2Psum_elim n m1 m2 m1 m1 zA y22 hNo (by simp) (by simp) hzA_mem hy22_mem
                (by omega) (by omega) (by omega)
            · rw [h_01] at hzB; rcases Option.some.inj hzB with rfl
              rcases hmB with hmB | hmB <;> rw [hmB] at h2n h2p hcr
              · omega
              · have hm : (a + 1) * (1 : Int) ≤ (a + 1) * (p3 m2 - p3 y01) :=
                  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                rw [Int.mul_one] at hm; omega
            · rw [h_02] at hzB; rcases Option.some.inj hzB with rfl
              rcases hmB with hmB | hmB <;> rw [hmB] at h2n h2p hcr
              · omega
              · rw [show p3 m2 - p3 y02 = 1 by omega, Int.mul_one] at hcr; omega

private theorem case1_slice_22 (n m1 m2 y01 y02 y11 y22 : Vec3)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hNo : No2PsumObs n m1 m2) (hy01_mem : y01 ∈ candYmax n m1 m2) (hy02_mem : y02 ∈ candYmax n m1 m2)
    (hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_2_le : p2 y02 ≤ p3 m2 - 1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int)) (hp11_12 : p1 y11 ≤ p2 m1 - 1)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (eval00 : ∀ z, candYij n m1 m2 0 0 = some z →
      p1 z = p1 m2 - 1 ∧ p2 z = p1 m2 - 1 + n.c2 ∧ p3 z = p1 m2 - 1 + n.c2 + n.c3)
    (hq2 : (p1 m1 - p1 y22) * c + (p3 m1 - p3 y22) * a ≤ 0)
    (h_11 : candYij n m1 m2 1 1 = some y11) (h_22 : candYij n m1 m2 2 2 = some y22)
    (h_01 : candYij n m1 m2 0 1 = some y01) (h_02 : candYij n m1 m2 0 2 = some y02) :
    Weighted n m1 m2 := by
  have hp22_1gt : p1 y22 ≥ p1 m1 + 1 := by
    apply Classical.byContradiction; intro hle
    have : (p1 m1 - p1 y22) * c ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h1a : (p3 m1 - p3 y22) * a = a := by rw [show p3 m1 - p3 y22 = 1 by omega, Int.one_mul]
    omega
  by_cases hy01_3 : p3 y01 ≥ p3 m1 + 1
  · by_cases hgood : p2 y22 ≥ p2 m1 ∨ b ≥ 2
    · exfalso
      rcases hgood with hp2ge | hb2
      · exact no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
          (by omega) (by omega) (by omega)
      · exact no2Psum_elim n m1 m2 m1 m1 y01 y22 hNo (by simp) (by simp) hy01_mem hy22_mem
          (by omega) (by omega) (by omega)
    · have hp2_le : p2 y22 ≤ p2 m1 - 1 := by omega
      have hb1 : b = 1 := by omega
      have hc2_or_1 : c ≥ 2 ∨ c = 1 := by omega
      have hm1_eq : p3 m1 = p2 m1 := by
        apply Classical.byContradiction; intro hne
        have : p2 y22 ≥ p2 m1 := hp22_2_lb (p2 m1) (by omega) (by omega)
        omega
      rcases hc2_or_1 with hc2 | hc1
      · exfalso
        have hp02_ge : p2 y02 ≥ p2 m1 + 1 := hp02_2_lb (p2 m1 + 1) (by omega) (by omega)
        exact no2Psum_elim n m1 m2 m1 m1 y02 y22 hNo (by simp) (by simp) hy02_mem hy22_mem
          (by omega) (by omega) (by omega)
      · have hp02_le : p2 y02 ≤ p2 m1 := by omega
        have hp11_gt : p1 y11 ≥ p1 m1 + 1 := by
          have h1 : p1 y22 ≤ p2 m1 - 1 := by omega
          have h2 : p1 y22 ≤ p1 y11 := hp11_1_lb (p1 y22) hp22_1_le_n1 h1
          omega
        have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 h_11
        exact case1_u3_eps_of_y11_gt n m1 m2 y01 y02 y11 y22 hdom hNo hy11_mem a b c ha hb hc
          ha_eq hb_eq hc_eq hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 _hm2_2 hm2_3 hm2_23
          hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_le hp02_3
          hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3 hp11_gt
          hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_ge hp22_2_le hp22_3 eval00 h_11 h_22 h_01 h_02
  · have hy01_3le : p3 y01 ≤ p3 m1 := by omega
    have hc1 : c = 1 := by omega
    by_cases hm1_eq : p3 m1 = p2 m1
    · have hp02_le : p2 y02 ≤ p2 m1 := by omega
      have hp11_gt : p1 y11 ≥ p1 m1 + 1 := by
        have h1 : p1 y22 ≤ p2 m1 - 1 := by omega
        have h2 : p1 y22 ≤ p1 y11 := hp11_1_lb (p1 y22) hp22_1_le_n1 h1
        omega
      have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 h_11
      exact case1_u3_eps_of_y11_gt n m1 m2 y01 y02 y11 y22 hdom hNo hy11_mem a b c ha hb hc
        ha_eq hb_eq hc_eq hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 _hm2_2 hm2_3 hm2_23
        hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_le hp02_3
        hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3 hp11_gt
        hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_ge hp22_2_le hp22_3 eval00 h_11 h_22 h_01 h_02
    · have hm1_gt : p3 m1 ≥ p2 m1 + 1 := by omega
      have hp22_2ge : p2 y22 ≥ p2 m1 := hp22_2_lb (p2 m1) (by omega) (by omega)
      have hb1 : b = 1 := by omega
      have hp11_3eq : p3 y11 = p3 m1 - 1 := by omega
      have hnc3_eq : n.c3 = p3 m1 - p2 m1 := by omega
      have hy01_3eq : p3 y01 = p3 m1 := by omega
      let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)]
      let D2 := (basisDiffs n m1 m2 S).filter (fun d => decide (¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0)))
      let L2 := D2.map (fun d => (d.1, d.2.2))
      rcases feas_2d_pos_or_obs L2 with ⟨u1, u3, hu1, hu3, hpos⟩ | ⟨q, hq, hq1, hq2⟩ | ⟨q1, hq1_mem, q2, hq2_mem, h1p, h1n, h2n, h2p, hcr⟩
      · refine slice_lex_u2_eps n m1 m2 S hdom u1 u3 hu1 ?_
        intro d hd hnot
        exact hpos (d.1, d.2.2) (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hnot]⟩, rfl⟩)
      · exfalso
        rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
        have hd_flt := List.mem_filter.mp hd
        rcases (mem_basisDiffs n m1 m2 S d).mp hd_flt.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
        dsimp only at hq1 hq2
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · have ⟨hza, hzb, hzc⟩ := eval00 z hz
          rcases hm with rfl | rfl <;> omega
        · rw [h_11] at hz; rcases Option.some.inj hz with rfl
          rcases hm with rfl | rfl <;> omega
        · rw [h_22] at hz; rcases Option.some.inj hz with rfl
          rcases hm with rfl | rfl <;> omega
        · rw [h_01] at hz; rcases Option.some.inj hz with rfl
          rcases hm with rfl | rfl <;> omega
        · rw [h_02] at hz; rcases Option.some.inj hz with rfl
          rcases hm with rfl | rfl <;> omega
      · exfalso
        rcases List.mem_map.mp hq1_mem with ⟨d1, hd1, rfl⟩
        rcases List.mem_map.mp hq2_mem with ⟨d2, hd2, rfl⟩
        rcases (mem_basisDiffs n m1 m2 S d1).mp (List.mem_filter.mp hd1).1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
        rcases (mem_basisDiffs n m1 m2 S d2).mp (List.mem_filter.mp hd2).1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
        dsimp only at h1p h1n h2n h2p hcr
        have hzA_mem : zA ∈ candYmax n m1 m2 :=
          candYij_mem_candYmax n m1 m2 pA.1 pA.2 (by simp [S] at hpAS; rcases hpAS with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by simp [S] at hpAS; rcases hpAS with rfl | rfl | rfl | rfl | rfl <;> simp) zA hzA
        have hzA_00 : pA = (0, 0) := by
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmA hpAS
          rcases hpAS with rfl | rfl | rfl | rfl | rfl
          · rfl
          · rw [h_11] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
          · rw [h_22] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
          · rw [h_01] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
          · rw [h_02] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
        subst hzA_00
        have ⟨hzAa, hzAb, hzAc⟩ := eval00 zA hzA
        have hzA_3gt : p3 zA ≥ p3 m1 + 1 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
          rcases hmA with rfl | rfl <;> omega
        by_cases hzA_m2 : p3 zA ≥ p3 m2 + 1
        · exact no2Psum_elim n m1 m2 m1 m2 zA y22 hNo (by simp) (by simp) hzA_mem hy22_mem
            (by omega) (by omega) (by omega)
        · have hzA_3eq : p3 zA = p3 m2 := by omega
          have hzA_2eq : p2 zA = p2 m2 := by omega
          have hmA_eq : mA = m1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
            rcases hmA with rfl | rfl
            · rfl
            · omega
          subst mA
          have hd1_1 : p1 m1 - p1 zA = a + 1 := by omega
          have hd1_3 : p3 m1 - p3 zA = -1 := by omega
          rw [hd1_1, hd1_3] at hcr
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmB hpBS
          have hp22_ge_ap1 : p1 y22 ≥ p1 m1 + a + 1 := by
            rcases hpBS with rfl | rfl | rfl | rfl | rfl
            · have ⟨hzBa, _, hzBc⟩ := eval00 zB hzB
              rcases hmB with hmB | hmB <;> rw [hmB] at h2n <;> omega
            · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
              have h11_le_22 : p1 y11 ≤ p1 y22 := hp22_1_lb (p1 y11) hp11_1_le_n1 (by omega)
              rcases hmB with hmB | hmB <;> rw [hmB] at h2p hcr
              · rw [show p3 m1 - p3 y11 = 1 by omega, Int.mul_one] at hcr; omega
              · have hm : (a + 1) * (2 : Int) ≤ (a + 1) * (p3 m2 - p3 y11) :=
                  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                omega
            · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
              rcases hmB with hmB | hmB <;> rw [hmB] at h2p hcr
              · rw [show p3 m1 - p3 y22 = 1 by omega, Int.mul_one] at hcr; omega
              · have hm : (a + 1) * (2 : Int) ≤ (a + 1) * (p3 m2 - p3 y22) :=
                  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                omega
            · rw [h_01] at hzB; rcases Option.some.inj hzB with rfl
              rcases hmB with hmB | hmB <;> rw [hmB] at h2n h2p hcr
              · omega
              · have hm : (a + 1) * (1 : Int) ≤ (a + 1) * (p3 m2 - p3 y01) :=
                  Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
                rw [Int.mul_one] at hm; omega
            · rw [h_02] at hzB; rcases Option.some.inj hzB with rfl
              rcases hmB with hmB | hmB <;> rw [hmB] at h2n h2p hcr
              · omega
              · rw [show p3 m2 - p3 y02 = 1 by omega, Int.mul_one] at hcr; omega
          exact no2Psum_elim n m1 m2 m1 m1 zA y22 hNo (by simp) (by simp) hzA_mem hy22_mem
            (by omega) (by omega) (by omega)

private theorem case1_slice_00_L3 (n m1 m2 y00 y01 y02 y11 y22 : Vec3)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hNo : No2PsumObs n m1 m2)
    (hy00_mem : y00 ∈ candYmax n m1 m2) (hy01_mem : y01 ∈ candYmax n m1 m2) (hy02_mem : y02 ∈ candYmax n m1 m2)
    (hy11_mem : y11 ∈ candYmax n m1 m2) (hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp00_1 : p1 y00 = p1 m2 - 1) (hp00_2 : p2 y00 = p1 m2 - 1 + n.c2) (hp00_3 : p3 y00 = p1 m2 - 1 + n.c2 + n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_2_le : p2 y02 ≤ p3 m2 - 1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (_hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int)) (hp11_12 : p1 y11 ≤ p2 m1 - 1)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (_hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (hq1 : (p1 m1 - p1 y00) * b + (p2 m1 - p2 y00) * a ≤ 0)
    (hq2 : (p1 m1 - p1 y00) * c + (p3 m1 - p3 y00) * a ≤ 0)
    (h_00 : candYij n m1 m2 0 0 = some y00) (h_11 : candYij n m1 m2 1 1 = some y11)
    (h_22 : candYij n m1 m2 2 2 = some y22) (h_01 : candYij n m1 m2 0 1 = some y01)
    (h_02 : candYij n m1 m2 0 2 = some y02) :
    Weighted n m1 m2 ∨
    ((p1 y22 ≥ p1 m1 ∧ p2 y22 ≥ p2 m1) ∨
     (p2 y02 ≥ p2 m2 + (if a = 1 then 1 else 0))) := by
  have hy00_2gt : p2 y00 ≥ p2 m2 + 1 := by
    have := (lin_mul_ge_a_le_zero ha hb hq1).2 (by omega : p1 m1 - p1 y00 > a); omega
  have hy00_3gt : p3 y00 ≥ p3 m2 + 1 := by
    have := (lin_mul_ge_a_le_zero ha hc hq2).2 (by omega : p1 m1 - p1 y00 > a); omega
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)]
  let D3 := (basisDiffs n m1 m2 S).filter (fun d => decide (¬ (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 > 0)))
  let L3 := D3.map (fun d => (d.1, d.2.1))
  rcases feas_2d_pos_or_obs L3 with ⟨u1, u2, hu1, hu2, hpos⟩ | hobs3
  · left
    refine slice_lex_u3_eps n m1 m2 S hdom u1 u2 hu1 hu2 ?_
    intro d hd hnot
    exact hpos (d.1, d.2.1) (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hnot]⟩, rfl⟩)
  · right
    apply Classical.byContradiction; intro hnot3
    have hy22_not : ¬ (p1 y22 ≥ p1 m1 ∧ p2 y22 ≥ p2 m1) := fun h => hnot3 (Or.inl h)
    have hy02_le : p2 y02 ≤ p2 m2 - (if a = 1 then 0 else 1) := by
      by_cases ha1 : a = 1
      · simp [ha1] at hnot3 ⊢; omega
      · simp [ha1] at hnot3 ⊢; omega
    have ha_kill : a ≥ 2 → p2 y02 ≤ p2 m2 - 1 → False := by
      intro ha2 hle
      have : p3 m2 = p2 m2 := by
        apply Classical.byContradiction; intro hne
        have : p2 y02 ≥ p2 m2 := hp02_2_lb (p2 m2) (by omega) (by omega)
        omega
      have : p2 y02 ≥ p2 m2 - 1 := hp02_2_lb (p2 m2 - 1) (by omega) (by omega)
      exact no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem
        (by omega) (by omega) (by omega)
    by_cases ha2 : a ≥ 2
    · exact ha_kill ha2 (by simp [show a ≠ 1 by omega] at hy02_le; exact hy02_le)
    · have ha1 : a = 1 := by omega
      have hy00_2b : p2 y00 ≥ p2 m2 + b := by
        have h2b : (p1 m1 - p1 y00) * b = 2 * b := by rw [show p1 m1 - p1 y00 = 2 by omega]
        rw [ha1, Int.mul_one, h2b] at hq1; omega
      have hy00_3c : p3 y00 ≥ p3 m2 + c := by
        have h2c : (p1 m1 - p1 y00) * c = 2 * c := by rw [show p1 m1 - p1 y00 = 2 by omega]
        rw [ha1, Int.mul_one, h2c] at hq2; omega
      have hy02_le1 : p2 y02 ≤ p2 m2 := by simp [ha1] at hy02_le; exact hy02_le
      have hp3m2_le1 : p3 m2 ≤ p2 m2 + 1 := by
        apply Classical.byContradiction; intro hgt
        have : p2 y02 ≥ p2 m2 + 1 := hp02_2_lb (p2 m2 + 1) (by omega) (by omega)
        omega
      rcases hobs3 with ⟨q, hq, hq1_le, hq2_le⟩ | ⟨q1, hq1_mem, q2, hq2_mem, h1p, h1n, h2n, h2p, hcr⟩
      · rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
        have hd_flt := List.mem_filter.mp hd
        have hd_not : ¬ (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 > 0) := by
          have := hd_flt.2; simp only [decide_eq_true_eq] at this; exact this
        rcases (mem_basisDiffs n m1 m2 S d).mp hd_flt.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
        dsimp only at hq1_le hq2_le hd_not
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm hpS
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · rw [h_00] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
        · rw [h_11] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
        · rw [h_22] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
        · rw [h_01] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
        · rw [h_02] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
      · rcases List.mem_map.mp hq1_mem with ⟨d1, hd1, rfl⟩
        rcases List.mem_map.mp hq2_mem with ⟨d2, hd2, rfl⟩
        rcases (mem_basisDiffs n m1 m2 S d1).mp (List.mem_filter.mp hd1).1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
        rcases (mem_basisDiffs n m1 m2 S d2).mp (List.mem_filter.mp hd2).1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
        dsimp only at h1p h1n h2n h2p hcr
        have hzA_00 : pA = (0, 0) ∨ (m1 = mA ∧ pA = (0, 1)) ∨ (m1 = mA ∧ pA = (0, 2)) := by
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmA hpAS
          rcases hpAS with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · rw [h_11] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with rfl | rfl <;> omega
          · rw [h_22] at hzA; rcases Option.some.inj hzA with rfl
            rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at h1p h1n
            · have : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega); omega
            · have : p1 y22 ≥ p1 m2 := hp22_1_lb (p1 m2) (by omega) (by omega); omega
          · rw [h_01] at hzA; rcases Option.some.inj hzA with rfl
            rcases hmA with hmA_eq | hmA_eq
            · exact Or.inr (Or.inl ⟨hmA_eq.symm, rfl⟩)
            · rw [hmA_eq] at h1p h1n; omega
          · rw [h_02] at hzA; rcases Option.some.inj hzA with rfl
            rcases hmA with hmA_eq | hmA_eq
            · exact Or.inr (Or.inr ⟨hmA_eq.symm, rfl⟩)
            · rw [hmA_eq] at h1p h1n; omega
        have hzB_11_22 : (pB = (1, 1) ∧ ((m1 = mB ∧ p1 y11 ≥ p1 m1 + 1) ∨ (m2 = mB ∧ p1 y11 ≥ p1 m1))) ∨
                         (pB = (2, 2) ∧ ((m1 = mB ∧ p1 y22 ≥ p1 m1 + 1) ∨ (m2 = mB ∧ p1 y22 ≥ p1 m1))) := by
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmB hpBS
          rcases hpBS with rfl | rfl | rfl | rfl | rfl
          · rw [h_00] at hzB; rcases Option.some.inj hzB with rfl; rcases hmB with rfl | rfl <;> omega
          · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
            rcases hmB with rfl | rfl
            · exact Or.inl ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩
            · exact Or.inl ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
          · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
            rcases hmB with rfl | rfl
            · exact Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩
            · exact Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
          · rw [h_01] at hzB; rcases Option.some.inj hzB with rfl; rcases hmB with rfl | rfl <;> omega
          · rw [h_02] at hzB; rcases Option.some.inj hzB with rfl; rcases hmB with rfl | rfl <;> omega
        have hp22_n_ge : ¬ (p1 y22 ≥ p1 m1 ∧ p2 y22 ≥ p2 m1) → p2 y22 ≤ p2 m1 - 1 := by
          intro _; apply Classical.byContradiction; intro hge
          have hp2ge : p2 y22 ≥ p2 m1 := by omega
          have hp1ge : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega)
          exact hy22_not ⟨hp1ge, hp2ge⟩
        rcases hzA_00 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [h_00] at hzA; rcases Option.some.inj hzA with rfl
          rcases hzB_11_22 with ⟨rfl, h11⟩ | ⟨rfl, h22⟩
          · by_cases h1ge : p1 y11 ≥ p1 m1 + 1
            · exact no2Psum_elim n m1 m2 m1 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                (by omega) (by omega) (by omega)
            · rcases h11 with ⟨rfl, h11'⟩ | ⟨rfl, h11'⟩
              · omega
              · have hp1eq : p1 y11 = p1 m1 := by omega
                rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
                have hcr' : (-(p2 m1 - p2 y00)) * (-(p1 m2 - p1 y11)) ≥ (p1 m1 - p1 y00) * (p2 m2 - p2 y11) ∨
                            (-(p2 m2 - p2 y00)) * (-(p1 m2 - p1 y11)) ≥ (p1 m2 - p1 y00) * (p2 m2 - p2 y11) := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
                  rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hcr
                  · exact Or.inl hcr
                  · exact Or.inr hcr
                have hy00_ge : p2 y00 ≥ p2 m2 + b + 1 := by
                  rcases hcr' with h | h
                  · have t1 : p1 m1 - p1 y00 = 2 := by omega
                    have t2 : -(p1 m2 - p1 y11) = 1 := by omega
                    have t3 : p2 m2 - p2 y11 = b + 1 := by omega
                    rw [t1, t2, t3, Int.mul_one] at h; omega
                  · have t1 : p1 m2 - p1 y00 = 1 := by omega
                    have t2 : -(p1 m2 - p1 y11) = 1 := by omega
                    have t3 : p2 m2 - p2 y11 = b + 1 := by omega
                    rw [t1, t2, t3, Int.mul_one, Int.one_mul] at h; omega
                exact no2Psum_elim n m1 m2 m2 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                  (by omega) (by omega) (by omega)
          · have hp22_2le : p2 y22 ≤ p2 m1 - 1 := by
              apply Classical.byContradiction; intro hge
              have hp2ge : p2 y22 ≥ p2 m1 := by omega
              have hp1ge : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega)
              exact hy22_not ⟨hp1ge, hp2ge⟩
            have hp22_2eq : p2 y22 = p2 m1 - 1 := by omega
            by_cases h1ge : p1 y22 ≥ p1 m1 + 1
            · exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                (by omega) (by omega) (by omega)
            · rcases h22 with ⟨rfl, h22'⟩ | ⟨rfl, h22'⟩
              · omega
              · have hp1eq : p1 y22 = p1 m1 := by omega
                rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
                have hcr' : (-(p2 m1 - p2 y00)) * (-(p1 m2 - p1 y22)) ≥ (p1 m1 - p1 y00) * (p2 m2 - p2 y22) ∨
                            (-(p2 m2 - p2 y00)) * (-(p1 m2 - p1 y22)) ≥ (p1 m2 - p1 y00) * (p2 m2 - p2 y22) := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
                  rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hcr
                  · exact Or.inl hcr
                  · exact Or.inr hcr
                have hy00_ge : p2 y00 ≥ p2 m2 + b + 1 := by
                  rcases hcr' with h | h
                  · have t1 : p1 m1 - p1 y00 = 2 := by omega
                    have t2 : -(p1 m2 - p1 y22) = 1 := by omega
                    have t3 : p2 m2 - p2 y22 = b + 1 := by omega
                    rw [t1, t2, t3, Int.mul_one] at h; omega
                  · have t1 : p1 m2 - p1 y00 = 1 := by omega
                    have t2 : -(p1 m2 - p1 y22) = 1 := by omega
                    have t3 : p2 m2 - p2 y22 = b + 1 := by omega
                    rw [t1, t2, t3, Int.mul_one, Int.one_mul] at h; omega
                by_cases hle_cb : c ≤ b ∨ n.c3 ≥ 2
                · exact no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                    (by omega) (by omega) (by omega)
                · have hp11_ge_m1 : p1 y11 ≥ p1 m1 := hp11_1_lb (p1 m1) (by omega) (by omega)
                  exact no2Psum_elim n m1 m2 m2 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                    (by omega) (by omega) (by omega)
        · rw [h_01] at hzA; rcases Option.some.inj hzA with rfl
          have hb2 : b ≥ 2 := by omega
          have hd1_1 : p1 m1 - p1 y01 = 1 := by omega
          have hd1_2 : p2 m1 - p2 y01 = -(b - 1) := by omega
          rw [hd1_1, hd1_2] at hcr
          rcases hzB_11_22 with ⟨rfl, h11⟩ | ⟨rfl, h22⟩
          · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
            have h1ge : p1 y11 ≥ p1 m1 + 1 := by
              rcases h11 with ⟨rfl, h11'⟩ | ⟨rfl, h11'⟩
              · exact h11'
              · have htmp : (-(-(b - 1))) * (-(p1 m2 - p1 y11)) ≥ 1 * (p2 m2 - p2 y11) := hcr
                apply Classical.byContradiction; intro hle
                have hp1_le : p1 y11 = p1 m1 := by omega
                have h1p1 : -(p1 m2 - p1 y11) = 1 := by omega
                have : p2 m2 - p2 y11 = b + 1 := by omega
                rw [h1p1, Int.mul_one, Int.one_mul] at htmp
                omega
            exact no2Psum_elim n m1 m2 m1 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
              (by omega) (by omega) (by omega)
          · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
            have hp22_2le : p2 y22 ≤ p2 m1 - 1 := by
              apply Classical.byContradiction; intro hge
              have hp2ge : p2 y22 ≥ p2 m1 := by omega
              have hp1ge : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega)
              exact hy22_not ⟨hp1ge, hp2ge⟩
            have h1ge : p1 y22 ≥ p1 m1 + 1 := by
              rcases h22 with ⟨rfl, h22'⟩ | ⟨rfl, h22'⟩
              · exact h22'
              · have htmp : (-(-(b - 1))) * (-(p1 m2 - p1 y22)) ≥ 1 * (p2 m2 - p2 y22) := hcr
                apply Classical.byContradiction; intro hle
                have hp1_le : p1 y22 = p1 m1 := by omega
                have h1p1 : -(p1 m2 - p1 y22) = 1 := by omega
                have : p2 m2 - p2 y22 = b + 1 := by omega
                rw [h1p1, Int.mul_one, Int.one_mul] at htmp
                omega
            exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
              (by omega) (by omega) (by omega)
        · rw [h_02] at hzA; rcases Option.some.inj hzA with rfl
          have hy02_gt : p2 y02 ≥ p2 m1 + 1 := by omega
          have hd1_1 : p1 m1 - p1 y02 = 1 := by omega
          have h1_neg : p2 m1 - p2 y02 < 0 := by omega
          have h_k_le : -(p2 m1 - p2 y02) ≤ b := by omega
          rcases hzB_11_22 with ⟨rfl, h11⟩ | ⟨rfl, h22⟩
          · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
            have h1ge : p1 y11 ≥ p1 m1 + 1 := by
              rcases h11 with ⟨rfl, h11'⟩ | ⟨rfl, h11'⟩
              · exact h11'
              · apply Classical.byContradiction; intro hle
                have hp1_le : p1 y11 = p1 m1 := by omega
                have htmp : (-(p2 m1 - p2 y02)) * (-(p1 m2 - p1 y11)) ≥ (p1 m1 - p1 y02) * (p2 m2 - p2 y11) := hcr
                have : -(p1 m2 - p1 y11) = 1 := by omega
                have : p2 m2 - p2 y11 = b + 1 := by omega
                rw [hd1_1, this, Int.one_mul, ‹-(p1 m2 - p1 y11) = 1›, Int.mul_one] at htmp
                omega
            exact no2Psum_elim n m1 m2 m1 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
              (by omega) (by omega) (by omega)
          · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
            have hp22_2le : p2 y22 ≤ p2 m1 - 1 := by
              apply Classical.byContradiction; intro hge
              have hp2ge : p2 y22 ≥ p2 m1 := by omega
              have hp1ge : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega)
              exact hy22_not ⟨hp1ge, hp2ge⟩
            have h1ge : p1 y22 ≥ p1 m1 + 1 := by
              rcases h22 with ⟨rfl, h22'⟩ | ⟨rfl, h22'⟩
              · exact h22'
              · apply Classical.byContradiction; intro hle
                have hp1_le : p1 y22 = p1 m1 := by omega
                have htmp : (-(p2 m1 - p2 y02)) * (-(p1 m2 - p1 y22)) ≥ (p1 m1 - p1 y02) * (p2 m2 - p2 y22) := hcr
                have : -(p1 m2 - p1 y22) = 1 := by omega
                have : p2 m2 - p2 y22 = b + 1 := by omega
                rw [hd1_1, this, Int.one_mul, ‹-(p1 m2 - p1 y22) = 1›, Int.mul_one] at htmp
                omega
            exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
              (by omega) (by omega) (by omega)

private theorem case1_slice_00_L2 (n m1 m2 y00 y01 y02 y11 y22 : Vec3)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hNo : No2PsumObs n m1 m2)
    (hy00_mem : y00 ∈ candYmax n m1 m2) (hy01_mem : y01 ∈ candYmax n m1 m2) (hy02_mem : y02 ∈ candYmax n m1 m2)
    (hy11_mem : y11 ∈ candYmax n m1 m2) (hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp00_1 : p1 y00 = p1 m2 - 1) (hp00_2 : p2 y00 = p1 m2 - 1 + n.c2) (hp00_3 : p3 y00 = p1 m2 - 1 + n.c2 + n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_2_le : p2 y02 ≤ p3 m2 - 1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int)) (hp11_12 : p1 y11 ≤ p2 m1 - 1)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (_hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (hq1 : (p1 m1 - p1 y00) * b + (p2 m1 - p2 y00) * a ≤ 0)
    (hq2 : (p1 m1 - p1 y00) * c + (p3 m1 - p3 y00) * a ≤ 0)
    (h_00 : candYij n m1 m2 0 0 = some y00) (h_11 : candYij n m1 m2 1 1 = some y11)
    (h_22 : candYij n m1 m2 2 2 = some y22) (h_01 : candYij n m1 m2 0 1 = some y01)
    (h_02 : candYij n m1 m2 0 2 = some y02)
    (h_sum3 : (p1 y22 ≥ p1 m1 ∧ p2 y22 ≥ p2 m1) ∨
              (p2 y02 ≥ p2 m2 + (if a = 1 then 1 else 0))) :
    Weighted n m1 m2 := by
  have hy00_2gt : p2 y00 ≥ p2 m2 + 1 := by
    have := (lin_mul_ge_a_le_zero ha hb hq1).2 (by omega : p1 m1 - p1 y00 > a); omega
  have hy00_3gt : p3 y00 ≥ p3 m2 + 1 := by
    have := (lin_mul_ge_a_le_zero ha hc hq2).2 (by omega : p1 m1 - p1 y00 > a); omega
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)]
  let D2 := (basisDiffs n m1 m2 S).filter (fun d => decide (¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0)))
  let L2 := D2.map (fun d => (d.1, d.2.2))
  rcases feas_2d_pos_or_obs L2 with ⟨u1, u3, hu1, hu3, hpos⟩ | hobs2
  · refine slice_lex_u2_eps n m1 m2 S hdom u1 u3 hu1 ?_
    intro d hd hnot
    exact hpos (d.1, d.2.2) (List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hnot]⟩, rfl⟩)
  · by_cases ha2 : a ≥ 2
    · exfalso
      rcases h_sum3 with ⟨_, hp2ge⟩ | hp02_ge
      · have : p2 y02 ≥ p2 m2 - 1 := hp02_2_lb (p2 m2 - 1) (by omega) (by omega)
        exact no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem
          (by omega) (by omega) (by omega)
      · simp [show a ≠ 1 by omega] at hp02_ge
        exact no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem
          (by omega) (by omega) (by omega)
    · have ha1 : a = 1 := by omega
      have hy00_2b : p2 y00 ≥ p2 m2 + b := by
        have h2b : (p1 m1 - p1 y00) * b = 2 * b := by rw [show p1 m1 - p1 y00 = 2 by omega]
        rw [ha1, Int.mul_one, h2b] at hq1; omega
      have hy00_3c : p3 y00 ≥ p3 m2 + c := by
        have h2c : (p1 m1 - p1 y00) * c = 2 * c := by rw [show p1 m1 - p1 y00 = 2 by omega]
        rw [ha1, Int.mul_one, h2c] at hq2; omega
      have h_sum2 : (p1 y11 ≥ p1 m1 ∧ p3 y11 ≥ p3 m1 ∧ (p1 y11 ≥ p1 m1 + 1 ∨ p3 y11 ≥ p3 m1 + 1)) ∨
                    (p3 y01 ≥ p3 m2 + 1) := by
        apply Classical.byContradiction; intro hnot2
        have hy11_not : ¬ (p1 y11 ≥ p1 m1 ∧ p3 y11 ≥ p3 m1 ∧ (p1 y11 ≥ p1 m1 + 1 ∨ p3 y11 ≥ p3 m1 + 1)) :=
          fun h => hnot2 (Or.inl h)
        have hy01_3le : p3 y01 ≤ p3 m2 := by omega
        rcases hobs2 with ⟨q, hq, hq1_le, hq2_le⟩ | ⟨q1, hq1_mem, q2, hq2_mem, h1p, h1n, h2n, h2p, hcr⟩
        · rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
          have hd_flt := List.mem_filter.mp hd
          have hd_not : ¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0) := by
            have := hd_flt.2; simp only [decide_eq_true_eq] at this; exact this
          rcases (mem_basisDiffs n m1 m2 S d).mp hd_flt.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
          dsimp only at hq1_le hq2_le hd_not
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hm hpS
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · rw [h_00] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
          · rw [h_11] at hz; rcases Option.some.inj hz with rfl
            rcases hm with hm_eq | hm_eq <;> rw [hm_eq] at hq1_le hq2_le hd_not
            · by_cases heq : p1 y11 = p1 m1 ∧ p3 y11 = p3 m1
              · omega
              · exact hy11_not ⟨by omega, by omega, by omega⟩
            · omega
          · rw [h_22] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
          · rw [h_01] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
          · rw [h_02] at hz; rcases Option.some.inj hz with rfl; rcases hm with rfl | rfl <;> omega
        · rcases List.mem_map.mp hq1_mem with ⟨d1, hd1, rfl⟩
          rcases List.mem_map.mp hq2_mem with ⟨d2, hd2, rfl⟩
          rcases (mem_basisDiffs n m1 m2 S d1).mp (List.mem_filter.mp hd1).1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
          rcases (mem_basisDiffs n m1 m2 S d2).mp (List.mem_filter.mp hd2).1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
          dsimp only at h1p h1n h2n h2p hcr
          have hzB_11_22 : (pB = (1, 1) ∧ ((m1 = mB ∧ p1 y11 ≥ p1 m1 + 1) ∨ (m2 = mB ∧ p1 y11 ≥ p1 m1))) ∨
                           (pB = (2, 2) ∧ ((m1 = mB ∧ p1 y22 ≥ p1 m1 + 1) ∨ (m2 = mB ∧ p1 y22 ≥ p1 m1))) := by
            simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmB hpBS
            rcases hpBS with rfl | rfl | rfl | rfl | rfl
            · rw [h_00] at hzB; rcases Option.some.inj hzB with rfl; rcases hmB with rfl | rfl <;> omega
            · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
              rcases hmB with rfl | rfl; exact Or.inl ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩; exact Or.inl ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
            · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
              rcases hmB with rfl | rfl; exact Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩; exact Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
            · rw [h_01] at hzB; rcases Option.some.inj hzB with rfl; rcases hmB with rfl | rfl <;> omega
            · rw [h_02] at hzB; rcases Option.some.inj hzB with rfl; rcases hmB with rfl | rfl <;> omega
          have hzA_00_01_02 : pA = (0, 0) ∨ (m1 = mA ∧ pA = (0, 1)) ∨ (m1 = mA ∧ pA = (0, 2)) ∨
                              (m1 = mA ∧ pA = (1, 1) ∧ p1 m1 = p2 m1) := by
            simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hmA hpAS
            rcases hpAS with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · rw [h_11] at hzA; rcases Option.some.inj hzA with rfl
              rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at h1p h1n
              · have heq : p1 m1 = p2 m1 := by
                  apply Classical.byContradiction; intro hne
                  have : p1 y11 ≥ p1 m1 := hp11_1_lb (p1 m1) (by omega) (by omega)
                  omega
                exact Or.inr (Or.inr (Or.inr ⟨hmA_eq.symm, rfl, heq⟩))
              · have : p1 y11 ≥ p1 m2 := hp11_1_lb (p1 m2) (by omega) (by omega)
                omega
            · rw [h_22] at hzA; rcases Option.some.inj hzA with rfl; rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at h1p h1n <;> omega
            · rw [h_01] at hzA; rcases Option.some.inj hzA with rfl
              rcases hmA with hmA_eq | hmA_eq
              · exact Or.inr (Or.inl ⟨hmA_eq.symm, rfl⟩)
              · rw [hmA_eq] at h1p h1n; omega
            · rw [h_02] at hzA; rcases Option.some.inj hzA with rfl
              rcases hmA with hmA_eq | hmA_eq
              · exact Or.inr (Or.inr (Or.inl ⟨hmA_eq.symm, rfl⟩))
              · rw [hmA_eq] at h1p h1n; omega
          rcases hzA_00_01_02 with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hm1_p12⟩
          · rw [h_00] at hzA; rcases Option.some.inj hzA with rfl
            rcases hzB_11_22 with ⟨rfl, h11⟩ | ⟨rfl, h22⟩
            · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
              by_cases h1ge : p1 y11 ≥ p1 m1 + 1
              · exact no2Psum_elim n m1 m2 m1 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                  (by omega) (by omega) (by omega)
              · rcases h11 with ⟨rfl, h11'⟩ | ⟨rfl, h11'⟩
                · omega
                · have hp1eq : p1 y11 = p1 m1 := by omega
                  have hcr' : (-(p3 m1 - p3 y00)) * (-(p1 m2 - p1 y11)) ≥ (p1 m1 - p1 y00) * (p3 m2 - p3 y11) ∨
                              (-(p3 m2 - p3 y00)) * (-(p1 m2 - p1 y11)) ≥ (p1 m2 - p1 y00) * (p3 m2 - p3 y11) := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
                    rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hcr
                    · exact Or.inl hcr
                    · exact Or.inr hcr
                  by_cases hp3_le : p3 y11 ≤ p3 m1 - 1
                  · have hy00_ge : p3 y00 ≥ p3 m2 + c + 1 := by
                      rcases hcr' with h | h
                      · have t1 : p1 m1 - p1 y00 = 2 := by omega
                        have t2 : -(p1 m2 - p1 y11) = 1 := by omega
                        have t3 : p3 m2 - p3 y11 ≥ c + 1 := by omega
                        have : (2 : Int) * (c + 1) ≤ 2 * (p3 m2 - p3 y11) := Int.mul_le_mul_of_nonneg_left t3 (by omega)
                        rw [t1, t2, Int.mul_one] at h; omega
                      · have t1 : p1 m2 - p1 y00 = 1 := by omega
                        have t2 : -(p1 m2 - p1 y11) = 1 := by omega
                        have t3 : p3 m2 - p3 y11 ≥ c + 1 := by omega
                        rw [t1, t2, Int.one_mul, Int.mul_one] at h; omega
                    by_cases hp22_2ge : p2 y22 ≥ p2 m1
                    · have hp22_1ge : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega)
                      exact no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                        (by omega) (by omega) (by omega)
                    · have hm1_eq : p3 m1 = p2 m1 := by
                        apply Classical.byContradiction; intro hne
                        have : p2 y22 ≥ p2 m1 := hp22_2_lb (p2 m1) (by omega) (by omega)
                        omega
                      have hnc3_0 : n.c3 = 0 := by omega
                      have hm2_eq : p3 m2 = p2 m2 := by omega
                      have hy00_2ge : p2 y00 ≥ p2 m2 + b + 1 := by omega
                      exact no2Psum_elim n m1 m2 m2 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                        (by omega) (by omega) (by omega)
                  · have hp3eq : p3 y11 = p3 m1 := by
                      apply Classical.byContradiction; intro hne
                      exact hy11_not ⟨by omega, by omega, by omega⟩
                    have hnc3_eq' : n.c3 = p3 m1 - p2 m1 + 1 := by omega
                    have hy00_ge_c : p3 y00 ≥ p3 m2 + c := by
                      rcases hcr' with h | h
                      · have t1 : p1 m1 - p1 y00 = 2 := by omega
                        have t2 : -(p1 m2 - p1 y11) = 1 := by omega
                        have t3 : p3 m2 - p3 y11 = c := by omega
                        rw [t1, t2, t3, Int.mul_one] at h; omega
                      · have t1 : p1 m2 - p1 y00 = 1 := by omega
                        have t2 : -(p1 m2 - p1 y11) = 1 := by omega
                        have t3 : p3 m2 - p3 y11 = c := by omega
                        rw [t1, t2, t3, Int.one_mul, Int.mul_one] at h; omega
                    by_cases hcb : c ≥ b + 1
                    · exact no2Psum_elim n m1 m2 m2 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                        (by omega) (by omega) (by omega)
                    · have hm1_gt23 : p3 m1 ≥ p2 m1 + 1 := by
                        apply Classical.byContradiction; intro hle23
                        have hm1_eq : p3 m1 = p2 m1 := by omega
                        have hm2_eq : p3 m2 = p2 m2 := by omega
                        rcases h_sum3 with ⟨_, hp2ge⟩ | hp02_ge
                        · omega
                        · simp [ha1] at hp02_ge; omega
                      have hp22_1ge : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega)
                      have hp22_2ge : p2 y22 ≥ p2 m1 := hp22_2_lb (p2 m1) (by omega) (by omega)
                      exact no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                        (by omega) (by omega) (by omega)
            · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
              by_cases h1ge : p1 y22 ≥ p1 m1 + 1
              · exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                  (by omega) (by omega) (by omega)
              · rcases h22 with ⟨rfl, h22'⟩ | ⟨rfl, h22'⟩
                · omega
                · have hp1eq : p1 y22 = p1 m1 := by omega
                  have hcr' : (-(p3 m1 - p3 y00)) * (-(p1 m2 - p1 y22)) ≥ (p1 m1 - p1 y00) * (p3 m2 - p3 y22) ∨
                              (-(p3 m2 - p3 y00)) * (-(p1 m2 - p1 y22)) ≥ (p1 m2 - p1 y00) * (p3 m2 - p3 y22) := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
                    rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hcr
                    · exact Or.inl hcr
                    · exact Or.inr hcr
                  have hy00_ge : p3 y00 ≥ p3 m2 + c + 1 := by
                    rcases hcr' with h | h
                    · have t1 : p1 m1 - p1 y00 = 2 := by omega
                      have t2 : -(p1 m2 - p1 y22) = 1 := by omega
                      have t3 : p3 m2 - p3 y22 = c + 1 := by omega
                      rw [t1, t2, t3, Int.mul_one] at h; omega
                    · have t1 : p1 m2 - p1 y00 = 1 := by omega
                      have t2 : -(p1 m2 - p1 y22) = 1 := by omega
                      have t3 : p3 m2 - p3 y22 = c + 1 := by omega
                      rw [t1, t2, t3, Int.one_mul, Int.mul_one] at h; omega
                  by_cases hp22_2ge : p2 y22 ≥ p2 m1
                  · exact no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                      (by omega) (by omega) (by omega)
                  · have hm1_eq : p3 m1 = p2 m1 := by
                      apply Classical.byContradiction; intro hne
                      have : p2 y22 ≥ p2 m1 := hp22_2_lb (p2 m1) (by omega) (by omega)
                      omega
                    by_cases hm2_gt : p3 m2 ≥ p2 m2 + 1
                    · have hy00_2ge : p2 y00 ≥ p2 m2 + b + 1 := by omega
                      exact no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                        (by omega) (by omega) (by omega)
                    · rcases h_sum3 with ⟨_, hge2⟩ | hge02
                      · omega
                      · simp [ha1] at hge02; omega
          · rw [h_01] at hzA; rcases Option.some.inj hzA with rfl
            have h301 : -(p3 m1 - p3 y01) ≤ c := by omega
            have h_pos_c : -(p3 m1 - p3 y01) > 0 := by omega
            have hd1_1 : p1 m1 - p1 y01 = 1 := by omega
            rcases hzB_11_22 with ⟨rfl, h11⟩ | ⟨rfl, h22⟩
            · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
              have h1ge : p1 y11 ≥ p1 m1 + 1 := by
                rcases h11 with ⟨rfl, h11'⟩ | ⟨rfl, h11'⟩
                · exact h11'
                · apply Classical.byContradiction; intro hle
                  have hp1eq : p1 y11 = p1 m1 := by omega
                  have htmp : (-(p3 m1 - p3 y01)) * (-(p1 m2 - p1 y11)) ≥ (p1 m1 - p1 y01) * (p3 m2 - p3 y11) := hcr
                  have h1p1 : -(p1 m2 - p1 y11) = 1 := by omega
                  rw [hd1_1, Int.one_mul, h1p1, Int.mul_one] at htmp
                  by_cases hp3gt : p3 y11 ≥ p3 m1 + 1
                  · omega
                  · have hp3eq : p3 y11 = p3 m1 := by omega
                    have hbc_eq : b = c := by omega
                    have hnc3_eq' : n.c3 = p3 m1 - p2 m1 + 1 := by omega
                    have hm1_gt23 : p3 m1 ≥ p2 m1 + 1 := by
                      apply Classical.byContradiction; intro hle23
                      have hm1_eq : p3 m1 = p2 m1 := by omega
                      have hm2_eq : p3 m2 = p2 m2 := by omega
                      rcases h_sum3 with ⟨_, hp2ge⟩ | hp02_ge
                      · omega
                      · simp [ha1] at hp02_ge; omega
                    have hp22_1ge : p1 y22 ≥ p1 m1 := hp22_1_lb (p1 m1) (by omega) (by omega)
                    have hp22_2ge : p2 y22 ≥ p2 m1 := hp22_2_lb (p2 m1) (by omega) (by omega)
                    exact no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                      (by omega) (by omega) (by omega)
              exact no2Psum_elim n m1 m2 m1 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                (by omega) (by omega) (by omega)
            · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
              have h1ge : p1 y22 ≥ p1 m1 + 1 := by
                rcases h22 with ⟨rfl, h22'⟩ | ⟨rfl, h22'⟩
                · exact h22'
                · apply Classical.byContradiction; intro hle
                  have hp1eq : p1 y22 = p1 m1 := by omega
                  have htmp : (-(p3 m1 - p3 y01)) * (-(p1 m2 - p1 y22)) ≥ (p1 m1 - p1 y01) * (p3 m2 - p3 y22) := hcr
                  have : -(p1 m2 - p1 y22) = 1 := by omega
                  have : p3 m2 - p3 y22 = c + 1 := by omega
                  rw [hd1_1, Int.one_mul, ‹-(p1 m2 - p1 y22) = 1›, Int.mul_one] at htmp
                  omega
              exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                (by omega) (by omega) (by omega)
          · rw [h_02] at hzA; rcases Option.some.inj hzA with rfl
            have h302 : p3 m1 - p3 y02 = -(c - 1) := by omega
            have hd1_1 : p1 m1 - p1 y02 = 1 := by omega
            rw [hd1_1, h302] at hcr
            rcases hzB_11_22 with ⟨rfl, h11⟩ | ⟨rfl, h22⟩
            · rw [h_11] at hzB; rcases Option.some.inj hzB with rfl
              have h1ge : p1 y11 ≥ p1 m1 + 1 := by
                rcases h11 with ⟨rfl, h11'⟩ | ⟨rfl, h11'⟩
                · exact h11'
                · apply Classical.byContradiction; intro hle
                  have hp1eq : p1 y11 = p1 m1 := by omega
                  have htmp : (-(-(c - 1))) * (-(p1 m2 - p1 y11)) ≥ 1 * (p3 m2 - p3 y11) := hcr
                  have h1p1 : -(p1 m2 - p1 y11) = 1 := by omega
                  have : p3 m2 - p3 y11 ≥ c := by
                    apply Classical.byContradiction; intro hlt; have : p3 y11 ≥ p3 m1 + 1 := by omega
                    exact hy11_not ⟨by omega, by omega, by omega⟩
                  rw [h1p1, Int.mul_one, Int.one_mul] at htmp
                  omega
              exact no2Psum_elim n m1 m2 m1 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                (by omega) (by omega) (by omega)
            · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
              have h1ge : p1 y22 ≥ p1 m1 + 1 := by
                rcases h22 with ⟨rfl, h22'⟩ | ⟨rfl, h22'⟩
                · exact h22'
                · apply Classical.byContradiction; intro hle
                  have hp1eq : p1 y22 = p1 m1 := by omega
                  have htmp : (-(-(c - 1))) * (-(p1 m2 - p1 y22)) ≥ 1 * (p3 m2 - p3 y22) := hcr
                  have h1p1 : -(p1 m2 - p1 y22) = 1 := by omega
                  have : p3 m2 - p3 y22 = c + 1 := by omega
                  rw [h1p1, Int.mul_one, Int.one_mul] at htmp
                  omega
              exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                (by omega) (by omega) (by omega)
          · rw [h_11] at hzA; rcases Option.some.inj hzA with rfl
            have hp11_eq : p1 y11 = p1 m1 - 1 := by
              have : p1 y11 ≥ p1 m1 - 1 := hp11_1_lb (p1 m1 - 1) (by omega) (by omega)
              omega
            have hd1_1 : p1 m1 - p1 y11 = 1 := by omega
            have hp11_3gt : p3 y11 ≥ p3 m1 + 1 := by omega
            rcases hzB_11_22 with ⟨rfl, h11⟩ | ⟨rfl, h22⟩
            · rcases h11 with ⟨rfl, h11'⟩ | ⟨rfl, h11'⟩ <;> omega
            · rw [h_22] at hzB; rcases Option.some.inj hzB with rfl
              by_cases h1ge : p1 y22 ≥ p1 m1 + 1
              · exact no2Psum_elim n m1 m2 m1 m1 y11 y22 hNo (by simp) (by simp) hy11_mem hy22_mem
                  (by omega) (by omega) (by omega)
              · rcases h22 with ⟨rfl, h22'⟩ | ⟨rfl, h22'⟩
                · omega
                · have hp22_eq : p1 y22 = p1 m1 := by omega
                  have htmp : (-(p3 m1 - p3 y11)) * (-(p1 m2 - p1 y22)) ≥ (p1 m1 - p1 y11) * (p3 m2 - p3 y22) := hcr
                  have : -(p1 m2 - p1 y22) = 1 := by omega
                  have : p3 m2 - p3 y22 = c + 1 := by omega
                  rw [hd1_1, Int.one_mul, ‹-(p1 m2 - p1 y22) = 1›, Int.mul_one] at htmp
                  omega
      exfalso
      rcases h_sum3 with ⟨hp22_1ge, hp22_2ge⟩ | hp02_ge
      · rcases h_sum2 with ⟨hp11_1ge, hp11_3ge, hp11_strict⟩ | hp01_ge
        · by_cases hy00_3ge : p3 y00 ≥ p3 m2 + c + 1
          · exact no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
              (by omega) (by omega) (by omega)
          · have hy00_3eq : p3 y00 = p3 m2 + c := by omega
            by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
            · exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                (by omega) (by omega) (by omega)
            · have hp22_1eq : p1 y22 = p1 m1 := by omega
              have hp11_1le_22 : p1 y11 ≤ p1 y22 := hp22_1_lb (p1 y11) hp11_1_le_n1 (by omega)
              have hp11_1eq : p1 y11 = p1 m1 := by omega
              have hp11_3gt : p3 y11 ≥ p3 m1 + 1 := by omega
              have hc_gt_b : c ≥ b + 1 := by omega
              have hp02_ge : p2 y02 ≥ p2 m2 + 1 := hp02_2_lb (p2 m2 + 1) (by omega) (by omega)
              exact no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
                (by omega) (by omega) (by omega)
        · by_cases hy00_3ge : p3 y00 ≥ p3 m2 + c + 1
          · exact no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
              (by omega) (by omega) (by omega)
          · have hy00_3eq : p3 y00 = p3 m2 + c := by omega
            by_cases hp22_1gt : p1 y22 ≥ p1 m1 + 1
            · exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                (by omega) (by omega) (by omega)
            · have hp22_1eq : p1 y22 = p1 m1 := by omega
              have hc_gt_b : c ≥ b + 1 := by omega
              have hp02_ge : p2 y02 ≥ p2 m2 + 1 := hp02_2_lb (p2 m2 + 1) (by omega) (by omega)
              exact no2Psum_elim n m1 m2 m2 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
                (by omega) (by omega) (by omega)
      · simp [ha1] at hp02_ge
        rcases h_sum2 with ⟨hp11_1ge, hp11_3ge, hp11_strict⟩ | hp01_ge
        · by_cases hp11_3gt : p3 y11 ≥ p3 m1 + 1
          · exact no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
              (by omega) (by omega) (by omega)
          · have hp11_3eq : p3 y11 = p3 m1 := by omega
            have hp11_1gt : p1 y11 ≥ p1 m1 + 1 := by omega
            by_cases hy00_2gt' : p2 y00 ≥ p2 m2 + b + 1
            · exact no2Psum_elim n m1 m2 m2 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem
                (by omega) (by omega) (by omega)
            · have hy00_2eq : p2 y00 = p2 m2 + b := by omega
              have hnc3_eq : n.c3 = p3 m1 - p2 m1 + 1 := by omega
              have hy22_1ge : p1 y22 ≥ p1 m1 + 1 := hp22_1_lb (p1 m1 + 1) (by omega) (by omega)
              exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
                (by omega) (by omega) (by omega)
        · exact no2Psum_elim n m1 m2 m2 m2 y01 y02 hNo (by simp) (by simp) hy01_mem hy02_mem
            (by omega) (by omega) (by omega)

private theorem case1_slice_00 (n m1 m2 y00 y01 y02 y11 y22 : Vec3)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hNo : No2PsumObs n m1 m2)
    (hy00_mem : y00 ∈ candYmax n m1 m2) (hy01_mem : y01 ∈ candYmax n m1 m2) (hy02_mem : y02 ∈ candYmax n m1 m2)
    (hy11_mem : y11 ∈ candYmax n m1 m2) (hy22_mem : y22 ∈ candYmax n m1 m2)
    (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ha_eq : a = p1 m1 - p1 m2) (hb_eq : b = p2 m2 - p2 m1) (hc_eq : c = p3 m2 - p3 m1)
    (hm1_1 : p1 m1 ≤ (n.c1 : Int)) (hm1_12 : p1 m1 ≤ p2 m1) (hm1_23 : p2 m1 ≤ p3 m1) (hm1_3 : p3 m1 - p2 m1 ≤ n.c3)
    (hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int)) (_hm2_2 : p2 m2 - p1 m2 ≤ n.c2) (hm2_3 : p3 m2 - p2 m2 ≤ n.c3) (hm2_23 : p2 m2 ≤ p3 m2)
    (hp00_1 : p1 y00 = p1 m2 - 1) (hp00_2 : p2 y00 = p1 m2 - 1 + n.c2) (hp00_3 : p3 y00 = p1 m2 - 1 + n.c2 + n.c3)
    (hp01_1 : p1 y01 = p1 m1 - 1) (hp01_2 : p2 y01 = p2 m2 - 1) (hp01_3 : p3 y01 = p2 m2 - 1 + n.c3)
    (hp02_1 : p1 y02 = p1 m1 - 1)
    (hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02)
    (hp02_2_le : p2 y02 ≤ p3 m2 - 1) (hp02_3 : p3 y02 = p3 m2 - 1)
    (hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11)
    (hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int)) (hp11_12 : p1 y11 ≤ p2 m1 - 1)
    (hp11_2 : p2 y11 = p2 m1 - 1) (hp11_3 : p3 y11 = p2 m1 - 1 + n.c3)
    (hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int)) (hp22_12 : p1 y22 ≤ p2 y22)
    (hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22)
    (hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22)
    (hp22_2_ge : p2 y22 ≥ p2 m1 - 1) (hp22_2_le : p2 y22 ≤ p3 m1 - 1) (hp22_3 : p3 y22 = p3 m1 - 1)
    (hq1 : (p1 m1 - p1 y00) * b + (p2 m1 - p2 y00) * a ≤ 0)
    (hq2 : (p1 m1 - p1 y00) * c + (p3 m1 - p3 y00) * a ≤ 0)
    (h_00 : candYij n m1 m2 0 0 = some y00) (h_11 : candYij n m1 m2 1 1 = some y11)
    (h_22 : candYij n m1 m2 2 2 = some y22) (h_01 : candYij n m1 m2 0 1 = some y01)
    (h_02 : candYij n m1 m2 0 2 = some y02) :
    Weighted n m1 m2 := by
  rcases case1_slice_00_L3 n m1 m2 y00 y01 y02 y11 y22 hdom hNo hy00_mem hy01_mem hy02_mem hy11_mem hy22_mem
      a b c ha hb hc ha_eq hb_eq hc_eq hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 _hm2_2 hm2_3 hm2_23
      hp00_1 hp00_2 hp00_3 hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_2_le hp02_3
      hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3
      hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_lb hp22_2_ge hp22_2_le hp22_3
      hq1 hq2 h_00 h_11 h_22 h_01 h_02 with hw | h_sum3
  · exact hw
  · exact case1_slice_00_L2 n m1 m2 y00 y01 y02 y11 y22 hdom hNo hy00_mem hy01_mem hy02_mem hy11_mem hy22_mem
      a b c ha hb hc ha_eq hb_eq hc_eq hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 _hm2_2 hm2_3 hm2_23
      hp00_1 hp00_2 hp00_3 hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_2_le hp02_3
      hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3
      hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_lb hp22_2_ge hp22_2_le hp22_3
      hq1 hq2 h_00 h_11 h_22 h_01 h_02 h_sum3

theorem case1_weighted (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2) (hNo : No2PsumObs n m1 m2)
    (hdp2 : p2 m2 > p2 m1) (hdp3 : p3 m2 > p3 m1) : Weighted n m1 m2 := by
  have hdp1 : p1 m1 > p1 m2 := by
    rcases hv.2.2.2.2.2.2.2.2.2 with h | h <;> simp only [p1N, p2N, p1, p2] at * <;> omega
  have hdom := basis_case1_dom n m1 m2 hv hdp2 hdp3
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2)]
  have ⟨hm1a, hm1b, hm1c⟩ := hv.2.2.2.1
  have ⟨hm2a, hm2b, hm2c⟩ := hv.2.2.2.2.1
  have hm1_1 : p1 m1 ≤ (n.c1 : Int) := by simp only [p1]; omega
  have hm1_12 : p1 m1 ≤ p2 m1 := by simp only [p1, p2]; omega
  have hm1_23 : p2 m1 ≤ p3 m1 := by simp only [p2, p3]; omega
  have hm1_3 : p3 m1 - p2 m1 ≤ n.c3 := by simp only [p2, p3]; omega
  have hm2_12 : p2 m2 ≤ (n.c1 + n.c2 : Int) := by simp only [p2]; omega
  have hm2_2 : p2 m2 - p1 m2 ≤ n.c2 := by simp only [p1, p2]; omega
  have hm2_3 : p3 m2 - p2 m2 ≤ n.c3 := by simp only [p2, p3]; omega
  have hm2_23 : p2 m2 ≤ p3 m2 := by simp only [p2, p3]; omega
  have hp1m2_nn : (0 : Int) ≤ p1 m2 := by simp only [p1]; omega
  let a : Int := p1 m1 - p1 m2
  let b : Int := p2 m2 - p2 m1
  let c : Int := p3 m2 - p3 m1
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  let eval00 := eval_candY00 n m1 m2 hv hdp1
  obtain ⟨y11, h_11⟩ := candYij_isSome n m1 m2 1 1
    (by simp only [candBound, upperBound3]; omega)
    (by simp only [candBound, upperBound3]; omega)
    (by simp only [candBound, upperBound3]; omega)
  obtain ⟨y22, h_22⟩ := candYij_isSome n m1 m2 2 2
    (by simp only [candBound, upperBound3]; omega)
    (by simp only [candBound, upperBound3]; omega)
    (by simp only [candBound, upperBound3]; omega)
  obtain ⟨y01, h_01, hp01_1, hp01_2, hp01_3⟩ := eval_candY01 n m1 m2 hv hdp1 hdp2
  obtain ⟨y02, h_02⟩ := candYij_isSome n m1 m2 0 2
    (by simp only [candBound, upperBound3]; omega)
    (by simp only [candBound, upperBound3]; omega)
    (by simp only [candBound, upperBound3]; omega)
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 h_11
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 h_22
  have hy01_mem : y01 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 1 (by simp) (by simp) y01 h_01
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 h_02
  have hsp11 := maxVecUnder_eval_bounds n _ _ _ y11 h_11
  simp only [upperBound3] at hsp11
  have hp11_1_le_n1 : p1 y11 ≤ (n.c1 : Int) := by omega
  have hp11_12 : p1 y11 ≤ p2 m1 - 1 := by omega
  have hp11_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 y11 := fun _ _ _ => by omega
  have hp11_2 : p2 y11 = p2 m1 - 1 := by omega
  have hp11_3 : p3 y11 = p2 m1 - 1 + n.c3 := by omega
  have hsp22 := maxVecUnder_eval_bounds n _ _ _ y22 h_22
  simp only [upperBound3] at hsp22
  have hp22_1_le_n1 : p1 y22 ≤ (n.c1 : Int) := by omega
  have hp22_12 : p1 y22 ≤ p2 y22 := by omega
  have hp22_1_lb : ∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 y22 := fun _ _ _ => by omega
  have hp22_2_lb : ∀ k : Int, k ≤ (n.c1 + n.c2 : Int) → k ≤ p3 m1 - 1 → k ≤ p2 y22 := fun _ _ _ => by omega
  have hp22_2_ge : p2 y22 ≥ p2 m1 - 1 := by omega
  have hp22_2_le : p2 y22 ≤ p3 m1 - 1 := by omega
  have hp22_3 : p3 y22 = p3 m1 - 1 := by omega
  have hsp02 := maxVecUnder_eval_bounds n _ _ _ y02 h_02
  simp only [upperBound3] at hsp02
  have hp02_1 : p1 y02 = p1 m1 - 1 := by omega
  have hp02_2_lb : ∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 y02 := fun _ _ _ => by omega
  have hp02_2_le : p2 y02 ≤ p3 m2 - 1 := by omega
  have hp02_3 : p3 y02 = p3 m2 - 1 := by omega
  let qEntries : List ((Nat × Nat) × Vec3 × Int × Int) :=
    S.filterMap fun p =>
      (candYij n m1 m2 p.1 p.2).map fun z =>
        (p, z, (p1 m1 - p1 z) * b + (p2 m1 - p2 z) * a, (p1 m1 - p1 z) * c + (p3 m1 - p3 z) * a)
  let Q : List (Int × Int) := qEntries.map fun e => (e.2.2.1, e.2.2.2)
  rcases feas_2d_pos_or_obs Q with ⟨lam, mu, hlam, hmu, hpos⟩ | ⟨q, hq, hq1, hq2⟩ | ⟨q1, hq1_mem, q2, hq2_mem, h1p, h1n, h2n, h2p, _⟩
  · refine weighted_of_u_on_basis n m1 m2 S hdom (lam * b.toNat + mu * c.toNat) (lam * a.toNat) (mu * a.toNat)
      (Nat.add_pos_left (Nat.mul_pos hlam (by omega)) _) (Nat.mul_pos hlam (by omega)) ?_
    intro p hpS z hz m hm
    have he_mem : (p, z, (p1 m1 - p1 z) * b + (p2 m1 - p2 z) * a, (p1 m1 - p1 z) * c + (p3 m1 - p3 z) * a) ∈ qEntries :=
      List.mem_filterMap.mpr ⟨p, hpS, by simp [hz]⟩
    have hqpos := hpos _ (List.mem_map.mpr ⟨_, he_mem, rfl⟩)
    dsimp only at hqpos
    have haN : ((a.toNat : Nat) : Int) = a := Int.toNat_of_nonneg (by omega)
    have hbN : ((b.toNat : Nat) : Int) = b := Int.toNat_of_nonneg (by omega)
    have hcN : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg (by omega)
    simp only [Int.natCast_add, Int.natCast_mul, haN, hbN, hcN]
    rw [case1_dot_split (p1 m - p1 z) (p2 m - p2 z) (p3 m - p3 z) (lam : Int) (mu : Int) a b c]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [Int.mul_comm (lam : Int) _, Int.mul_comm (mu : Int) _]
      exact hqpos
    · have ⟨e1, e2⟩ := case1_m2_q_eq a b c (p1 z) (p2 z) (p3 z) rfl rfl rfl
      rw [e1, e2, Int.mul_comm (lam : Int) _, Int.mul_comm (mu : Int) _]
      exact hqpos
  · rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
    rcases List.mem_filterMap.mp he with ⟨p, hpS, hmap⟩
    cases hopt : candYij n m1 m2 p.1 p.2 with
    | none => simp [hopt] at hmap
    | some z =>
      simp [hopt] at hmap
      rcases hmap with ⟨rfl, rfl, rfl⟩
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl
      · exact case1_slice_00 n m1 m2 z y01 y02 y11 y22 hdom hNo
          (candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) z hopt) hy01_mem hy02_mem hy11_mem hy22_mem
          a b c ha hb hc rfl rfl rfl hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 hm2_2 hm2_3 hm2_23
          (eval00 z hopt).1 (eval00 z hopt).2.1 (eval00 z hopt).2.2
          hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_2_le hp02_3
          hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3
          hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_lb hp22_2_ge hp22_2_le hp22_3 hq1 hq2 hopt h_11 h_22 h_01 h_02
      · rw [h_11] at hopt; rcases Option.some.inj hopt with rfl
        exact case1_slice_11 n m1 m2 y01 y02 y11 y22 hdom hNo hy01_mem hy02_mem hy11_mem hy22_mem
          a b c ha hb hc rfl rfl rfl hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 hm2_2 hm2_3 hm2_23
          hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_3
          hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3
          hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_ge hp22_2_le hp22_3 eval00 hq1 h_11 h_22 h_01 h_02
      · rw [h_22] at hopt; rcases Option.some.inj hopt with rfl
        exact case1_slice_22 n m1 m2 y01 y02 y11 y22 hdom hNo hy01_mem hy02_mem hy22_mem
          a b c ha hb hc rfl rfl rfl hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 hm2_2 hm2_3 hm2_23
          hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_2_le hp02_3
          hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3
          hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_ge hp22_2_lb hp22_2_le hp22_3 eval00 hq2 h_11 h_22 h_01 h_02
      · exfalso
        rw [h_01] at hopt; rcases Option.some.inj hopt with rfl
        exact case1_obs01' n m1 m2 y01 hNo hy01_mem a b c ha hb hc rfl rfl rfl hm1_3 hm2_3
          hp01_1 hp01_2 hp01_3 hq1
      · exfalso
        have hp02_2 : p2 y02 ≥ p2 m2 - 1 := hp02_2_lb (p2 m2 - 1) (by omega) (by omega)
        have hp02_2gt : p3 m2 ≥ p2 m2 + 1 → p2 y02 ≥ p2 m2 := fun _ => hp02_2_lb (p2 m2) (by omega) (by omega)
        rw [h_02] at hopt; rcases Option.some.inj hopt with rfl
        exact case1_obs_02_contra n m1 m2 y02 hNo hy02_mem a c ha hc rfl rfl (by omega) hm1_23 hm2_23
          hp02_1 hp02_2 hp02_2gt hp02_3 hq2
  · exfalso
    rcases List.mem_map.mp hq1_mem with ⟨e1, he1, rfl⟩
    rcases List.mem_filterMap.mp he1 with ⟨p1_, hp1S, hmap1⟩
    rcases List.mem_map.mp hq2_mem with ⟨e2, he2, rfl⟩
    rcases List.mem_filterMap.mp he2 with ⟨p2_, hp2S, hmap2⟩
    cases hopt1 : candYij n m1 m2 p1_.1 p1_.2 with
    | none => simp [hopt1] at hmap1
    | some z1 =>
      simp [hopt1] at hmap1
      rcases hmap1 with ⟨rfl, rfl, rfl⟩
      cases hopt2 : candYij n m1 m2 p2_.1 p2_.2 with
      | none => simp [hopt2] at hmap2
      | some z2 =>
        simp [hopt2] at hmap2
        rcases hmap2 with ⟨rfl, rfl, rfl⟩
        have hz1_mem : z1 ∈ candYmax n m1 m2 := by
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp1S
          exact candYij_mem_candYmax n m1 m2 p1_.1 p1_.2 (by rcases hp1S with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by rcases hp1S with rfl | rfl | rfl | rfl | rfl <;> simp) z1 hopt1
        have hz2_mem : z2 ∈ candYmax n m1 m2 := by
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp2S
          exact candYij_mem_candYmax n m1 m2 p2_.1 p2_.2 (by rcases hp2S with rfl | rfl | rfl | rfl | rfl <;> simp)
            (by rcases hp2S with rfl | rfl | rfl | rfl | rfl <;> simp) z2 hopt2
        have hz1_eq : ∀ y, p1_ ≠ (0, 0) → candYij n m1 m2 p1_.1 p1_.2 = some y → z1 = y := by
          intro y _ hy; rw [hopt1] at hy; injection hy
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp2S
        rcases hp2S with rfl | rfl | rfl | rfl | rfl
        · exact case1_pair_00 n m1 m2 z2 y01 y02 y11 y22 hNo hz2_mem hy01_mem hy02_mem hy11_mem
            a b c ha hb hc rfl rfl rfl hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 hm2_2 hm2_3 hm2_23
            hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_3
            hp11_1_lb hp11_2 hp11_3 hp22_1_le_n1 hp22_12 hp22_2_lb hp22_2_ge hp22_2_le hp22_3
            (eval00 z2 hopt2).1 (eval00 z2 hopt2).2.1 (eval00 z2 hopt2).2.2
            h2n h2p p1_ hp1S z1 h1p h1n hz1_eq (fun heq => by subst heq; exact hopt1) hopt2 h_11 h_22 h_01 h_02
        · rw [h_11] at hopt2; rcases Option.some.inj hopt2 with rfl
          exact case1_obs11' n m1 m2 y01 y11 hNo hy01_mem hy11_mem a b c ha hb hc rfl hm1_3
            hp01_1 hp01_2 hp01_3 hp11_2 hp11_3 h2n h2p
        · rw [h_22] at hopt2; rcases Option.some.inj hopt2 with rfl
          exact case1_pair_22 n m1 m2 y01 y02 y11 y22 hNo hy01_mem hy02_mem hy11_mem hy22_mem
            a b c ha hb hc rfl rfl rfl hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 hm2_2 hm2_3 hm2_23
            hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_2_le hp02_3
            hp11_1_lb hp11_1_le_n1 hp11_12 hp11_2 hp11_3
            hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_lb hp22_2_ge hp22_2_le hp22_3
            h2n h2p p1_ hp1S z1 h1p h1n (fun heq => by subst heq; exact eval00 z1 hopt1) hz1_mem hz1_eq h_11 h_22 h_01 h_02
        · rw [h_01] at hopt2; rcases Option.some.inj hopt2 with rfl
          exact case1_obs01' n m1 m2 y01 hNo hy01_mem a b c ha hb hc rfl rfl rfl hm1_3 hm2_3
            hp01_1 hp01_2 hp01_3 (Int.le_of_lt h2n)
        · rw [h_02] at hopt2; rcases Option.some.inj hopt2 with rfl
          exact case1_pair_02 n m1 m2 y01 y02 y11 y22 hNo hy01_mem hy02_mem hy11_mem hy22_mem
            a b c ha hb hc rfl rfl rfl hm1_1 hm1_12 hm1_23 hm1_3 hm2_12 hm2_2 hm2_3 hm2_23
            hp01_1 hp01_2 hp01_3 hp02_1 hp02_2_lb hp02_2_le hp02_3
            hp11_1_lb hp11_2 hp11_3 hp22_1_le_n1 hp22_12 hp22_1_lb hp22_2_lb hp22_2_ge hp22_2_le hp22_3
            h2n h2p p1_ hp1S z1 h1p h1n (fun heq => by subst heq; exact eval00 z1 hopt1) hz1_mem hz1_eq h_11 h_22 h_01 h_02

private theorem candYij_eval_00 (n m1 m2 z : Vec3)
    (hm1 : InBox n m1) (hm2 : InBox n m2) (hp1 : p1 m2 ≤ p1 m1)
    (hz : candYij n m1 m2 0 0 = some z) :
    InBox n z ∧ p1 z = p1 m2 - 1 ∧ p2 z = p1 m2 - 1 + n.c2 ∧ p3 z = p1 m2 - 1 + n.c2 + n.c3 := by
  have hb := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hb
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have h1 : p1 m2 ≤ (n.c1 : Int) := by simp only [p1]; omega
  refine ⟨hb.1, ?_, ?_, ?_⟩
  · have := hb.2.1; omega
  · have := hb.2.2.1; omega
  · have := hb.2.2.2; omega

private theorem candYij_eval_11 (n m1 m2 z : Vec3)
    (_hm1 : InBox n m1) (hm2 : InBox n m2) (hp2 : p2 m2 ≤ p2 m1)
    (hz : candYij n m1 m2 1 1 = some z) :
    InBox n z ∧
    (∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m2 - 1 → k ≤ p1 z) ∧
    p1 z ≤ (n.c1 : Int) ∧ p1 z ≤ p2 m2 - 1 ∧
    p2 z = p2 m2 - 1 ∧ p3 z = p2 m2 - 1 + n.c3 := by
  have hb := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hb
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have h12 : p2 m2 ≤ (n.c1 : Int) + n.c2 := by simp only [p2]; omega
  refine ⟨hb.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2; have := hb.2.1; omega
  · have := hb.2.1; omega
  · have := hb.2.1; omega
  · have := hb.2.2.1; omega
  · have := hb.2.2.2; omega

private theorem candYij_eval_22 (n m1 m2 z : Vec3)
    (hm1 : InBox n m1) (hp3 : p3 m1 < p3 m2)
    (hz : candYij n m1 m2 2 2 = some z) :
    InBox n z ∧
    (∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p3 m1 - 1 → k ≤ p1 z) ∧
    p1 z ≤ (n.c1 : Int) ∧ p1 z ≤ p3 m1 - 1 ∧
    (∀ k : Int, k ≤ (n.c1 : Int) + n.c2 → k ≤ p3 m1 - 1 → k ≤ p2 z) ∧
    p2 z ≤ (n.c1 : Int) + n.c2 ∧ p2 z ≤ p3 m1 - 1 ∧
    p3 z = p3 m1 - 1 := by
  have hb := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hb
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have h123 : p3 m1 ≤ (n.c1 : Int) + n.c2 + n.c3 := by simp only [p3]; omega
  have hp1_le_p2 : p1 z ≤ p2 z := by simp only [p1, p2]; omega
  refine ⟨hb.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2; have := hb.2.1; omega
  · have := hb.2.1; omega
  · have := hb.2.2.1; omega
  · intro k hk1 hk2; have := hb.2.2.1; omega
  · have := hb.2.2.1; omega
  · have := hb.2.2.1; omega
  · have := hb.2.2.2; omega

private theorem candYij_eval_02 (n m1 m2 z : Vec3)
    (hm1 : InBox n m1) (hm2 : InBox n m2) (hp1 : p1 m2 ≤ p1 m1) (hp3 : p3 m1 < p3 m2)
    (hz : candYij n m1 m2 0 2 = some z) :
    InBox n z ∧
    p1 z = p1 m1 - 1 ∧
    (∀ k : Int, k ≤ p1 m1 - 1 + n.c2 → k ≤ p3 m2 - 1 → k ≤ p2 z) ∧
    p2 z ≤ p1 m1 - 1 + n.c2 ∧ p2 z ≤ p3 m2 - 1 ∧
    p3 z = p3 m2 - 1 := by
  have hb := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hb
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have h1 : p1 m1 ≤ (n.c1 : Int) := by simp only [p1]; omega
  have hp1_le_p3 : p1 m1 ≤ p3 m1 := by simp only [p1, p3]; omega
  have hp3_le_N : p3 m2 ≤ (n.c1 : Int) + n.c2 + n.c3 := by simp only [p3]; omega
  have hp3m2_ub : p3 m2 ≤ p1 m1 + n.c2 + n.c3 := by
    have : p1 m2 = (m2.c1 : Int) := rfl
    have : p1 m1 = (m1.c1 : Int) := rfl
    have : p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := rfl
    omega
  refine ⟨hb.1, ?_, ?_, ?_, ?_, ?_⟩
  · have := hb.2.1; omega
  · intro k hk1 hk2; have := hb.2.2.1; omega
  · have := hb.2.2.1; omega
  · have := hb.2.2.1; omega
  · have := hb.2.2.2; omega

private theorem candYij_eval_12 (n m1 m2 z : Vec3)
    (hm1 : InBox n m1) (hm2 : InBox n m2) (hp2 : p2 m2 ≤ p2 m1) (hp3 : p3 m1 < p3 m2)
    (hz : candYij n m1 m2 1 2 = some z) :
    InBox n z ∧
    (∀ k : Int, k ≤ (n.c1 : Int) → k ≤ p2 m1 - 1 → k ≤ p1 z) ∧
    p1 z ≤ (n.c1 : Int) ∧ p1 z ≤ p2 m1 - 1 ∧
    p2 z = p2 m1 - 1 ∧ p3 z = p3 m2 - 1 := by
  have hb := maxVecUnder_eval_bounds n _ _ _ z hz
  simp only [upperBound3] at hb
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have h12 : p2 m1 ≤ (n.c1 : Int) + n.c2 := by simp only [p2]; omega
  have hp2_le_p3 : p2 m1 ≤ p3 m1 := by simp only [p2, p3]; omega
  have hp3_le_N : p3 m2 ≤ (n.c1 : Int) + n.c2 + n.c3 := by simp only [p3]; omega
  have hp3m2_ub : p3 m2 ≤ p2 m1 + n.c3 := by
    have : p2 m2 = (m2.c1 : Int) + m2.c2 := rfl
    have : p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := rfl
    omega
  refine ⟨hb.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk2; have := hb.2.1; omega
  · have := hb.2.1; omega
  · have := hb.2.1; omega
  · have := hb.2.2.1; omega
  · have := hb.2.2.2; omega

private theorem candYij_isSome_22 (n m1 m2 : Vec3) (_hv : ValidT3R2 n m1 m2)
    (hp3_pos : p3 m1 ≥ 1) (hp3 : p3 m1 < p3 m2) :
    ∃ y, candYij n m1 m2 2 2 = some y := by
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  apply candYij_isSome
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega

private theorem candYij_isSome_02 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp1_pos : p1 m1 ≥ 1) (hp3 : p3 m1 < p3 m2) :
    ∃ y, candYij n m1 m2 0 2 = some y := by
  have hn1 : n.c1 > 0 := hv.1
  have hn2 : n.c2 > 0 := hv.2.1
  have hn3 : n.c3 > 0 := hv.2.2.1
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  apply candYij_isSome
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega

private theorem candYij_isSome_12 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp2_pos : p2 m1 ≥ 1) (hp3 : p3 m1 < p3 m2) :
    ∃ y, candYij n m1 m2 1 2 = some y := by
  have hn1 : n.c1 > 0 := hv.1
  have hn2 : n.c2 > 0 := hv.2.1
  have hn3 : n.c3 > 0 := hv.2.2.1
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  apply candYij_isSome
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega

private theorem candYij_isSome_00 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp1_le : p1 m2 ≤ p1 m1) (hp1_pos : p1 m2 ≥ 1) :
    ∃ y, candYij n m1 m2 0 0 = some y := by
  have hn1 : n.c1 > 0 := hv.1
  have hn2 : n.c2 > 0 := hv.2.1
  have hn3 : n.c3 > 0 := hv.2.2.1
  have hp_m2 : p1 m2 = (m2.c1 : Int) := rfl
  apply candYij_isSome
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega

private theorem candYij_isSome_11 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hp2_le : p2 m2 ≤ p2 m1) (hp2_pos : p2 m2 ≥ 1) :
    ∃ y, candYij n m1 m2 1 1 = some y := by
  have hn1 : n.c1 > 0 := hv.1
  have hn2 : n.c2 > 0 := hv.2.1
  have hn3 : n.c3 > 0 := hv.2.2.1
  have hp_m2 : p2 m2 = (m2.c1 : Int) + m2.c2 := rfl
  apply candYij_isSome
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega
  · simp only [candBound, upperBound3]; omega

private theorem case2a_branchA_all_nn_22_11 (m1 m2 y12 y22 zB : Vec3)
    (hp1_eq : p1 m1 = p1 m2) (hdp2 : p2 m2 < p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy22_3 : p3 y22 = p3 m1 - 1) (hy12_2 : p2 y12 = p2 m1 - 1) (hy12_3 : p3 y12 = p3 m2 - 1)
    (hp1_y12_ge : p1 y12 ≥ p1 m1) (_hp1_y22_ge : p1 y22 ≥ p1 m1)
    (_hp2_y22_or : p2 y22 ≥ p2 m1 ∨ p2 y22 ≥ p3 m1 - 1)
    (_hp1_zB_le2 : p1 zB ≤ p2 m2 - 1) (hp2_zB : p2 zB = p2 m2 - 1)
    (hp1zA : p1 y22 = p1 m1) (hp1zB : p1 zB = p1 m1)
    (mA mB : Vec3) (hmA : mA = m1 ∨ mA = m2) (hmB : mB = m1 ∨ mB = m2)
    (hA1 : p2 mA - p2 y22 ≤ -1) (_hA2 : p3 mA - p3 y22 > 0)
    (hB1 : p2 mB - p2 zB > 0) (hB2 : p3 mB - p3 zB < 0)
    (hcr : -(p2 mA - p2 y22) * -(p3 mB - p3 zB) ≥ (p2 mB - p2 zB) * (p3 mA - p3 y22))
    (h11_12_22 : ¬(p1 m1 + p1 m1 ≤ p1 y12 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y12 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y12 + p3 y22))
    (h11_11_22 : ¬(p1 m1 + p1 m1 ≤ p1 zB + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 zB + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 zB + p3 y22))
    (h12_11_22 : ¬(p1 m1 + p1 m2 ≤ p1 zB + p1 y22 ∧ p2 m1 + p2 m2 ≤ p2 zB + p2 y22 ∧ p3 m1 + p3 m2 ≤ p3 zB + p3 y22))
    (h22_11_12 : ¬(p1 m2 + p1 m2 ≤ p1 zB + p1 y12 ∧ p2 m2 + p2 m2 ≤ p2 zB + p2 y12 ∧ p3 m2 + p3 m2 ≤ p3 zB + p3 y12))
    (h_direct : ¬(p1 mA + p1 mB ≤ p1 y22 + p1 zB ∧ p2 mA + p2 mB ≤ p2 y22 + p2 zB ∧ p3 mA + p3 mB ≤ p3 y22 + p3 zB))
    (h_m2m2 : ¬(p1 m2 + p1 m2 ≤ p1 y22 + p1 zB ∧ p2 m2 + p2 m2 ≤ p2 y22 + p2 zB ∧ p3 m2 + p3 m2 ≤ p3 y22 + p3 zB))
    (h_m1m2 : ¬(p1 m1 + p1 m2 ≤ p1 y22 + p1 zB ∧ p2 m1 + p2 m2 ≤ p2 y22 + p2 zB ∧ p3 m1 + p3 m2 ≤ p3 y22 + p3 zB)) :
    False := by
  by_cases h_xle : -(p2 mA - p2 y22) ≤ p2 mB - p2 zB ∧ -(p3 mB - p3 zB) ≤ p3 mA - p3 y22
  · have h_lt : -(p2 mA - p2 y22) < p2 mB - p2 zB ∨ -(p3 mB - p3 zB) < p3 mA - p3 y22 := by
      apply Classical.byContradiction; intro hnot
      rcases hmA with hmA_eq | hmA_eq <;> rcases hmB with hmB_eq | hmB_eq <;>
        · rw [hmA_eq] at hA1 h_xle hnot h_direct; rw [hmB_eq] at hB1 hB2 h_xle hnot h_direct
          clear h11_12_22 h11_11_22 h12_11_22 h22_11_12 h_m2m2 h_m1m2 hcr; omega
    have hmul : (-(p2 mA - p2 y22)) * (-(p3 mB - p3 zB)) < (p2 mB - p2 zB) * (p3 mA - p3 y22) := by
      rcases h_lt with hlt1 | hlt2
      · exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hlt1 (by omega)) (Int.mul_le_mul_of_nonneg_left h_xle.2 (by omega))
      · exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right h_xle.1 (by omega)) (Int.mul_lt_mul_of_pos_left hlt2 (by omega))
    omega
  · rcases hmA with hmA_eq | hmA_eq
    · rcases hmB with hmB_eq | hmB_eq
      · rw [hmA_eq] at hA1 hcr h_direct h_xle; rw [hmB_eq] at hB1 hB2 hcr h_direct h_xle
        have hc_1 : p3 m2 - p3 m1 = 1 := by
          clear h11_11_22 h12_11_22 h22_11_12 h_m2m2 h_m1m2 h_direct h_xle hcr; omega
        by_cases hzB_gt : p3 zB ≥ p3 m1 + 2
        · clear h11_12_22 h11_11_22 h22_11_12 h_m2m2 h_m1m2 h_direct h_xle hcr hy12_2 hy12_3; omega
        · clear h11_12_22 h12_11_22 h22_11_12 h_m2m2 h_m1m2 hcr hy12_2 hy12_3; omega
      · rw [hmA_eq] at hA1 hcr h_direct h_xle; rw [hmB_eq] at hB1 hB2 hcr h_direct h_xle
        clear h11_12_22 h11_11_22 h22_11_12 h_m2m2 h_direct hcr hy12_2 hy12_3; omega
    · rcases hmB with hmB_eq | hmB_eq
      · rw [hmA_eq] at hA1 hcr h_direct h_xle; rw [hmB_eq] at hB1 hB2 hcr h_direct h_xle
        by_cases hp2_y22_ge : p2 y22 ≥ p2 m1 + 1
        · have hc_1 : p3 m2 - p3 m1 = 1 := by
            clear h11_11_22 h12_11_22 h22_11_12 h_m2m2 h_m1m2 h_direct h_xle hcr; omega
          have hzB_eq : p3 zB = p3 m1 + 1 := by
            clear h11_11_22 h12_11_22 h22_11_12 h_m2m2 h11_12_22 h_direct h_xle hcr hy12_2 hy12_3; omega
          have hB2_eq : p3 m1 - p3 zB = -1 := by omega
          have hA2_eq : p3 m2 - p3 y22 = 2 := by omega
          rw [hB2_eq, hA2_eq] at hcr
          clear h12_11_22 h22_11_12 h_m2m2 h_m1m2 h11_12_22 h_direct h_xle hy12_2 hy12_3; omega
        · have hzB_gt : p3 zB ≥ p3 m2 + 2 := by
            clear h11_11_22 h12_11_22 h22_11_12 h_m2m2 h_m1m2 h11_12_22 h_direct hcr hy12_2 hy12_3; omega
          have hzB_ub : p3 zB ≤ 2 * p3 m2 - p3 m1 := by
            clear h11_11_22 h12_11_22 h22_11_12 h_m1m2 h11_12_22 h_direct h_xle hcr hy12_2 hy12_3; omega
          by_cases hp2_diff1 : p2 m1 = p2 m2 + 1
          · have hA1_eq : p2 m2 - p2 y22 = -1 := by omega
            have hB1_eq : p2 m1 - p2 zB = 2 := by omega
            have hy1_eq : p3 m2 - p3 y22 = p3 m2 - p3 m1 + 1 := by omega
            rw [hA1_eq, hB1_eq, hy1_eq] at hcr
            clear h11_11_22 h12_11_22 h22_11_12 h_m2m2 h_m1m2 h11_12_22 h_direct h_xle hy12_2 hy12_3; omega
          · clear h11_11_22 h12_11_22 h_m2m2 h_m1m2 h11_12_22 h_direct h_xle hcr; omega
      · rw [hmA_eq] at hA1 hcr h_direct h_xle; rw [hmB_eq] at hB1 hB2 hcr h_direct h_xle
        by_cases hp2_y22_ge : p2 y22 ≥ p2 m1 + 1
        · have hc_1 : p3 m2 - p3 m1 = 1 := by
            clear h11_11_22 h12_11_22 h22_11_12 h_m2m2 h_m1m2 h_direct h_xle hcr; omega
          clear h11_11_22 h22_11_12 h_m2m2 h_m1m2 h11_12_22 h_direct h_xle hcr hy12_2 hy12_3; omega
        · by_cases hp2_y22_2 : p2 y22 ≥ p2 m2 + 2
          · clear h11_11_22 h12_11_22 h_m2m2 h_m1m2 h11_12_22 h_direct h_xle hcr; omega
          · clear h11_11_22 h12_11_22 h22_11_12 h11_12_22 h_m1m2 h_direct hcr hy12_2 hy12_3; omega

private theorem case2a_branchA_all_nn (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hp1_eq : p1 m1 = p1 m2) (hdp2 : p2 m2 < p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hall : ∀ d ∈ basisDiffs n m1 m2 [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)], d.1 ≥ 0)
    (y00 y22 y02 y12 : Vec3)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy12 : candYij n m1 m2 1 2 = some y12) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have hdp2_le : p2 m2 ≤ p2 m1 := by omega
  obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  obtain ⟨_, hy22_1_lb, hy22_1_le1, hy22_1_le3, hy22_2_lb, hy22_2_le2, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  obtain ⟨_, hy02_1, hy02_2_lb, hy02_2_le2, hy02_2_le3, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, hy12_1_le1, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2_le hdp3 hy12
  have hp1_y12_ge : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) (by simp only [p1]; omega) (by omega)
  have hp1_y22_ge : p1 y22 ≥ p1 m1 := hy22_1_lb (p1 m1) (by simp only [p1]; omega) (by omega)
  have hp2_y22_lb : p2 y22 ≥ min (p2 m1) (p3 m1 - 1) :=
    hy22_2_lb (min (p2 m1) (p3 m1 - 1)) (by simp only [p2]; omega) (by omega)
  clear hy22_1_lb hy22_2_lb hy02_2_lb hy12_1_lb
  let diffs0 := (basisDiffs n m1 m2 S).filter (fun d => decide (d.1 = 0))
  let L := diffs0.map (fun d => (d.2.1, d.2.2))
  rcases feas_2d_pos_nonneg_or_obs L with ⟨b, c, hb, hposL⟩ | ⟨q, hqL, hq1, hq2⟩ | ⟨qA, hqAL, qB, hqBL, hA1, hA2, hB1, hB2, hcr⟩
  · refine slice_lex_u1_M n m1 m2 S hdom hall b c hb ?_
    intro d hd hd1
    have hqm : (d.2.1, d.2.2) ∈ L :=
      List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hd1]⟩, rfl⟩
    exact hposL _ hqm
  · exfalso
    rcases List.mem_map.mp hqL with ⟨d, hd, hdeq⟩
    have hd_filt := List.mem_filter.mp hd
    have hd1 : d.1 = 0 := of_decide_eq_true hd_filt.2
    rcases (mem_basisDiffs n m1 m2 S d).mp hd_filt.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
    dsimp only at hdeq hd1; rw [← hdeq] at hq1 hq2; dsimp only at hq1 hq2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
    rcases hm with hm_eq | hm_eq <;> rw [hm_eq] at hd1 hq1 hq2 <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
    · rw [hy00] at hz; rcases Option.some.inj hz with rfl; omega
    · obtain ⟨_, _, _, _, hp2_eq, _⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2_le hz; omega
    · rw [hy22] at hz; rcases Option.some.inj hz with rfl; omega
    · rw [hy02] at hz; rcases Option.some.inj hz with rfl; omega
    · rw [hy12] at hz; rcases Option.some.inj hz with rfl; omega
    · rw [hy00] at hz; rcases Option.some.inj hz with rfl; omega
    · obtain ⟨_, _, _, _, hp2_eq, _⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2_le hz; omega
    · rw [hy22] at hz; rcases Option.some.inj hz with rfl; omega
    · rw [hy02] at hz; rcases Option.some.inj hz with rfl; omega
    · rw [hy12] at hz; rcases Option.some.inj hz with rfl; omega
  · exfalso
    have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
    have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
    rcases List.mem_map.mp hqAL with ⟨dA, hdA, hAeq⟩
    have hdA_f := List.mem_filter.mp hdA
    have hdA1 : dA.1 = 0 := of_decide_eq_true hdA_f.2
    rcases (mem_basisDiffs n m1 m2 S dA).mp hdA_f.1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
    dsimp only at hAeq hdA1; rw [← hAeq] at hA1 hA2 hcr; dsimp only at hA1 hA2 hcr
    rcases List.mem_map.mp hqBL with ⟨dB, hdB, hBeq⟩
    have hdB_f := List.mem_filter.mp hdB
    have hdB1 : dB.1 = 0 := of_decide_eq_true hdB_f.2
    rcases (mem_basisDiffs n m1 m2 S dB).mp hdB_f.1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
    dsimp only at hBeq hdB1; rw [← hBeq] at hB1 hB2 hcr; dsimp only at hB1 hB2 hcr
    have hzA_mem : zA ∈ candYmax n m1 m2 := by
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpAS
      rcases hpAS with rfl | rfl | rfl | rfl | rfl <;> exact candYij_mem_candYmax n m1 m2 _ _ (by simp) (by simp) zA hzA
    have hzB_mem : zB ∈ candYmax n m1 m2 := by
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpBS
      rcases hpBS with rfl | rfl | rfl | rfl | rfl <;> exact candYij_mem_candYmax n m1 m2 _ _ (by simp) (by simp) zB hzB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA hmB
    by_cases h12_12 : p1 m1 + p1 m2 ≤ p1 y12 + p1 y12 ∧ p2 m1 + p2 m2 ≤ p2 y12 + p2 y12 ∧ p3 m1 + p3 m2 ≤ p3 y12 + p3 y12
    · exact no2Psum_elim n m1 m2 m1 m2 y12 y12 hNo (by simp) (by simp) hy12_mem hy12_mem h12_12.1 h12_12.2.1 h12_12.2.2
    · by_cases h11_12_22 : p1 m1 + p1 m1 ≤ p1 y12 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y12 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y12 + p3 y22
      · exact no2Psum_elim n m1 m2 m1 m1 y12 y22 hNo (by simp) (by simp) hy12_mem hy22_mem h11_12_22.1 h11_12_22.2.1 h11_12_22.2.2
      · have hmA' : mA ∈ [m1, m2] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hmA
        have hmB' : mB ∈ [m1, m2] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hmB
        by_cases h_direct : p1 mA + p1 mB ≤ p1 zA + p1 zB ∧ p2 mA + p2 mB ≤ p2 zA + p2 zB ∧ p3 mA + p3 mB ≤ p3 zA + p3 zB
        · exact no2Psum_elim n m1 m2 mA mB zA zB hNo hmA' hmB' hzA_mem hzB_mem h_direct.1 h_direct.2.1 h_direct.2.2
        · by_cases h_m2m2 : p1 m2 + p1 m2 ≤ p1 zA + p1 zB ∧ p2 m2 + p2 m2 ≤ p2 zA + p2 zB ∧ p3 m2 + p3 m2 ≤ p3 zA + p3 zB
          · exact no2Psum_elim n m1 m2 m2 m2 zA zB hNo (by simp) (by simp) hzA_mem hzB_mem h_m2m2.1 h_m2m2.2.1 h_m2m2.2.2
          · by_cases h_m1m2 : p1 m1 + p1 m2 ≤ p1 zA + p1 zB ∧ p2 m1 + p2 m2 ≤ p2 zA + p2 zB ∧ p3 m1 + p3 m2 ≤ p3 zA + p3 zB
            · exact no2Psum_elim n m1 m2 m1 m2 zA zB hNo (by simp) (by simp) hzA_mem hzB_mem h_m1m2.1 h_m1m2.2.1 h_m1m2.2.2
            · have hp1zA : p1 zA = p1 m1 := by rcases hmA with rfl | rfl <;> omega
              have hp1zB : p1 zB = p1 m1 := by rcases hmB with rfl | rfl <;> omega
              simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpAS hpBS
              have hzA_opts : (pA = (2, 2)) ∨ (mA = m2 ∧ pA = (1, 2)) := by
                rcases hpAS with rfl | rfl | rfl | rfl | rfl
                · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl
                  rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hdA1 <;> omega
                · obtain ⟨_, _, _, _, hp2_eq, _⟩ := candYij_eval_11 n m1 m2 zA hm1 hm2 hdp2_le hzA
                  rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hA1 <;> omega
                · left; rfl
                · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl
                  rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hdA1 <;> omega
                · rcases hmA with rfl | rfl
                  · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl; omega
                  · right; exact ⟨rfl, rfl⟩
              have hzB_opts : (pB = (1, 1)) ∨ (mB = m1 ∧ pB = (1, 2)) := by
                rcases hpBS with rfl | rfl | rfl | rfl | rfl
                · rw [hy00] at hzB; rcases Option.some.inj hzB with rfl
                  rcases hmB with hmB_eq | hmB_eq <;> rw [hmB_eq] at hdB1 <;> omega
                · left; rfl
                · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl
                  rcases hmB with hmB_eq | hmB_eq <;> rw [hmB_eq] at hB1 hB2 <;> omega
                · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl
                  rcases hmB with hmB_eq | hmB_eq <;> rw [hmB_eq] at hdB1 <;> omega
                · rcases hmB with rfl | rfl
                  · right; exact ⟨rfl, rfl⟩
                  · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl; omega
              by_cases hx1_zero : p2 mA - p2 zA = 0
              · rw [hx1_zero] at hcr
                have h_pos_rhs : (p2 mB - p2 zB) * (p3 mA - p3 zA) ≥ 1 := Int.mul_pos hB1 hA2
                simp only [Int.neg_zero, Int.zero_mul] at hcr; omega
              · have hx1_neg : p2 mA - p2 zA ≤ -1 := by omega
                have hp2_y22_or : p2 y22 ≥ p2 m1 ∨ p2 y22 ≥ p3 m1 - 1 := by
                  clear h12_12 h11_12_22 h_direct h_m2m2 h_m1m2 hcr hdom hNo hm1 hm2 hv hall S diffs0 L hqAL hqBL hdA hdB hdA_f hdB_f hAeq hBeq hzA_mem hzB_mem hmA' hmB' hzA hzB hy12_mem hy22_mem; omega
                clear hp2_y22_lb
                rcases hzA_opts with rfl | ⟨hmA_eq, rfl⟩
                · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl
                  rcases hzB_opts with rfl | ⟨hmB_eq, rfl⟩
                  · obtain ⟨_, _, _, _, hp2_eq, hp3_eq⟩ := candYij_eval_11 n m1 m2 zB hm1 hm2 hdp2_le hzB
                    have hy11_mem : zB ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) zB hzB
                    by_cases h11_11_22 : p1 m1 + p1 m1 ≤ p1 zB + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 zB + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 zB + p3 y22
                    · exact no2Psum_elim n m1 m2 m1 m1 zB y22 hNo (by simp) (by simp) hy11_mem hy22_mem h11_11_22.1 h11_11_22.2.1 h11_11_22.2.2
                    · by_cases h12_11_22 : p1 m1 + p1 m2 ≤ p1 zB + p1 y22 ∧ p2 m1 + p2 m2 ≤ p2 zB + p2 y22 ∧ p3 m1 + p3 m2 ≤ p3 zB + p3 y22
                      · exact no2Psum_elim n m1 m2 m1 m2 zB y22 hNo (by simp) (by simp) hy11_mem hy22_mem h12_11_22.1 h12_11_22.2.1 h12_11_22.2.2
                      · by_cases h22_11_12 : p1 m2 + p1 m2 ≤ p1 zB + p1 y12 ∧ p2 m2 + p2 m2 ≤ p2 zB + p2 y12 ∧ p3 m2 + p3 m2 ≤ p3 zB + p3 y12
                        · exact no2Psum_elim n m1 m2 m2 m2 zB y12 hNo (by simp) (by simp) hy11_mem hy12_mem h22_11_12.1 h22_11_12.2.1 h22_11_12.2.2
                        · exact case2a_branchA_all_nn_22_11 m1 m2 y12 y22 zB hp1_eq hdp2 hdp3 hy22_3 hy12_2 hy12_3
                            hp1_y12_ge hp1_y22_ge hp2_y22_or ‹p1 zB ≤ p2 m2 - 1› hp2_eq hp1zA hp1zB
                            mA mB hmA hmB hx1_neg hA2 hB1 hB2 hcr
                            h11_12_22 h11_11_22 h12_11_22 h22_11_12 h_direct h_m2m2 h_m1m2
                  · rw [hmB_eq] at hdB1 hB1 hB2 hcr h_direct; rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
                    clear hdom hNo hy22_mem hy12_mem hm1 hm2 hv hall S diffs0 L hqAL hqBL hdA hdB hdA_f hdB_f hAeq hBeq hzA_mem hzB_mem hmA' hmB'
                    clear hy00 hy22 hy02 hy12 hzA hy00_1 hy00_2 hy00_3 hy02_1 hy02_2_le2 hy02_2_le3 hy02_3 hy12_1_le1 hy12_1_le2 hp1_y22_ge hm1_box hm2_box hp_m1 hp_m2
                    rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hdA1 hA1 hA2 hcr h_direct hx1_neg
                    · clear h12_12 h_m2m2 h_m1m2 hp2_y22_or hcr; omega
                    · have hp2_m2_eq : p2 m2 = p2 m1 - 1 := by
                        clear hx1_zero h11_12_22 h_m2m2 h_m1m2 h_direct hcr hp2_y22_or; omega
                      have hp2_y22_le : p2 y22 ≤ p2 m1 := by
                        clear hx1_zero h12_12 h_m2m2 h_m1m2 h_direct hcr hp2_y22_or; omega
                      have h_xle : -(p2 m2 - p2 y22) ≤ p2 m1 - p2 y12 ∧ -(p3 m1 - p3 y12) ≤ p3 m2 - p3 y22 := by
                        clear hx1_zero h12_12 h11_12_22 h_m2m2 h_m1m2 h_direct hcr hp2_y22_or; omega
                      have h_lt : -(p2 m2 - p2 y22) < p2 m1 - p2 y12 ∨ -(p3 m1 - p3 y12) < p3 m2 - p3 y22 := by
                        right; clear hx1_zero h12_12 h11_12_22 h_m2m2 h_m1m2 h_direct hcr hp2_y22_or; omega
                      have hmul : (-(p2 m2 - p2 y22)) * (-(p3 m1 - p3 y12)) < (p2 m1 - p2 y12) * (p3 m2 - p3 y22) := by
                        rcases h_lt with hlt1 | hlt2
                        · exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hlt1 (by omega)) (Int.mul_le_mul_of_nonneg_left h_xle.2 (by omega))
                        · exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right h_xle.1 (by omega)) (Int.mul_lt_mul_of_pos_left hlt2 (by omega))
                      omega
                · rw [hmA_eq] at hdA1 hA1 hA2 hcr h_direct hx1_neg; rw [hy12] at hzA; rcases Option.some.inj hzA with rfl
                  rcases hzB_opts with rfl | ⟨hmB_eq, rfl⟩
                  · obtain ⟨_, _, _, _, hp2_eq, hp3_eq⟩ := candYij_eval_11 n m1 m2 zB hm1 hm2 hdp2_le hzB
                    have hy11_mem : zB ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) zB hzB
                    by_cases h22_11_12 : p1 m2 + p1 m2 ≤ p1 zB + p1 y12 ∧ p2 m2 + p2 m2 ≤ p2 zB + p2 y12 ∧ p3 m2 + p3 m2 ≤ p3 zB + p3 y12
                    · exact no2Psum_elim n m1 m2 m2 m2 zB y12 hNo (by simp) (by simp) hy11_mem hy12_mem h22_11_12.1 h22_11_12.2.1 h22_11_12.2.2
                    · clear hdom hNo hy11_mem hy22_mem hy12_mem hm1 hm2 hv hall S diffs0 L hqAL hqBL hdA hdB hdA_f hdB_f hAeq hBeq hzA_mem hzB_mem hmA' hmB'
                      clear hy00 hy22 hy02 hy12 hzA hy00_1 hy00_2 hy00_3 hy02_1 hy02_2_le2 hy02_2_le3 hy02_3 hy12_1_le1 hy12_1_le2 hp1_y22_ge hm1_box hm2_box hp_m1 hp_m2 hp2_y22_or
                      rcases hmB with hmB_eq | hmB_eq <;> rw [hmB_eq] at hdB1 hB1 hB2 hcr h_direct
                      · have hc1 : p3 m2 - p3 m1 = 1 := by
                          clear hx1_zero h11_12_22 h_m2m2 h_m1m2 h_direct h22_11_12 hcr; omega
                        have h_xle : -(p2 m2 - p2 y12) ≤ p2 m1 - p2 zB ∧ -(p3 m1 - p3 zB) ≤ p3 m2 - p3 y12 := by
                          clear hx1_zero h12_12 h11_12_22 h_m2m2 h_m1m2 hcr; omega
                        have h_lt : -(p2 m2 - p2 y12) < p2 m1 - p2 zB ∨ -(p3 m1 - p3 zB) < p3 m2 - p3 y12 := by
                          apply Classical.byContradiction; intro hnot
                          clear hx1_zero h12_12 h11_12_22 h_m2m2 h_m1m2 hcr; omega
                        have hmul : (-(p2 m2 - p2 y12)) * (-(p3 m1 - p3 zB)) < (p2 m1 - p2 zB) * (p3 m2 - p3 y12) := by
                          rcases h_lt with hlt1 | hlt2
                          · exact Int.lt_of_lt_of_le (Int.mul_lt_mul_of_pos_right hlt1 (by omega)) (Int.mul_le_mul_of_nonneg_left h_xle.2 (by omega))
                          · exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right h_xle.1 (by omega)) (Int.mul_lt_mul_of_pos_left hlt2 (by omega))
                        omega
                      · clear h12_12 h11_12_22 h_m2m2 h_m1m2 h_direct hcr; omega
                  · rw [hmB_eq] at hdB1 hB1 hB2 hcr h_direct; rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
                    clear h11_12_22 h_m2m2 h_m1m2 h_direct hp2_y22_or hcr; omega

private theorem case2a_branchA_eps_pair (n m1 m2 y00 y22 y02 y12 : Vec3)
    (hm1 : InBox n m1) (hm2 : InBox n m2)
    (hp1_eq : p1 m1 = p1 m2) (hdp2 : p2 m2 < p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hp1_y22_ge : p1 y22 ≥ p1 m1 + 1)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy12 : candYij n m1 m2 1 2 = some y12)
    (hy00_1 : p1 y00 = p1 m2 - 1) (hy00_2 : p2 y00 = p1 m2 - 1 + n.c2) (hy00_3 : p3 y00 = p1 m2 - 1 + n.c2 + n.c3)
    (hy22_1_le1 : p1 y22 ≤ (n.c1 : Int)) (_hy22_1_le3 : p1 y22 ≤ p3 m1 - 1)
    (_hy22_2_le2 : p2 y22 ≤ (n.c1 : Int) + n.c2) (hy22_2_le3 : p2 y22 ≤ p3 m1 - 1) (hy22_3 : p3 y22 = p3 m1 - 1)
    (hy02_2_le2 : p2 y02 ≤ p1 m1 - 1 + n.c2) (_hy02_2_le3 : p2 y02 ≤ p3 m2 - 1) (hy02_3 : p3 y02 = p3 m2 - 1)
    (hy12_1_le1 : p1 y12 ≤ (n.c1 : Int)) (hy12_1_le2 : p1 y12 ≤ p2 m1 - 1) (hy12_2 : p2 y12 = p2 m1 - 1) (hy12_3 : p3 y12 = p3 m2 - 1)
    (hp1_y12_ge2 : p1 y12 ≥ (n.c1 : Int) ∨ p1 y12 ≥ p2 m1 - 1)
    (hp2_y22_or : p2 y22 ≥ p2 m1 ∨ p2 y22 ≥ p3 m1 - 1)
    (mA mB zA zB : Vec3) (hmA : mA = m1 ∨ mA = m2) (hmB : mB = m1 ∨ mB = m2)
    (pA pB : Nat × Nat) (hpAS : pA ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)])
    (hpBS : pB ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)])
    (hzA : candYij n m1 m2 pA.1 pA.2 = some zA) (hzB : candYij n m1 m2 pB.1 pB.2 = some zB)
    (hA1 : p2 mA - p2 zA ≤ 0) (hA2 : p3 mA - p3 zA > 0)
    (hB1 : p2 mB - p2 zB > 0) (hB2 : p3 mB - p3 zB < 0)
    (hcr : -(p2 mA - p2 zA) * -(p3 mB - p3 zB) ≥ (p2 mB - p2 zB) * (p3 mA - p3 zA))
    (h12_00_22 : ¬(p1 m1 + p1 m2 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m2 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m2 ≤ p3 y00 + p3 y22))
    (h11_00_22 : ¬(p1 m1 + p1 m1 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y00 + p3 y22))
    (h22_00_12 : ¬(p1 m2 + p1 m2 ≤ p1 y00 + p1 y12 ∧ p2 m2 + p2 m2 ≤ p2 y00 + p2 y12 ∧ p3 m2 + p3 m2 ≤ p3 y00 + p3 y12)) :
    False := by
  have hdp2_le : p2 m2 ≤ p2 m1 := by omega
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have hp1_le_p2_y22 : p1 y22 ≤ p2 y22 := by simp only [p1, p2]; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpAS hpBS
  by_cases hx1_zero : p2 mA - p2 zA = 0
  · rw [hx1_zero] at hcr
    have h_pos_rhs : (p2 mB - p2 zB) * (p3 mA - p3 zA) ≥ 1 := Int.mul_pos hB1 hA2
    simp only [Int.neg_zero, Int.zero_mul] at hcr; omega
  · have hx1_neg : p2 mA - p2 zA ≤ -1 := by omega
    have hm1_p2_lt_y00 : p2 y00 < p2 m1 := by omega
    have hm2_p2_eq : p2 m2 = p2 m1 - 1 := by omega
    have hm1_c2_eq : m1.c2 = n.c2 := by omega
    have hp2_y00_eq : p2 y00 = p2 m2 := by omega
    have hp3_y00_ge : p3 y00 ≥ p3 m2 := by omega
    have hp2_y22_le : p2 y22 ≤ p2 m1 := by omega
    by_cases hp3_y00_eq : p3 y00 = p3 m2
    · have hp2_y11_le : ∀ z, candYij n m1 m2 1 1 = some z → p2 z ≤ p2 m2 ∧ p3 z ≤ p3 m2 := by
        intro z hz11
        obtain ⟨_, _, _, _, hz2, hz3⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2_le hz11
        omega
      have hp3_zB_le : p3 zB ≤ p3 m2 := by
        rcases hpBS with rfl | rfl | rfl | rfl | rfl
        · rw [hy00] at hzB; rcases Option.some.inj hzB with rfl; omega
        · exact (hp2_y11_le zB hzB).2
        · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl; omega
        · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl; omega
        · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl; omega
      have hmB_eq : mB = m1 := by
        rcases hmB with hmB_eq | hmB_eq
        · exact hmB_eq
        · exfalso; rw [hmB_eq] at hB2; omega
      rw [hmB_eq] at hB1 hB2 hcr
      have hzA_is_22 : mA = m2 ∧ pA = (2, 2) := by
        rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hA1 hA2 hx1_neg <;> rcases hpAS with rfl | rfl | rfl | rfl | rfl
        · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl; omega
        · exact absurd ((hp2_y11_le zA hzA).1) (by omega)
        · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl; omega
        · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl; omega
        · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl; omega
        · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl; omega
        · exact absurd ((hp2_y11_le zA hzA).1) (by omega)
        · exact ⟨hmA_eq, rfl⟩
        · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl; omega
        · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl; omega
      rcases hzA_is_22 with ⟨hmA_eq, hpA_eq⟩
      rw [hmA_eq] at hA1 hA2 hcr hx1_neg; rw [hpA_eq] at hzA
      rw [hy22] at hzA; rcases Option.some.inj hzA with rfl
      have hx1_m1 : p2 m2 - p2 y22 = -1 := by omega
      have h_neg_y2 : -(p3 m1 - p3 zB) ≤ p3 m2 - p3 m1 := by omega
      have hy1_gt : p3 m2 - p3 y22 = p3 m2 - p3 m1 + 1 := by omega
      rw [hx1_m1, hy1_gt] at hcr
      have h_rhs : 1 * (p3 m2 - p3 m1 + 1) ≤ (p2 m1 - p2 zB) * (p3 m2 - p3 m1 + 1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have hp3_y00_gt : p3 y00 ≥ p3 m2 + 1 := by omega
      have hm1_c3_0 : p3 m1 = p2 m1 := by
        apply Classical.byContradiction; intro hc3
        have : p2 y22 ≥ p2 m1 := by clear h12_00_22 hcr; omega
        clear hp2_y22_or hcr; omega
      have hp2_y22_eq : p2 y22 = p2 m2 := by clear h12_00_22 hp2_y22_or hcr; omega
      clear h12_00_22 hp2_y22_or hcr
      rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hA1 hA2 hx1_neg <;> rcases hpAS with rfl | rfl | rfl | rfl | rfl
      · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl; omega
      · obtain ⟨_, _, _, _, hz2, _⟩ := candYij_eval_11 n m1 m2 zA hm1 hm2 hdp2_le hzA; omega
      · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl; omega
      · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl; omega
      · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl; omega
      · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl; omega
      · obtain ⟨_, _, _, _, hz2, _⟩ := candYij_eval_11 n m1 m2 zA hm1 hm2 hdp2_le hzA; omega
      · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl; omega
      · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl; omega
      · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl; omega

private theorem case2a_branchA_eps (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hp1_eq : p1 m1 = p1 m2) (hdp2 : p2 m2 < p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (y00 y22 y02 y12 : Vec3)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy12 : candYij n m1 m2 1 2 = some y12)
    (hp1_y22_ge : p1 y22 ≥ p1 m1 + 1) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have hdp2_le : p2 m2 ≤ p2 m1 := by omega
  have hy00_mem : y00 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) y00 hy00
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  obtain ⟨_, hy22_1_lb, hy22_1_le1, hy22_1_le3, hy22_2_lb, hy22_2_le2, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  obtain ⟨_, hy02_1, hy02_2_lb, hy02_2_le2, hy02_2_le3, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, hy12_1_le1, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2_le hdp3 hy12
  have hp1_le_p2_y22 : p1 y22 ≤ p2 y22 := by simp only [p1, p2]; omega
  have hp1_y12_ge2 : p1 y12 ≥ (n.c1 : Int) ∨ p1 y12 ≥ p2 m1 - 1 := by
    have := hy12_1_lb (min (n.c1 : Int) (p2 m1 - 1)) (by omega) (by omega); omega
  have hp2_y22_or : p2 y22 ≥ p2 m1 ∨ p2 y22 ≥ p3 m1 - 1 := by
    have := hy22_2_lb (min (p2 m1) (p3 m1 - 1)) (by simp only [p2]; omega) (by omega); omega
  clear hy22_1_lb hy22_2_lb hy02_2_lb hy12_1_lb
  let diffs_ne := (basisDiffs n m1 m2 S).filter (fun d => !decide (d.2.1 = 0 ∧ d.2.2 = 0 ∧ d.1 > 0))
  let L := diffs_ne.map (fun d => (d.2.1, d.2.2))
  rcases feas_2d_pos_nonneg_or_obs L with ⟨b, c, hb, hposL⟩ | ⟨q, hqL, hq1, hq2⟩ | ⟨qA, hqAL, qB, hqBL, hA1, hA2, hB1, hB2, hcr⟩
  · refine slice_lex_u1_eps n m1 m2 S hdom b c hb ?_
    intro d hd hd_not
    have hqm : (d.2.1, d.2.2) ∈ L :=
      List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hd_not]⟩, rfl⟩
    exact hposL _ hqm
  · exfalso
    by_cases h12_00_22 : p1 m1 + p1 m2 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m2 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m2 ≤ p3 y00 + p3 y22
    · exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem h12_00_22.1 h12_00_22.2.1 h12_00_22.2.2
    · by_cases h11_00_22 : p1 m1 + p1 m1 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y00 + p3 y22
      · exact no2Psum_elim n m1 m2 m1 m1 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem h11_00_22.1 h11_00_22.2.1 h11_00_22.2.2
      · by_cases h22_00_12 : p1 m2 + p1 m2 ≤ p1 y00 + p1 y12 ∧ p2 m2 + p2 m2 ≤ p2 y00 + p2 y12 ∧ p3 m2 + p3 m2 ≤ p3 y00 + p3 y12
        · exact no2Psum_elim n m1 m2 m2 m2 y00 y12 hNo (by simp) (by simp) hy00_mem hy12_mem h22_00_12.1 h22_00_12.2.1 h22_00_12.2.2
        · rcases List.mem_map.mp hqL with ⟨d, hd, hdeq⟩
          have hd_filt := List.mem_filter.mp hd
          have hd_not : ¬ (d.2.1 = 0 ∧ d.2.2 = 0 ∧ d.1 > 0) := by
            intro hc; have hft := hd_filt.2; simp only [hc] at hft; cases hft
          rcases (mem_basisDiffs n m1 m2 S d).mp hd_filt.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
          dsimp only at hdeq hd_not; rw [← hdeq] at hq1 hq2; dsimp only at hq1 hq2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
          clear hdom hNo hy00_mem hy22_mem hy12_mem
          rcases hm with hm_eq | hm_eq <;> rw [hm_eq] at hd_not hq1 hq2 <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
          · rw [hy00] at hz; rcases Option.some.inj hz with rfl; omega
          · obtain ⟨_, _, _, _, hp2_eq, _⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2_le hz; omega
          · rw [hy22] at hz; rcases Option.some.inj hz with rfl; omega
          · rw [hy02] at hz; rcases Option.some.inj hz with rfl; omega
          · rw [hy12] at hz; rcases Option.some.inj hz with rfl; omega
          · rw [hy00] at hz; rcases Option.some.inj hz with rfl; omega
          · obtain ⟨_, _, _, _, hp2_eq, _⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2_le hz; omega
          · rw [hy22] at hz; rcases Option.some.inj hz with rfl; omega
          · rw [hy02] at hz; rcases Option.some.inj hz with rfl; omega
          · rw [hy12] at hz; rcases Option.some.inj hz with rfl; omega
  · exfalso
    by_cases h12_00_22 : p1 m1 + p1 m2 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m2 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m2 ≤ p3 y00 + p3 y22
    · exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem h12_00_22.1 h12_00_22.2.1 h12_00_22.2.2
    · by_cases h11_00_22 : p1 m1 + p1 m1 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y00 + p3 y22
      · exact no2Psum_elim n m1 m2 m1 m1 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem h11_00_22.1 h11_00_22.2.1 h11_00_22.2.2
      · by_cases h22_00_12 : p1 m2 + p1 m2 ≤ p1 y00 + p1 y12 ∧ p2 m2 + p2 m2 ≤ p2 y00 + p2 y12 ∧ p3 m2 + p3 m2 ≤ p3 y00 + p3 y12
        · exact no2Psum_elim n m1 m2 m2 m2 y00 y12 hNo (by simp) (by simp) hy00_mem hy12_mem h22_00_12.1 h22_00_12.2.1 h22_00_12.2.2
        · rcases List.mem_map.mp hqAL with ⟨dA, hdA, hAeq⟩
          have hdA_f := List.mem_filter.mp hdA
          rcases (mem_basisDiffs n m1 m2 S dA).mp hdA_f.1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
          dsimp only at hAeq; rw [← hAeq] at hA1 hA2 hcr; dsimp only at hA1 hA2 hcr
          rcases List.mem_map.mp hqBL with ⟨dB, hdB, hBeq⟩
          have hdB_f := List.mem_filter.mp hdB
          rcases (mem_basisDiffs n m1 m2 S dB).mp hdB_f.1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
          dsimp only at hBeq; rw [← hBeq] at hB1 hB2 hcr; dsimp only at hB1 hB2 hcr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA hmB
          exact case2a_branchA_eps_pair n m1 m2 y00 y22 y02 y12 hm1 hm2 hp1_eq hdp2 hdp3 hp1_y22_ge
            hy00 hy22 hy02 hy12 hy00_1 hy00_2 hy00_3 hy22_1_le1 hy22_1_le3 hy22_2_le2 hy22_2_le3 hy22_3
            hy02_2_le2 hy02_2_le3 hy02_3 hy12_1_le1 hy12_1_le2 hy12_2 hy12_3 hp1_y12_ge2
            hp2_y22_or mA mB zA zB hmA hmB pA pB hpAS hpBS hzA hzB hA1 hA2 hB1 hB2 hcr h12_00_22 h11_00_22 h22_00_12

private theorem case2a_branchA (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hp1_eq : p1 m1 = p1 m2) (hdp2 : p2 m2 < p2 m1)
    (hdp3 : p3 m1 < p3 m2) : Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hdp2_le : p2 m2 ≤ p2 m1 := by omega
  have hdom := basis_case2a_dom n m1 m2 hv hdp2_le
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have h_m1_c1_pos : p1 m2 ≥ 1 := by
    have hconn := hv.2.2.2.2.2.2.2.1
    simp only [p1] at hp1_eq ⊢
    rcases hconn with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have h_p2m1_ge1 : p2 m1 ≥ 1 := by omega
  have h_p3m1_ge1 : p3 m1 ≥ 1 := by omega
  obtain ⟨y00, hy00⟩ := candYij_isSome_00 n m1 m2 hv (by omega) h_m1_c1_pos
  obtain ⟨y22, hy22⟩ := candYij_isSome_22 n m1 m2 hv h_p3m1_ge1 hdp3
  obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
  obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv h_p2m1_ge1 hdp3
  have he00 := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  have he22 := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  have he02 := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  have he12 := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2_le hdp3 hy12
  have hp1_y12_ge : p1 y12 ≥ p1 m1 := he12.2.1 (p1 m1) (by simp only [p1]; omega) (by omega)
  have hp1_y22_ge : p1 y22 ≥ p1 m1 := he22.2.1 (p1 m1) (by simp only [p1]; omega) (by omega)
  by_cases hall : ∀ d ∈ basisDiffs n m1 m2 S, d.1 ≥ 0
  · exact case2a_branchA_all_nn n m1 m2 hv hNo hp1_eq hdp2 hdp3 hdom hall y00 y22 y02 y12 hy00 hy22 hy02 hy12
  · have hneg : ∃ d0 ∈ basisDiffs n m1 m2 S, d0.1 < 0 := by
      apply Classical.byContradiction; intro hno
      apply hall; intro d hd
      apply Classical.byContradiction; intro hlt
      exact hno ⟨d, hd, by omega⟩
    obtain ⟨d0, hd0_mem, hd0_neg⟩ := hneg
    have hp1_y22_ge : p1 y22 ≥ p1 m1 + 1 := by
      rcases (mem_basisDiffs n m1 m2 S d0).mp hd0_mem with ⟨m0, hm0, p0, hp0S, z0, hz0, rfl⟩
      dsimp only at hd0_neg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp0S
      have hm0_p1 : p1 z0 ≥ p1 m1 + 1 := by rcases hm0 with rfl | rfl <;> omega
      rcases hp0S with rfl | rfl | rfl | rfl | rfl
      · rw [hy00] at hz0; rcases Option.some.inj hz0 with rfl; omega
      · obtain ⟨_, _, _, hp1_le, _, _⟩ := candYij_eval_11 n m1 m2 z0 hm1 hm2 hdp2_le hz0
        exact he22.2.1 (p1 m1 + 1) (by simp only [p1]; omega) (by omega)
      · rw [hy22] at hz0; rcases Option.some.inj hz0 with rfl; exact hm0_p1
      · rw [hy02] at hz0; rcases Option.some.inj hz0 with rfl; omega
      · rw [hy12] at hz0; rcases Option.some.inj hz0 with rfl
        exact he22.2.1 (p1 m1 + 1) (by simp only [p1]; omega) (by omega)
    exact case2a_branchA_eps n m1 m2 hv hNo hp1_eq hdp2 hdp3 hdom y00 y22 y02 y12 hy00 hy22 hy02 hy12 hp1_y22_ge

private theorem case2a_m2_q_eq (m1 m2 z : Vec3) :
    let a := p1 m1 - p1 m2
    let b := p2 m1 - p2 m2
    let c := p3 m2 - p3 m1
    ((p1 m2 - p1 z) * c + (p3 m2 - p3 z) * a = (p1 m1 - p1 z) * c + (p3 m1 - p3 z) * a) ∧
    ((p2 m2 - p2 z) * c + (p3 m2 - p3 z) * b = (p2 m1 - p2 z) * c + (p3 m1 - p3 z) * b) := by
  dsimp only
  constructor
  · have t1 : (p1 m2 - p1 z) * (p3 m2 - p3 m1) - (p1 m1 - p1 z) * (p3 m2 - p3 m1) =
        -(p1 m1 - p1 m2) * (p3 m2 - p3 m1) := by
      rw [← Int.sub_mul]; congr 1; omega
    have t2 : (p3 m2 - p3 z) * (p1 m1 - p1 m2) - (p3 m1 - p3 z) * (p1 m1 - p1 m2) =
        (p3 m2 - p3 m1) * (p1 m1 - p1 m2) := by
      rw [← Int.sub_mul]; congr 1; omega
    have t3 : -(p1 m1 - p1 m2) * (p3 m2 - p3 m1) + (p3 m2 - p3 m1) * (p1 m1 - p1 m2) = 0 := by
      rw [Int.neg_mul, Int.mul_comm (p3 m2 - p3 m1)]; omega
    omega
  · have t1 : (p2 m2 - p2 z) * (p3 m2 - p3 m1) - (p2 m1 - p2 z) * (p3 m2 - p3 m1) =
        -(p2 m1 - p2 m2) * (p3 m2 - p3 m1) := by
      rw [← Int.sub_mul]; congr 1; omega
    have t2 : (p3 m2 - p3 z) * (p2 m1 - p2 m2) - (p3 m1 - p3 z) * (p2 m1 - p2 m2) =
        (p3 m2 - p3 m1) * (p2 m1 - p2 m2) := by
      rw [← Int.sub_mul]; congr 1; omega
    have t3 : -(p2 m1 - p2 m2) * (p3 m2 - p3 m1) + (p3 m2 - p3 m1) * (p2 m1 - p2 m2) = 0 := by
      rw [Int.neg_mul, Int.mul_comm (p3 m2 - p3 m1)]; omega
    omega

private theorem case2a_q1_02_pos (n m1 m2 y02 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy02 : candYij n m1 m2 0 2 = some y02) :
    (p1 m1 - p1 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p1 m1 - p1 m2) > 0 := by
  apply Classical.byContradiction; intro hle
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have he02 := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  have hp2_02_eq : p2 y02 = min (p1 m1 - 1 + n.c2) (p3 m2 - 1) := by
    have := he02.2.2.1 (min (p1 m1 - 1 + n.c2) (p3 m2 - 1)) (by omega) (by omega); omega
  have hc_ge2 : p3 m2 - p3 m1 ≥ 2 := by
    apply Classical.byContradiction; intro hc1
    have hce : p3 m2 - p3 m1 = 1 := by omega
    have h1 : p1 m1 - p1 y02 = 1 := by omega
    have h3 : p3 m1 - p3 y02 = 0 := by omega
    rw [h1, h3, Int.one_mul, Int.zero_mul] at hle; omega
  have ha_ge2 : p1 m1 - p1 m2 ≥ 2 := by
    apply Classical.byContradiction; intro ha1
    have hae : p1 m1 - p1 m2 = 1 := by omega
    have h1 : p1 m1 - p1 y02 = 1 := by omega
    rw [h1, hae, Int.one_mul, Int.mul_one] at hle; omega
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02_mem hy02_mem
    (by omega) (by omega) (by omega)

private theorem case2a_q2_12_pos (n m1 m2 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (_hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy12 : candYij n m1 m2 1 2 = some y12) :
    (p2 m1 - p2 y12) * (p3 m2 - p3 m1) + (p3 m1 - p3 y12) * (p2 m1 - p2 m2) > 0 := by
  apply Classical.byContradiction; intro hle
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have he12 := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  have hp1_12_eq : p1 y12 = min (n.c1 : Int) (p2 m1 - 1) := by
    have := he12.2.1 (min (n.c1 : Int) (p2 m1 - 1)) (by omega) (by omega); omega
  have hc_ge2 : p3 m2 - p3 m1 ≥ 2 := by
    apply Classical.byContradiction; intro hc1
    have hce : p3 m2 - p3 m1 = 1 := by omega
    have h2 : p2 m1 - p2 y12 = 1 := by omega
    have h3 : p3 m1 - p3 y12 = 0 := by omega
    rw [h2, h3, Int.one_mul, Int.zero_mul] at hle; omega
  have hb_ge2 : p2 m1 - p2 m2 ≥ 2 := by
    apply Classical.byContradiction; intro hb1
    have h2 : p2 m1 - p2 y12 = 1 := by omega
    by_cases hb0 : p2 m1 - p2 m2 = 0
    · rw [h2, hb0, Int.one_mul, Int.mul_zero] at hle; omega
    · have hbe : p2 m1 - p2 m2 = 1 := by omega
      rw [h2, hbe, Int.one_mul, Int.mul_one] at hle; omega
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  exact no2Psum_elim n m1 m2 m1 m2 y12 y12 hNo (by simp) (by simp) hy12_mem hy12_mem
    (by omega) (by omega) (by omega)

private theorem case2a_q2_11_pos (n m1 m2 y11 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy11 : candYij n m1 m2 1 1 = some y11) :
    (p2 m1 - p2 y11) * (p3 m2 - p3 m1) + (p3 m1 - p3 y11) * (p2 m1 - p2 m2) > 0 := by
  apply Classical.byContradiction; intro hle
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have hmeq := (case2a_m2_q_eq m1 m2 y11).2
  rw [← hmeq] at hle
  have he11 := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
  have hp1_11_eq : p1 y11 = min (n.c1 : Int) (p2 m2 - 1) := by
    have := he11.2.1 (min (n.c1 : Int) (p2 m2 - 1)) (by omega) (by omega); omega
  have hb_ge1 : p2 m1 - p2 m2 ≥ 1 := by
    apply Classical.byContradiction; intro hb0
    have hbe : p2 m1 - p2 m2 = 0 := by omega
    have h2 : p2 m2 - p2 y11 = 1 := by omega
    rw [h2, hbe, Int.one_mul, Int.mul_zero] at hle; omega
  have hp3_11_gt : p3 y11 ≥ p3 m2 + 1 := by
    apply Classical.byContradiction; intro h3le
    have h2 : p2 m2 - p2 y11 = 1 := by omega
    have h3nn : p3 m2 - p3 y11 ≥ 0 := by omega
    have hprod : (p3 m2 - p3 y11) * (p2 m1 - p2 m2) ≥ 0 := Int.mul_nonneg h3nn (by omega)
    rw [h2, Int.one_mul] at hle; omega
  have hconn1 := hv.2.2.2.2.2.2.2.1
  have hconn2 := hv.2.2.2.2.2.2.2.2.1
  have hnot_tight : ¬ (p1 m1 - p1 m2 = 1 ∧ m2.c2 = n.c2) := by
    intro ⟨ha1, hc2⟩
    rcases hconn1 with ⟨_, hm1c2⟩ | ⟨_, hm2c2⟩ <;> omega
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  by_cases hm2c2_pos : m2.c2 ≥ 1
  · obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
    have he02 := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
    have hp2_02_eq : p2 y02 = min (p1 m1 - 1 + n.c2) (p3 m2 - 1) := by
      have := he02.2.2.1 (min (p1 m1 - 1 + n.c2) (p3 m2 - 1)) (by omega) (by omega); omega
    have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
    exact no2Psum_elim n m1 m2 m2 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
      (by omega) (by omega) (by omega)
  · have hm2c2_0 : m2.c2 = 0 := by omega
    have hm1c2_pos : m1.c2 ≥ 1 := by rcases hconn2 with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
    have he12 := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
    have hp1_12_eq : p1 y12 = min (n.c1 : Int) (p2 m1 - 1) := by
      have := he12.2.1 (min (n.c1 : Int) (p2 m1 - 1)) (by omega) (by omega); omega
    have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
    exact no2Psum_elim n m1 m2 m2 m2 y11 y12 hNo (by simp) (by simp) hy11_mem hy12_mem
      (by omega) (by omega) (by omega)

private theorem case2a_single22_c1 (n m1 m2 y22 y02 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy02 : candYij n m1 m2 0 2 = some y02)
    (hq1 : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2) ≤ 0)
    (hq2 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2) ≤ 0) :
    p3 m2 - p3 m1 = 1 := by
  apply Classical.byContradiction; intro hc_ne1
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have he22 := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  have he02 := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  have hp2_02_eq : p2 y02 = min (p1 m1 - 1 + n.c2) (p3 m2 - 1) := by
    have := he02.2.2.1 (min (p1 m1 - 1 + n.c2) (p3 m2 - 1)) (by omega) (by omega); omega
  have h3_22 : p3 m1 - p3 y22 = 1 := by omega
  rw [h3_22, Int.one_mul] at hq1 hq2
  have hp1_22_gt : p1 y22 ≥ p1 m1 + 1 := by
    apply Classical.byContradiction; intro hle1
    have hnn : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega
  have hp2_22_ge : p2 y22 ≥ p2 m1 := by
    apply Classical.byContradiction; intro hlt2
    have hpos : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) ≥ 1 := Int.mul_pos (by omega) (by omega)
    omega
  have hp2_sum : p2 y02 + p2 y22 ≥ 2 * p2 m1 := by
    by_cases hm1c2 : m1.c2 < n.c2
    · omega
    · have hm1c2_eq : m1.c2 = n.c2 := by omega
      have hb_pos : p2 m1 - p2 m2 ≥ 1 := by omega
      have hp2_22_gt : p2 y22 ≥ p2 m1 + 1 := by
        apply Classical.byContradiction; intro hle2
        have hnn : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
        omega
      omega
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  exact no2Psum_elim n m1 m2 m1 m1 y02 y22 hNo (by simp) (by simp) hy02_mem hy22_mem
    (by omega) (by omega) (by omega)

private theorem case2a_single22_y00_pair (n m1 m2 y00 y11 y22 y02 y12 : Vec3)
    (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hc1 : p3 m2 - p3 m1 = 1)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy11 : candYij n m1 m2 1 1 = some y11)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy02 : candYij n m1 m2 0 2 = some y02)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3)
    (hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3)
    (hy00_1 : p1 y00 = p1 m2 - 1) (hy00_2 : p2 y00 = p1 m2 - 1 + n.c2) (hy00_3 : p3 y00 = p1 m2 - 1 + n.c2 + n.c3)
    (hy22_1_le1 : p1 y22 ≤ (n.c1 : Int)) (hy22_1_le3 : p1 y22 ≤ p3 m1 - 1) (hy22_2_le2 : p2 y22 ≤ (n.c1 : Int) + n.c2) (hy22_2_le3 : p2 y22 ≤ p3 m1 - 1) (hy22_3 : p3 y22 = p3 m1 - 1)
    (hy02_1 : p1 y02 = p1 m1 - 1) (hy02_2_le2 : p2 y02 ≤ p1 m1 - 1 + n.c2) (hy02_3 : p3 y02 = p3 m2 - 1)
    (hy12_1_le1 : p1 y12 ≤ (n.c1 : Int)) (hy12_1_le2 : p1 y12 ≤ p2 m1 - 1) (hy12_2 : p2 y12 = p2 m1 - 1) (hy12_3 : p3 y12 = p3 m2 - 1)
    (hy11_1_le2 : p1 y11 ≤ p2 m2 - 1) (hy11_2 : p2 y11 = p2 m2 - 1) (hy11_3 : p3 y11 = p2 m2 - 1 + n.c3)
    (hp1_22_n1 : p1 y22 < p3 m1 - 1 → p1 y22 = (n.c1 : Int))
    (hp2_02_or : p2 y02 ≥ p1 m1 - 1 + n.c2 ∨ p2 y02 ≥ p3 m2 - 1)
    (hp1_12_ge_11 : p1 y11 ≥ p1 m1 + 1 → p1 y12 ≥ p1 m1 + 1)
    (hm2_c2_n2 : m2.c2 = n.c2 - 1 ∧ m2.c3 = n.c3) (hp2_y00_eq : p2 y00 = p2 m2)
    (hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2)) (hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2))
    (hp3_00 : p3 y00 = p3 m1 + 1) (hp3_11_eq : p3 y11 = p3 m1)
    (mA mB zA zB : Vec3) (hmA : mA = m1 ∨ mA = m2) (hmB : mB = m1 ∨ mB = m2)
    (pA pB : Nat × Nat)
    (hpAS : pA = (0, 0) ∨ pA = (1, 1) ∨ pA = (2, 2) ∨ pA = (0, 2) ∨ pA = (1, 2))
    (hpBS : pB = (0, 0) ∨ pB = (1, 1) ∨ pB = (2, 2) ∨ pB = (0, 2) ∨ pB = (1, 2))
    (hzA : candYij n m1 m2 pA.1 pA.2 = some zA) (hzB : candYij n m1 m2 pB.1 pB.2 = some zB)
    (hAne : (p1 mA - p1 zA, p2 mA - p2 zA, p3 mA - p3 zA) ≠ (p1 m1 - p1 y00, p2 m1 - p2 y00, p3 m1 - p3 y00))
    (hBne : (p1 mB - p1 zB, p2 mB - p2 zB, p3 mB - p3 zB) ≠ (p1 m1 - p1 y00, p2 m1 - p2 y00, p3 m1 - p3 y00))
    (hA1 : (p1 mA - p1 zA) + (p3 mA - p3 zA) * (p1 m1 - p1 y00) > 0)
    (hA2 : (p2 mA - p2 zA) + (p3 mA - p3 zA) * (p2 m1 - p2 y00) < 0)
    (hB1 : (p1 mB - p1 zB) + (p3 mB - p3 zB) * (p1 m1 - p1 y00) < 0)
    (hB2 : (p2 mB - p2 zB) + (p3 mB - p3 zB) * (p2 m1 - p2 y00) > 0)
    (h11_00_22 : ¬(p1 m1 + p1 m1 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y00 + p3 y22))
    (h11_02_12 : ¬(p1 m1 + p1 m1 ≤ p1 y02 + p1 y12 ∧ p2 m1 + p2 m1 ≤ p2 y02 + p2 y12 ∧ p3 m1 + p3 m1 ≤ p3 y02 + p3 y12)) :
    InFamily1 n m1 m2 := by
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have hp1_12_gt : p1 y12 ≥ p1 m1 + 1 := by
    clear h11_02_12 hp1_22_n1 hp2_02_or hy02_2_le2 hy22_2_le2 hy11_1_le2 hy00_3 hy11_3 hy22_2_le3
    rcases hmB with hmB_eq | hmB_eq <;> rw [hmB_eq] at hB1 hB2 hBne <;> rcases hpBS with rfl | rfl | rfl | rfl | rfl
    · rw [hy00] at hzB; rcases Option.some.inj hzB with rfl; exact absurd rfl hBne
    · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m1 - p3 y11 = 0 := by omega
      rw [h3z, Int.zero_mul] at hB1 hB2; clear h11_00_22; exact hp1_12_ge_11 (by omega)
    · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m1 - p3 y22 = 1 := by omega
      rw [h3z, Int.one_mul] at hB1 hB2; clear h11_00_22; omega
    · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m1 - p3 y02 = 0 := by omega
      rw [h3z, Int.zero_mul] at hB1 hB2; clear h11_00_22; omega
    · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m1 - p3 y12 = 0 := by omega
      rw [h3z, Int.zero_mul] at hB1 hB2; clear h11_00_22; omega
    · rw [hy00] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y00 = 0 := by omega
      rw [h3z, Int.zero_mul] at hB1 hB2; clear h11_00_22; omega
    · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y11 = 1 := by omega
      rw [h3z, Int.one_mul] at hB1 hB2; clear h11_00_22; exact hp1_12_ge_11 (by omega)
    · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y22 = 2 := by omega
      rw [h3z] at hB1 hB2; omega
    · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y02 = 1 := by omega
      rw [h3z, Int.one_mul] at hB1 hB2; clear h11_00_22; omega
    · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y12 = 1 := by omega
      rw [h3z, Int.one_mul] at hB1 hB2; clear h11_00_22; omega
  have hy22_exact : p1 y22 = p1 m1 + (p1 m1 - p1 m2) ∧ p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2) + 1 := by
    clear hp1_22_n1 hp2_02_or hp1_12_ge_11 hB1 hB2 hBne hmB hzB hy00_3 hy11_3 hy22_2_le2 hy22_2_le3
    rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hA1 hA2 hAne <;> rcases hpAS with rfl | rfl | rfl | rfl | rfl
    · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl; exact absurd rfl hAne
    · rw [hy11] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m1 - p3 y11 = 0 := by omega
      rw [h3z, Int.zero_mul] at hA1 hA2; clear h11_00_22 h11_02_12; omega
    · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m1 - p3 y22 = 1 := by omega
      rw [h3z, Int.one_mul] at hA1 hA2; clear h11_00_22 h11_02_12; omega
    · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m1 - p3 y02 = 0 := by omega
      rw [h3z, Int.zero_mul] at hA1 hA2; clear h11_00_22; omega
    · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m1 - p3 y12 = 0 := by omega
      rw [h3z, Int.zero_mul] at hA1 hA2; clear h11_00_22 h11_02_12; omega
    · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y00 = 0 := by omega
      rw [h3z, Int.zero_mul] at hA1 hA2; clear h11_00_22 h11_02_12; omega
    · rw [hy11] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y11 = 1 := by omega
      rw [h3z, Int.one_mul] at hA1 hA2; clear h11_00_22 h11_02_12; omega
    · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y22 = 2 := by omega
      rw [h3z] at hA1 hA2; clear h11_02_12; omega
    · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y02 = 1 := by omega
      rw [h3z, Int.one_mul] at hA1 hA2; clear h11_00_22; omega
    · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y12 = 1 := by omega
      rw [h3z, Int.one_mul] at hA1 hA2; clear h11_00_22 h11_02_12; omega
  have hp1_y00_ge0 : p1 y00 ≥ 0 := by simp only [p1]; omega
  have hm1_c2_eq : m1.c2 = n.c2 - 1 := by
    have hm1_le : m1.c2 ≤ n.c2 - 1 := by
      apply Classical.byContradiction; intro hgt
      have hm1_eq : m1.c2 = n.c2 := by omega
      have hlt : p1 y22 < p3 m1 - 1 := by
        clear h11_00_22 h11_02_12 hp2_02_or hp1_22_n1 hp1_12_ge_11; omega
      have := hp1_22_n1 hlt
      clear h11_00_22 h11_02_12 hp2_02_or hp1_22_n1 hp1_12_ge_11; omega
    apply Classical.byContradiction; intro hne2
    have hm1_lt : m1.c2 ≤ n.c2 - 2 := by omega
    have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := by
      clear h11_00_22 h11_02_12 hp1_22_n1 hp1_12_ge_11
      rcases hp2_02_or with h | h <;> omega
    clear h11_00_22 hp2_02_or hp1_22_n1 hp1_12_ge_11; omega
  have hn1_eq : (n.c1 : Int) = p1 m1 + (p1 m1 - p1 m2) := by
    clear h11_00_22 h11_02_12 hp2_02_or hp1_12_ge_11
    have hp1_lt_p3 : p1 y22 < p3 m1 - 1 := by omega
    have := hp1_22_n1 hp1_lt_p3; omega
  have hm1_c2_ge2 : m1.c2 ≥ 2 := by clear h11_00_22 h11_02_12 hp1_22_n1 hp2_02_or hp1_12_ge_11; omega
  clear h11_00_22 h11_02_12 hp1_22_n1 hp2_02_or hp1_12_ge_11 hB1 hB2 hBne hmB hzB hA1 hA2 hAne hmA hzA
  refine ⟨m1.c1 - m2.c1 - 1, n.c1 - (3 + 2 * (m1.c1 - m2.c1 - 1)), n.c2 - 3,
          n.c3 - (5 + 2 * (m1.c1 - m2.c1 - 1)), ?_, ?_, ?_⟩
  · cases n; dsimp only at *; congr 1 <;> omega
  · cases m1; dsimp only at *; congr 1 <;> omega
  · cases m2; dsimp only at *; congr 1 <;> omega

private theorem case2a_single22_y00_some (n m1 m2 y00 y11 y22 y02 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hc1 : p3 m2 - p3 m1 = 1)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy11 : candYij n m1 m2 1 1 = some y11)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy02 : candYij n m1 m2 0 2 = some y02)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2)) (hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2))
    (hp3_00 : p3 y00 = p3 m1 + 1) (hp3_11_eq : p3 y11 = p3 m1) :
    Weighted n m1 m2 ∨ InFamily1 n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hdp3 : p3 m1 < p3 m2 := by omega
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  obtain ⟨_, hy22_1_lb, hy22_1_le1, hy22_1_le3, hy22_2_lb, hy22_2_le2, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  obtain ⟨_, hy02_1, hy02_2_lb, hy02_2_le2, hy02_2_le3, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, hy12_1_le1, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  obtain ⟨_, hy11_1_lb, hy11_1_le1, hy11_1_le2, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
  have hp1_12_le_2 : p1 y12 ≤ p2 y12 := by simp only [p1, p2]; omega
  have hp1_11_le_2 : p1 y11 ≤ p2 y11 := by simp only [p1, p2]; omega
  have hp1_22_eq : p1 y22 = min (n.c1 : Int) (p3 m1 - 1) := by
    have := hy22_1_lb (min (n.c1 : Int) (p3 m1 - 1)) (by omega) (by omega); omega
  have hp1_22_n1 : p1 y22 < p3 m1 - 1 → p1 y22 = (n.c1 : Int) := by intro hlt; omega
  have hp2_02_or : p2 y02 ≥ p1 m1 - 1 + n.c2 ∨ p2 y02 ≥ p3 m2 - 1 := by
    have := hy02_2_lb (min (p1 m1 - 1 + n.c2) (p3 m2 - 1)) (by omega) (by omega); omega
  have hp1_12_ge_11 : p1 y11 ≥ p1 m1 + 1 → p1 y12 ≥ p1 m1 + 1 := by
    intro h11
    exact hy12_1_lb (p1 m1 + 1) (by omega) (by omega)
  clear hy22_1_lb hy22_2_lb hy02_2_lb hy12_1_lb hy11_1_lb hp1_22_eq
  have hm2_c2_n2 : m2.c2 = n.c2 - 1 ∧ m2.c3 = n.c3 := by omega
  have hp2_y00_eq : p2 y00 = p2 m2 := by omega
  have hy00_mem : y00 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) y00 hy00
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  let d0 : Int × Int × Int := (p1 m1 - p1 y00, p2 m1 - p2 y00, p3 m1 - p3 y00)
  have hd0_3 : d0.2.2 = -1 := by dsimp only [d0]; omega
  have hd0_1 : 0 ≤ d0.1 := by dsimp only [d0]; omega
  have hd0_2 : 0 ≤ d0.2.1 := by dsimp only [d0]; omega
  have hd0_pos : d0.1 + d0.2.1 > 0 := by dsimp only [d0]; omega
  let diffs_ne := (basisDiffs n m1 m2 S).filter (fun d => !decide (d = d0))
  let L := diffs_ne.map (fun d => (d.1 + d.2.2 * d0.1, d.2.1 + d.2.2 * d0.2.1))
  rcases feas_2d_pos_or_obs L with ⟨a', b', ha', hb', hposL⟩ | ⟨q, hqL, hq1, hq2⟩ | ⟨qA, hqAL, qB, hqBL, hA1, hA2, hB1, hB2, hcr⟩
  · left
    refine slice_plane_d0 n m1 m2 S hdom d0 hd0_3 hd0_1 hd0_2 hd0_pos a' b' ha' hb' ?_
    intro d hd hne
    have hqm : (d.1 + d.2.2 * d0.1, d.2.1 + d.2.2 * d0.2.1) ∈ L :=
      List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hne]⟩, rfl⟩
    exact hposL _ hqm
  · exfalso
    rcases List.mem_map.mp hqL with ⟨d, hd, hdeq⟩
    have hd_f := List.mem_filter.mp hd
    have hne : d ≠ d0 := by intro hc; have hft := hd_f.2; simp only [hc] at hft; cases hft
    rcases (mem_basisDiffs n m1 m2 S d).mp hd_f.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
    dsimp only at hdeq hne; rw [← hdeq] at hq1 hq2; dsimp only [d0] at hq1 hq2 hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
    by_cases h11_00_22 : p1 m1 + p1 m1 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y00 + p3 y22
    · exact no2Psum_elim n m1 m2 m1 m1 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem h11_00_22.1 h11_00_22.2.1 h11_00_22.2.2
    · clear hv hdom hNo hy00_mem hy22_mem hy02_mem hy12_mem hy11_mem hm1 hm2 hp1_12_le_2 hp1_11_le_2 hp1_22_n1 hp2_02_or hp1_12_ge_11
      rcases hm with hm_eq | hm_eq <;> rw [hm_eq] at hq1 hq2 hne <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
      · rw [hy00] at hz; rcases Option.some.inj hz with rfl; exact hne rfl
      · rw [hy11] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m1 - p3 y11 = 0 := by omega
        rw [h3z, Int.zero_mul] at hq1 hq2; clear h11_00_22; omega
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m1 - p3 y22 = 1 := by omega
        rw [h3z, Int.one_mul] at hq1 hq2; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m1 - p3 y02 = 0 := by omega
        rw [h3z, Int.zero_mul] at hq1 hq2; clear h11_00_22; omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m1 - p3 y12 = 0 := by omega
        rw [h3z, Int.zero_mul] at hq1 hq2; clear h11_00_22; omega
      · rw [hy00] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m2 - p3 y00 = 0 := by omega
        rw [h3z, Int.zero_mul] at hq1 hq2; clear h11_00_22; omega
      · rw [hy11] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m2 - p3 y11 = 1 := by omega
        rw [h3z, Int.one_mul] at hq1 hq2; clear h11_00_22; omega
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m2 - p3 y22 = 2 := by omega
        rw [h3z] at hq1 hq2; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m2 - p3 y02 = 1 := by omega
        rw [h3z, Int.one_mul] at hq1 hq2; clear h11_00_22; omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl
        have h3z : p3 m2 - p3 y12 = 1 := by omega
        rw [h3z, Int.one_mul] at hq1 hq2; clear h11_00_22; omega
  · by_cases h11_00_22 : p1 m1 + p1 m1 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y00 + p3 y22
    · exfalso; exact no2Psum_elim n m1 m2 m1 m1 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem h11_00_22.1 h11_00_22.2.1 h11_00_22.2.2
    · by_cases h11_02_12 : p1 m1 + p1 m1 ≤ p1 y02 + p1 y12 ∧ p2 m1 + p2 m1 ≤ p2 y02 + p2 y12 ∧ p3 m1 + p3 m1 ≤ p3 y02 + p3 y12
      · exfalso; exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem h11_02_12.1 h11_02_12.2.1 h11_02_12.2.2
      · rcases List.mem_map.mp hqAL with ⟨dA, hdA, hAeq⟩
        have hdA_f := List.mem_filter.mp hdA
        have hAne : dA ≠ d0 := by intro hc; have hft := hdA_f.2; simp only [hc] at hft; cases hft
        rcases (mem_basisDiffs n m1 m2 S dA).mp hdA_f.1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
        have hqA1 : qA.1 = (p1 mA - p1 zA) + (p3 mA - p3 zA) * (p1 m1 - p1 y00) := by rw [← hAeq]
        have hqA2 : qA.2 = (p2 mA - p2 zA) + (p3 mA - p3 zA) * (p2 m1 - p2 y00) := by rw [← hAeq]
        rw [hqA1] at hA1; rw [hqA2] at hA2
        rcases List.mem_map.mp hqBL with ⟨dB, hdB, hBeq⟩
        have hdB_f := List.mem_filter.mp hdB
        have hBne : dB ≠ d0 := by intro hc; have hft := hdB_f.2; simp only [hc] at hft; cases hft
        rcases (mem_basisDiffs n m1 m2 S dB).mp hdB_f.1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
        have hqB1 : qB.1 = (p1 mB - p1 zB) + (p3 mB - p3 zB) * (p1 m1 - p1 y00) := by rw [← hBeq]
        have hqB2 : qB.2 = (p2 mB - p2 zB) + (p3 mB - p3 zB) * (p2 m1 - p2 y00) := by rw [← hBeq]
        rw [hqB1] at hB1; rw [hqB2] at hB2
        dsimp only [d0] at hAne hBne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA hmB
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpAS hpBS
        clear hv hdom hNo hy00_mem hy22_mem hy02_mem hy12_mem hy11_mem hm1 hm2 hcr hqA1 hqA2 hqB1 hqB2 hp1_12_le_2 hp1_11_le_2
        exact Or.inr (case2a_single22_y00_pair n m1 m2 y00 y11 y22 y02 y12 hdp1 hdp2 hc1
          hy00 hy11 hy22 hy02 hy12 hm1_box hm2_box hy00_1 hy00_2 hy00_3 hy22_1_le1 hy22_1_le3 hy22_2_le2 hy22_2_le3 hy22_3
          hy02_1 hy02_2_le2 hy02_3 hy12_1_le1 hy12_1_le2 hy12_2 hy12_3 hy11_1_le2 hy11_2 hy11_3
          hp1_22_n1 hp2_02_or hp1_12_ge_11 hm2_c2_n2 hp2_y00_eq hp1_22 hp2_22 hp3_00 hp3_11_eq
          mA mB zA zB hmA hmB pA pB hpAS hpBS hzA hzB hAne hBne hA1 hA2 hB1 hB2
          h11_00_22 h11_02_12)

private theorem case2a_single22_d0_11_pair (n m1 m2 y11 y22 y02 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hc1 : p3 m2 - p3 m1 = 1)
    (hy00_cond : ∀ y00, candYij n m1 m2 0 0 = some y00 → p1 y00 ≤ p1 y11 ∧ p2 y00 = p2 y11 ∧ p3 y00 = p3 y11)
    (hy11 : candYij n m1 m2 1 1 = some y11) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy12 : candYij n m1 m2 1 2 = some y12)
    (hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3)
    (hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3)
    (hy11_1_le1 : p1 y11 ≤ (n.c1 : Int)) (hy11_1_le2 : p1 y11 ≤ p2 m2 - 1) (hy11_2 : p2 y11 = p2 m2 - 1) (hy11_3 : p3 y11 = p2 m2 - 1 + n.c3)
    (hy22_1_le1 : p1 y22 ≤ (n.c1 : Int)) (hy22_1_le3 : p1 y22 ≤ p3 m1 - 1) (hy22_2_le2 : p2 y22 ≤ (n.c1 : Int) + n.c2) (hy22_2_le3 : p2 y22 ≤ p3 m1 - 1) (hy22_3 : p3 y22 = p3 m1 - 1)
    (hy02_1 : p1 y02 = p1 m1 - 1) (hy02_2_le2 : p2 y02 ≤ p1 m1 - 1 + n.c2) (hy02_2_le3 : p2 y02 ≤ p3 m2 - 1) (hy02_3 : p3 y02 = p3 m2 - 1)
    (hy12_1_le1 : p1 y12 ≤ (n.c1 : Int)) (hy12_1_le2 : p1 y12 ≤ p2 m1 - 1) (hy12_2 : p2 y12 = p2 m1 - 1) (hy12_3 : p3 y12 = p3 m2 - 1)
    (hp2_22_p3 : p2 y22 < (n.c1 : Int) + n.c2 → p2 y22 = p3 m1 - 1)
    (_hp1_12_ge_11 : p1 y11 ≥ p1 m1 + 1 → p1 y12 ≥ p1 m1 + 1)
    (hp2_m2_pos : p2 m2 ≥ 1) (hm2_c2_pos : m2.c2 ≥ 1)
    (hp1_11_ge_m2 : p1 y11 ≥ p1 m2)
    (hp1_11_eq_m2_impl : m2.c2 ≥ 2 → p1 y11 ≥ p1 m2 + 1)
    (hp1_12_ge_m1 : p1 m1 + 1 ≤ (n.c1 : Int) → m1.c2 ≥ 2 → p1 y12 ≥ p1 m1 + 1)
    (hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2)) (hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2))
    (hp3_11 : p3 y11 = p3 m1 + 1) (hp1_11_le : p1 y11 ≤ p1 m1)
    (mA mB zA zB : Vec3) (hmA : mA = m1 ∨ mA = m2) (hmB : mB = m1 ∨ mB = m2)
    (pA pB : Nat × Nat)
    (hpAS : pA = (0, 0) ∨ pA = (1, 1) ∨ pA = (2, 2) ∨ pA = (0, 2) ∨ pA = (1, 2))
    (hpBS : pB = (0, 0) ∨ pB = (1, 1) ∨ pB = (2, 2) ∨ pB = (0, 2) ∨ pB = (1, 2))
    (hzA : candYij n m1 m2 pA.1 pA.2 = some zA) (hzB : candYij n m1 m2 pB.1 pB.2 = some zB)
    (hAne : (p1 mA - p1 zA, p2 mA - p2 zA, p3 mA - p3 zA) ≠ (p1 m1 - p1 y11, p2 m1 - p2 y11, p3 m1 - p3 y11))
    (hBne : (p1 mB - p1 zB, p2 mB - p2 zB, p3 mB - p3 zB) ≠ (p1 m1 - p1 y11, p2 m1 - p2 y11, p3 m1 - p3 y11))
    (hA1 : (p1 mA - p1 zA) + (p3 mA - p3 zA) * (p1 m1 - p1 y11) > 0)
    (hA2 : (p2 mA - p2 zA) + (p3 mA - p3 zA) * (p2 m1 - p2 y11) < 0)
    (hB1 : (p1 mB - p1 zB) + (p3 mB - p3 zB) * (p1 m1 - p1 y11) < 0)
    (hB2 : (p2 mB - p2 zB) + (p3 mB - p3 zB) * (p2 m1 - p2 y11) > 0)
    (h11_11_22 : ¬(p1 m1 + p1 m1 ≤ p1 y11 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y11 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y11 + p3 y22))
    (h11_02_12 : ¬(p1 m1 + p1 m1 ≤ p1 y02 + p1 y12 ∧ p2 m1 + p2 m1 ≤ p2 y02 + p2 y12 ∧ p3 m1 + p3 m1 ≤ p3 y02 + p3 y12))
    (h12_02_11 : ¬(p1 m1 + p1 m2 ≤ p1 y02 + p1 y11 ∧ p2 m1 + p2 m2 ≤ p2 y02 + p2 y11 ∧ p3 m1 + p3 m2 ≤ p3 y02 + p3 y11)) :
    InFamily2 n m1 m2 := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := by
    clear h11_02_12 h12_02_11 hp2_22_p3 hp1_11_eq_m2_impl hp1_12_ge_m1 hB1 hB2 hBne hmB hzB
    rcases hmA with hmA_eq | hmA_eq <;> rw [hmA_eq] at hA1 hA2 hAne <;> rcases hpAS with rfl | rfl | rfl | rfl | rfl
    · have hyz := hy00_cond zA hzA
      have h3z : p3 m1 - p3 zA = -1 := by omega
      rw [h3z] at hA1 hA2; clear h11_11_22; omega
    · rw [hy11] at hzA; rcases Option.some.inj hzA with rfl; exact absurd rfl hAne
    · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m1 - p3 y22 = 1 := by omega
      rw [h3z, Int.one_mul] at hA1 hA2; omega
    · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m1 - p3 y02 = 0 := by omega
      rw [h3z, Int.zero_mul] at hA1 hA2; clear h11_11_22; omega
    · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m1 - p3 y12 = 0 := by omega
      rw [h3z, Int.zero_mul] at hA1 hA2; clear h11_11_22; omega
    · obtain ⟨_, hz1, _, _⟩ := candYij_eval_00 n m1 m2 zA hm1 hm2 (by omega) hzA
      have hyz := hy00_cond zA hzA
      have h3z : p3 m2 - p3 zA = 0 := by omega
      rw [h3z, Int.zero_mul] at hA1 hA2; clear h11_11_22; omega
    · rw [hy11] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y11 = 0 := by omega
      rw [h3z, Int.zero_mul] at hA1 hA2; clear h11_11_22; omega
    · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y22 = 2 := by omega
      rw [h3z] at hA1 hA2; omega
    · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y02 = 1 := by omega
      rw [h3z, Int.one_mul] at hA1 hA2; clear h11_11_22; omega
    · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl
      have h3z : p3 m2 - p3 y12 = 1 := by omega
      rw [h3z, Int.one_mul] at hA1 hA2; clear h11_11_22; omega
  have hp1_11_eq_m2 : p1 y11 = p1 m2 := by
    clear h11_11_22 h11_02_12 hp2_22_p3 hp1_11_eq_m2_impl hp1_12_ge_m1
    apply Classical.byContradiction; intro hne_m2
    have hge : p1 y11 ≥ p1 m2 + 1 := by omega
    omega
  have hm2_c2_eq1 : m2.c2 = 1 := by
    clear h11_11_22 h11_02_12 h12_02_11 hp2_22_p3 hp1_12_ge_m1
    apply Classical.byContradiction; intro hne1
    have : p1 y11 ≥ p1 m2 + 1 := hp1_11_eq_m2_impl (by omega)
    omega
  have hy22_exact : p1 y22 ≥ 2 * p1 m1 - p1 m2 + 1 ∧ p2 y22 = 2 * p2 m1 - p2 m2 := by
    clear hp2_22_p3 hp1_11_eq_m2_impl hp1_12_ge_m1 hA1 hA2 hAne hmA hzA
    rcases hmB with hmB_eq | hmB_eq <;> rw [hmB_eq] at hB1 hB2 hBne <;> rcases hpBS with rfl | rfl | rfl | rfl | rfl
    · have hyz := hy00_cond zB hzB
      have h3z : p3 m1 - p3 zB = -1 := by omega
      rw [h3z] at hB1 hB2; clear h11_11_22 h11_02_12 h12_02_11; omega
    · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl; exact absurd rfl hBne
    · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m1 - p3 y22 = 1 := by omega
      rw [h3z, Int.one_mul] at hB1 hB2; clear h11_02_12 h12_02_11; omega
    · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m1 - p3 y02 = 0 := by omega
      rw [h3z, Int.zero_mul] at hB1 hB2; clear h11_11_22 h11_02_12 h12_02_11; omega
    · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m1 - p3 y12 = 0 := by omega
      rw [h3z, Int.zero_mul] at hB1 hB2; clear h11_11_22 h12_02_11; omega
    · obtain ⟨_, hz1, _, _⟩ := candYij_eval_00 n m1 m2 zB hm1 hm2 (by omega) hzB
      have hyz := hy00_cond zB hzB
      have h3z : p3 m2 - p3 zB = 0 := by omega
      rw [h3z, Int.zero_mul] at hB1 hB2; clear h11_11_22 h11_02_12 h12_02_11; omega
    · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y11 = 0 := by omega
      rw [h3z, Int.zero_mul] at hB1 hB2; clear h11_11_22 h11_02_12 h12_02_11; omega
    · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y22 = 2 := by omega
      rw [h3z] at hB1 hB2; clear h11_02_12 h12_02_11; omega
    · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y02 = 1 := by omega
      rw [h3z, Int.one_mul] at hB1 hB2; clear h11_11_22 h11_02_12 h12_02_11; omega
    · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
      have h3z : p3 m2 - p3 y12 = 1 := by omega
      rw [h3z, Int.one_mul] at hB1 hB2; clear h11_11_22 h12_02_11; omega
  have hm2_c1_0 : m2.c1 = 0 := by
    clear h11_11_22 h11_02_12 h12_02_11 hp2_22_p3 hp1_11_eq_m2_impl hp1_12_ge_m1
    apply Classical.byContradiction; intro hne0
    obtain ⟨y00, hy00⟩ := candYij_isSome_00 n m1 m2 hv (by omega) (by omega)
    obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
    have hyz := hy00_cond y00 hy00
    omega
  have hm1_c2_eq1 : m1.c2 = 1 := by
    have hm1_c2_ge1 : m1.c2 ≥ 1 := by
      have hp12_22 : p1 y22 ≤ p2 y22 := by simp only [p1, p2]; omega
      clear h11_11_22 h11_02_12 h12_02_11 hp2_22_p3 hp1_11_eq_m2_impl hp1_12_ge_m1; omega
    have hp1_12_le_m1 : p1 y12 ≤ p1 m1 := by
      clear h11_11_22 h12_02_11 hp2_22_p3 hp1_11_eq_m2_impl hp1_12_ge_m1; omega
    have hm1_c2_le1 : m1.c2 ≤ 1 := by
      apply Classical.byContradiction; intro hge2
      have h_ge : p1 y12 ≥ p1 m1 + 1 := hp1_12_ge_m1 (by clear h11_11_22 h11_02_12 h12_02_11 hp2_22_p3; omega) (by omega)
      omega
    omega
  have hm1_c3_eq : (m1.c3 : Int) = (m1.c1 : Int) + 1 := by
    clear h11_11_22 h11_02_12 h12_02_11 hp1_11_eq_m2_impl hp1_12_ge_m1
    have hlt_n12 : p2 y22 < (n.c1 : Int) + n.c2 := by omega
    have := hp2_22_p3 hlt_n12; omega
  clear h11_11_22 h11_02_12 h12_02_11 hp2_22_p3 hp1_11_eq_m2_impl hp1_12_ge_m1 hA1 hA2 hAne hB1 hB2 hBne hmA hmB hzA hzB
  refine ⟨m1.c1 - 1, n.c1 - (3 + 2 * (m1.c1 - 1)), n.c2 - 3, ?_, ?_, ?_⟩
  · cases n; dsimp only at *; congr 1 <;> omega
  · cases m1; dsimp only at *; congr 1 <;> omega
  · cases m2; dsimp only at *; congr 1 <;> omega

private theorem case2a_single22_d0_11_gt (n m1 m2 y11 y22 y02 y12 : Vec3)
    (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (_hdp3 : p3 m1 < p3 m2) (hc1 : p3 m2 - p3 m1 = 1)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy00_cond : ∀ y00, candYij n m1 m2 0 0 = some y00 → p1 y00 ≤ p1 y11 ∧ p2 y00 = p2 y11 ∧ p3 y00 = p3 y11)
    (hy11 : candYij n m1 m2 1 1 = some y11) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy12 : candYij n m1 m2 1 2 = some y12)
    (hy11_2 : p2 y11 = p2 m2 - 1) (hy11_3 : p3 y11 = p2 m2 - 1 + n.c3)
    (_hy22_2_le3 : p2 y22 ≤ p3 m1 - 1) (hy22_3 : p3 y22 = p3 m1 - 1)
    (hy02_1 : p1 y02 = p1 m1 - 1) (_hy02_2_le3 : p2 y02 ≤ p3 m2 - 1) (hy02_3 : p3 y02 = p3 m2 - 1)
    (hy12_2 : p2 y12 = p2 m1 - 1) (hy12_3 : p3 y12 = p3 m2 - 1)
    (hp1_12_ge_11 : p1 y11 ≥ p1 m1 + 1 → p1 y12 ≥ p1 m1 + 1)
    (hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2)) (hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2))
    (hp3_11 : p3 y11 = p3 m1 + 1) (hp1_11_gt : p1 y11 ≥ p1 m1 + 1)
    (h11_11_22 : ¬(p1 m1 + p1 m1 ≤ p1 y11 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y11 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y11 + p3 y22))
    (h11_02_12 : ¬(p1 m1 + p1 m1 ≤ p1 y02 + p1 y12 ∧ p2 m1 + p2 m1 ≤ p2 y02 + p2 y12 ∧ p3 m1 + p3 m1 ≤ p3 y02 + p3 y12)) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hp2_22_exact : p2 y22 = p2 m1 + (p2 m1 - p2 m2) := by
    clear h11_02_12 hp1_12_ge_11; omega
  have hp2_02_le : p2 y02 ≤ p2 m1 := by
    have hp1_12_gt : p1 y12 ≥ p1 m1 + 1 := hp1_12_ge_11 (by omega)
    clear h11_11_22 hp1_12_ge_11 hp2_22_exact; omega
  clear h11_11_22 h11_02_12 hp1_12_ge_11
  let bNat : Nat := (p2 m1 - p2 m2).toNat
  have hbNat : (bNat : Int) = p2 m1 - p2 m2 := Int.toNat_of_nonneg (by omega)
  refine slice_lex_u1_eps n m1 m2 S hdom 2 (2 * bNat + 1) (by omega) ?_
  intro d hd hd_not
  rcases (mem_basisDiffs n m1 m2 S d).mp hd with ⟨m, hm, p, hpS, z, hz, rfl⟩
  dsimp only at hd_not ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
  have hc_val : ((2 * bNat + 1 : Nat) : Int) = 2 * (p2 m1 - p2 m2) + 1 := by omega
  rw [hc_val]
  rcases hm with hm_eq | hm_eq <;> rw [hm_eq] at hd_not ⊢ <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
  · have hyz := hy00_cond z hz
    have h3 : p3 m1 - p3 z = -1 := by omega
    rw [h3]; omega
  · rw [hy11] at hz; rcases Option.some.inj hz with rfl
    have h3 : p3 m1 - p3 y11 = -1 := by omega
    rw [h3]; omega
  · rw [hy22] at hz; rcases Option.some.inj hz with rfl
    have h3 : p3 m1 - p3 y22 = 1 := by omega
    rw [h3, Int.one_mul]; omega
  · rw [hy02] at hz; rcases Option.some.inj hz with rfl
    have h3 : p3 m1 - p3 y02 = 0 := by omega
    rw [h3, Int.zero_mul]; omega
  · rw [hy12] at hz; rcases Option.some.inj hz with rfl
    have h3 : p3 m1 - p3 y12 = 0 := by omega
    rw [h3, Int.zero_mul]; omega
  · have hyz := hy00_cond z hz
    have h3 : p3 m2 - p3 z = 0 := by omega
    rw [h3, Int.zero_mul]; omega
  · rw [hy11] at hz; rcases Option.some.inj hz with rfl
    have h3 : p3 m2 - p3 y11 = 0 := by omega
    rw [h3, Int.zero_mul]; omega
  · rw [hy22] at hz; rcases Option.some.inj hz with rfl
    have h3 : p3 m2 - p3 y22 = 2 := by omega
    rw [h3]; omega
  · rw [hy02] at hz; rcases Option.some.inj hz with rfl
    have h3 : p3 m2 - p3 y02 = 1 := by omega
    rw [h3, Int.one_mul]; omega
  · rw [hy12] at hz; rcases Option.some.inj hz with rfl
    have h3 : p3 m2 - p3 y12 = 1 := by omega
    rw [h3, Int.one_mul]; omega

private theorem case2a_single22_d0_11 (n m1 m2 y11 y22 y02 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hc1 : p3 m2 - p3 m1 = 1)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy00_cond : ∀ y00, candYij n m1 m2 0 0 = some y00 → p1 y00 ≤ p1 y11 ∧ p2 y00 = p2 y11 ∧ p3 y00 = p3 y11)
    (hy11 : candYij n m1 m2 1 1 = some y11) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy12 : candYij n m1 m2 1 2 = some y12)
    (hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2)) (hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2))
    (hp3_11 : p3 y11 = p3 m1 + 1) :
    Weighted n m1 m2 ∨ InFamily2 n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hdp3 : p3 m1 < p3 m2 := by omega
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy11_1_lb, hy11_1_le1, hy11_1_le2, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
  obtain ⟨_, hy22_1_lb, hy22_1_le1, hy22_1_le3, hy22_2_lb, hy22_2_le2, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  obtain ⟨_, hy02_1, hy02_2_lb, hy02_2_le2, hy02_2_le3, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, hy12_1_le1, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  have hp1_11_le_2 : p1 y11 ≤ p2 y11 := by simp only [p1, p2]; omega
  have hp1_12_le_2 : p1 y12 ≤ p2 y12 := by simp only [p1, p2]; omega
  have hp2_22_p3 : p2 y22 < (n.c1 : Int) + n.c2 → p2 y22 = p3 m1 - 1 := by
    have := hy22_2_lb (min ((n.c1 : Int) + n.c2) (p3 m1 - 1)) (by omega) (by omega)
    intro hlt; omega
  have hp1_12_ge_11 : p1 y11 ≥ p1 m1 + 1 → p1 y12 ≥ p1 m1 + 1 := by
    intro h11; exact hy12_1_lb (p1 m1 + 1) (by omega) (by omega)
  have hp2_m2_pos : p2 m2 ≥ 1 := by
    have : p2 y11 = (y11.c1 : Int) + y11.c2 := rfl
    omega
  have hm2_c2_pos : m2.c2 ≥ 1 := by
    apply Classical.byContradiction; intro hm2c2_0
    have hm2_c1_pos : m2.c1 ≥ 1 := by
      have : p2 y11 = (y11.c1 : Int) + y11.c2 := rfl
      omega
    obtain ⟨y00, hy00⟩ := candYij_isSome_00 n m1 m2 hv (by omega) (by omega)
    obtain ⟨_, _, hy00_2, _⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
    have hyz := hy00_cond y00 hy00
    have hn2 : n.c2 > 0 := hv.2.1
    omega
  have hp1_11_ge_m2 : p1 y11 ≥ p1 m2 := hy11_1_lb (p1 m2) (by omega) (by omega)
  have hp1_11_eq_m2_impl : m2.c2 ≥ 2 → p1 y11 ≥ p1 m2 + 1 := by
    intro hc2; exact hy11_1_lb (p1 m2 + 1) (by omega) (by omega)
  have hp1_12_ge_m1 : p1 m1 + 1 ≤ (n.c1 : Int) → m1.c2 ≥ 2 → p1 y12 ≥ p1 m1 + 1 :=
    fun h1 h2 => hy12_1_lb (p1 m1 + 1) h1 (by omega)
  clear hy11_1_lb hy22_1_lb hy22_2_lb hy02_2_lb hy12_1_lb
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  by_cases hp1_11_le : p1 y11 ≤ p1 m1
  · let d0 : Int × Int × Int := (p1 m1 - p1 y11, p2 m1 - p2 y11, p3 m1 - p3 y11)
    have hd0_3 : d0.2.2 = -1 := by dsimp only [d0]; omega
    have hd0_1 : 0 ≤ d0.1 := by dsimp only [d0]; omega
    have hd0_2 : 0 ≤ d0.2.1 := by dsimp only [d0]; omega
    have hd0_pos : d0.1 + d0.2.1 > 0 := by dsimp only [d0]; omega
    let diffs_ne := (basisDiffs n m1 m2 S).filter (fun d => !decide (d = d0))
    let L := diffs_ne.map (fun d => (d.1 + d.2.2 * d0.1, d.2.1 + d.2.2 * d0.2.1))
    rcases feas_2d_pos_or_obs L with ⟨a', b', ha', hb', hposL⟩ | ⟨q, hqL, hq1, hq2⟩ | ⟨qA, hqAL, qB, hqBL, hA1, hA2, hB1, hB2, hcr⟩
    · left
      refine slice_plane_d0 n m1 m2 S hdom d0 hd0_3 hd0_1 hd0_2 hd0_pos a' b' ha' hb' ?_
      intro d hd hne
      have hqm : (d.1 + d.2.2 * d0.1, d.2.1 + d.2.2 * d0.2.1) ∈ L :=
        List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hne]⟩, rfl⟩
      exact hposL _ hqm
    · exfalso
      rcases List.mem_map.mp hqL with ⟨d, hd, hdeq⟩
      have hd_f := List.mem_filter.mp hd
      have hne : d ≠ d0 := by intro hc; have hft := hd_f.2; simp only [hc] at hft; cases hft
      rcases (mem_basisDiffs n m1 m2 S d).mp hd_f.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
      dsimp only at hdeq hne; rw [← hdeq] at hq1 hq2; dsimp only [d0] at hq1 hq2 hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
      by_cases h11_11_22 : p1 m1 + p1 m1 ≤ p1 y11 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y11 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y11 + p3 y22
      · exact no2Psum_elim n m1 m2 m1 m1 y11 y22 hNo (by simp) (by simp) hy11_mem hy22_mem h11_11_22.1 h11_11_22.2.1 h11_11_22.2.2
      · by_cases h12_02_11 : p1 m1 + p1 m2 ≤ p1 y02 + p1 y11 ∧ p2 m1 + p2 m2 ≤ p2 y02 + p2 y11 ∧ p3 m1 + p3 m2 ≤ p3 y02 + p3 y11
        · exact no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem h12_02_11.1 h12_02_11.2.1 h12_02_11.2.2
        · clear hdom hNo hy11_mem hy22_mem hy02_mem hy12_mem hp1_11_le_2 hp1_12_le_2 hp2_22_p3 hp1_12_ge_11 hp1_11_eq_m2_impl
          rcases hm with hm_eq | hm_eq <;> rw [hm_eq] at hq1 hq2 hne <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
          · have hyz := hy00_cond z hz
            have h3z : p3 m1 - p3 z = -1 := by omega
            rw [h3z] at hq1 hq2
            have hp1z_lt : p1 z ≤ p1 y11 - 1 := by
              apply Classical.byContradiction; intro hge; apply hne
              refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
            clear h11_11_22 h12_02_11; omega
          · rw [hy11] at hz; rcases Option.some.inj hz with rfl; exact hne rfl
          · rw [hy22] at hz; rcases Option.some.inj hz with rfl
            have h3z : p3 m1 - p3 y22 = 1 := by omega
            rw [h3z, Int.one_mul] at hq1 hq2; clear h12_02_11; omega
          · rw [hy02] at hz; rcases Option.some.inj hz with rfl
            have h3z : p3 m1 - p3 y02 = 0 := by omega
            rw [h3z, Int.zero_mul] at hq1 hq2; clear h11_11_22 h12_02_11; omega
          · rw [hy12] at hz; rcases Option.some.inj hz with rfl
            have h3z : p3 m1 - p3 y12 = 0 := by omega
            rw [h3z, Int.zero_mul] at hq1 hq2; clear h11_11_22 h12_02_11; omega
          · obtain ⟨_, hz1, hz2, hz3⟩ := candYij_eval_00 n m1 m2 z hm1 hm2 (by omega) hz
            have hyz := hy00_cond z hz
            have h3z : p3 m2 - p3 z = 0 := by omega
            rw [h3z, Int.zero_mul] at hq1 hq2; clear h11_11_22 h12_02_11; omega
          · rw [hy11] at hz; rcases Option.some.inj hz with rfl
            have h3z : p3 m2 - p3 y11 = 0 := by omega
            rw [h3z, Int.zero_mul] at hq1 hq2; clear h11_11_22 h12_02_11; omega
          · rw [hy22] at hz; rcases Option.some.inj hz with rfl
            have h3z : p3 m2 - p3 y22 = 2 := by omega
            rw [h3z] at hq1 hq2; clear h12_02_11; omega
          · rw [hy02] at hz; rcases Option.some.inj hz with rfl
            have h3z : p3 m2 - p3 y02 = 1 := by omega
            rw [h3z, Int.one_mul] at hq1 hq2; clear h11_11_22; omega
          · rw [hy12] at hz; rcases Option.some.inj hz with rfl
            have h3z : p3 m2 - p3 y12 = 1 := by omega
            rw [h3z, Int.one_mul] at hq1 hq2; clear h11_11_22 h12_02_11; omega
    · by_cases h11_11_22 : p1 m1 + p1 m1 ≤ p1 y11 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y11 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y11 + p3 y22
      · exfalso; exact no2Psum_elim n m1 m2 m1 m1 y11 y22 hNo (by simp) (by simp) hy11_mem hy22_mem h11_11_22.1 h11_11_22.2.1 h11_11_22.2.2
      · by_cases h11_02_12 : p1 m1 + p1 m1 ≤ p1 y02 + p1 y12 ∧ p2 m1 + p2 m1 ≤ p2 y02 + p2 y12 ∧ p3 m1 + p3 m1 ≤ p3 y02 + p3 y12
        · exfalso; exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem h11_02_12.1 h11_02_12.2.1 h11_02_12.2.2
        · by_cases h12_02_11 : p1 m1 + p1 m2 ≤ p1 y02 + p1 y11 ∧ p2 m1 + p2 m2 ≤ p2 y02 + p2 y11 ∧ p3 m1 + p3 m2 ≤ p3 y02 + p3 y11
          · exfalso; exact no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem h12_02_11.1 h12_02_11.2.1 h12_02_11.2.2
          · rcases List.mem_map.mp hqAL with ⟨dA, hdA, hAeq⟩
            have hdA_f := List.mem_filter.mp hdA
            have hAne : dA ≠ d0 := by intro hc; have hft := hdA_f.2; simp only [hc] at hft; cases hft
            rcases (mem_basisDiffs n m1 m2 S dA).mp hdA_f.1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
            have hqA1 : qA.1 = (p1 mA - p1 zA) + (p3 mA - p3 zA) * (p1 m1 - p1 y11) := by rw [← hAeq]
            have hqA2 : qA.2 = (p2 mA - p2 zA) + (p3 mA - p3 zA) * (p2 m1 - p2 y11) := by rw [← hAeq]
            rw [hqA1] at hA1; rw [hqA2] at hA2
            rcases List.mem_map.mp hqBL with ⟨dB, hdB, hBeq⟩
            have hdB_f := List.mem_filter.mp hdB
            have hBne : dB ≠ d0 := by intro hc; have hft := hdB_f.2; simp only [hc] at hft; cases hft
            rcases (mem_basisDiffs n m1 m2 S dB).mp hdB_f.1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
            have hqB1 : qB.1 = (p1 mB - p1 zB) + (p3 mB - p3 zB) * (p1 m1 - p1 y11) := by rw [← hBeq]
            have hqB2 : qB.2 = (p2 mB - p2 zB) + (p3 mB - p3 zB) * (p2 m1 - p2 y11) := by rw [← hBeq]
            rw [hqB1] at hB1; rw [hqB2] at hB2
            dsimp only [d0] at hAne hBne
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA hmB
            simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpAS hpBS
            clear hdom hNo hy11_mem hy22_mem hy02_mem hy12_mem hcr hqA1 hqA2 hqB1 hqB2 hp1_11_le_2 hp1_12_le_2
            exact Or.inr (case2a_single22_d0_11_pair n m1 m2 y11 y22 y02 y12 hv hdp1 hdp2 hc1
              hy00_cond hy11 hy22 hy02 hy12 hm1_box hm2_box hy11_1_le1 hy11_1_le2 hy11_2 hy11_3
              hy22_1_le1 hy22_1_le3 hy22_2_le2 hy22_2_le3 hy22_3 hy02_1 hy02_2_le2 hy02_2_le3 hy02_3
              hy12_1_le1 hy12_1_le2 hy12_2 hy12_3 hp2_22_p3 hp1_12_ge_11 hp2_m2_pos hm2_c2_pos hp1_11_ge_m2
              hp1_11_eq_m2_impl hp1_12_ge_m1 hp1_22 hp2_22 hp3_11 hp1_11_le
              mA mB zA zB hmA hmB pA pB hpAS hpBS hzA hzB hAne hBne hA1 hA2 hB1 hB2
              h11_11_22 h11_02_12 h12_02_11)
  · by_cases h11_11_22 : p1 m1 + p1 m1 ≤ p1 y11 + p1 y22 ∧ p2 m1 + p2 m1 ≤ p2 y11 + p2 y22 ∧ p3 m1 + p3 m1 ≤ p3 y11 + p3 y22
    · exfalso; exact no2Psum_elim n m1 m2 m1 m1 y11 y22 hNo (by simp) (by simp) hy11_mem hy22_mem h11_11_22.1 h11_11_22.2.1 h11_11_22.2.2
    · by_cases h11_02_12 : p1 m1 + p1 m1 ≤ p1 y02 + p1 y12 ∧ p2 m1 + p2 m1 ≤ p2 y02 + p2 y12 ∧ p3 m1 + p3 m1 ≤ p3 y02 + p3 y12
      · exfalso; exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem h11_02_12.1 h11_02_12.2.1 h11_02_12.2.2
      · left
        exact case2a_single22_d0_11_gt n m1 m2 y11 y22 y02 y12 hdp1 hdp2 hdp3 hc1 hdom
          hy00_cond hy11 hy22 hy02 hy12 hy11_2 hy11_3 hy22_2_le3 hy22_3
          hy02_1 hy02_2_le3 hy02_3 hy12_2 hy12_3 hp1_12_ge_11 hp1_22 hp2_22 hp3_11
          (by omega) h11_11_22 h11_02_12

private theorem case2a_single22_all_d3 (n m1 m2 y22 y02 y12 : Vec3)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hm1 : InBox n m1) (hm2 : InBox n m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy02 : candYij n m1 m2 0 2 = some y02)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (hy22_1_le1 : p1 y22 ≤ (n.c1 : Int)) (hy22_1_le3 : p1 y22 ≤ p3 m1 - 1)
    (hy22_2_le2 : p2 y22 ≤ (n.c1 : Int) + n.c2) (hy22_2_le3 : p2 y22 ≤ p3 m1 - 1) (hy22_3 : p3 y22 = p3 m1 - 1)
    (hy02_1 : p1 y02 = p1 m1 - 1) (hy02_2_le2 : p2 y02 ≤ p1 m1 - 1 + n.c2) (hy02_2_le3 : p2 y02 ≤ p3 m2 - 1) (hy02_3 : p3 y02 = p3 m2 - 1)
    (hy12_1_le1 : p1 y12 ≤ (n.c1 : Int)) (hy12_1_le2 : p1 y12 ≤ p2 m1 - 1) (hy12_2 : p2 y12 = p2 m1 - 1) (hy12_3 : p3 y12 = p3 m2 - 1)
    (hp1_22_or : p1 y22 ≥ (n.c1 : Int) ∨ p1 y22 ≥ p3 m1 - 1)
    (hp2_22_or : p2 y22 ≥ (n.c1 : Int) + n.c2 ∨ p2 y22 ≥ p3 m1 - 1)
    (hp1_12_or : p1 y12 ≥ (n.c1 : Int) ∨ p1 y12 ≥ p2 m1 - 1)
    (hp2_02_or : p2 y02 ≥ p1 m1 - 1 + n.c2 ∨ p2 y02 ≥ p3 m2 - 1)
    (hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2)) (hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2))
    (hall_d3 : ∀ d ∈ basisDiffs n m1 m2 [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)], d.2.2 ≥ 0) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  by_cases hp2_02_gt : p2 y02 ≥ p2 m1 + 1
  · by_cases hp1_12_gt : p1 y12 ≥ p1 m1 + 1
    · exfalso; exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
        (by omega) (by omega) (by omega)
    · let aNat : Nat := (p1 y22 - p1 m2).toNat
      refine slice_lex_u2_eps n m1 m2 S hdom 1 (aNat + 2) (by omega) ?_
      intro d hd hd_not
      have hd3_nn : d.2.2 ≥ 0 := hall_d3 d hd
      rcases (mem_basisDiffs n m1 m2 S d).mp hd with ⟨m, hm, p, hpS, z, hz, rfl⟩
      dsimp only at hd_not hd3_nn ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
      have haNat : ((aNat + 2 : Nat) : Int) ≥ p1 y22 - p1 m2 + 2 := by
        have : (aNat : Int) = p1 y22 - p1 m2 := Int.toNat_of_nonneg (by omega)
        omega
      by_cases hd3_pos : p3 m - p3 z ≥ 1
      · have hd1_lb : p1 m - p1 z ≥ -(p1 y22 - p1 m2) := by
          have : p1 z ≤ p1 y22 := by
            clear hdom hNo hall_d3 hy02_mem hy12_mem hd_not hd hp2_22_or hp1_12_or hp2_02_or
            rcases hpS with rfl | rfl | rfl | rfl | rfl
            · obtain ⟨_, hz1, _, _⟩ := candYij_eval_00 n m1 m2 z hm1 hm2 (by omega) hz; omega
            · obtain ⟨_, _, hz1_le1, hz1_le2, _, _⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2 hz
              rcases hp1_22_or with h_or | h_or <;> omega
            · rw [hy22] at hz; rcases Option.some.inj hz with rfl; omega
            · rw [hy02] at hz; rcases Option.some.inj hz with rfl; omega
            · rw [hy12] at hz; rcases Option.some.inj hz with rfl; omega
          rcases hm with rfl | rfl <;> omega
        have hmul : (p3 m - p3 z) * ((aNat + 2 : Nat) : Int) ≥ p1 y22 - p1 m2 + 2 := by
          have h1 : 1 * ((aNat + 2 : Nat) : Int) ≤ (p3 m - p3 z) * ((aNat + 2 : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right hd3_pos (by omega)
          omega
        simp only [Int.ofNat_one, Int.mul_one]; omega
      · have hd3_0 : p3 m - p3 z = 0 := by omega
        have hm_eq1 : m = m1 := by
          rcases hm with hm_eq | hm_eq
          · exact hm_eq
          · exfalso
            have hmem1 : (p1 m1 - p1 z, p2 m1 - p2 z, p3 m1 - p3 z) ∈ basisDiffs n m1 m2 S :=
              (mem_basisDiffs n m1 m2 S _).mpr ⟨m1, by simp, p, by simp [S, hpS], z, hz, rfl⟩
            have hd3_1 := hall_d3 _ hmem1
            dsimp only at hd3_1
            rw [hm_eq] at hd3_0; omega
        rw [hm_eq1] at hd_not hd3_0 ⊢
        rw [hd3_0, Int.zero_mul, Int.add_zero]
        simp only [Int.ofNat_one, Int.mul_one]
        clear hdom hNo hall_d3 hy02_mem hy12_mem hd hp1_22_or hp2_22_or hp2_02_or
        rcases hpS with rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, hz1, hz2, hz3⟩ := candYij_eval_00 n m1 m2 z hm1 hm2 (by omega) hz
          clear hp1_12_or; omega
        · obtain ⟨_, _, hz1_le1, hz1_le2, hz2, hz3⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2 hz
          clear aNat haNat; rcases hp1_12_or with h_or | h_or <;> omega
        · rw [hy22] at hz; rcases Option.some.inj hz with rfl; clear hp1_12_or; omega
        · rw [hy02] at hz; rcases Option.some.inj hz with rfl; clear hp1_12_or; omega
        · rw [hy12] at hz; rcases Option.some.inj hz with rfl
          rcases hp1_12_or with h_or | h_or <;> omega
  · let bNat : Nat := (p2 y22 - p2 m2).toNat
    refine slice_lex_u1_eps n m1 m2 S hdom 1 (bNat + 2) (by omega) ?_
    intro d hd hd_not
    have hd3_nn : d.2.2 ≥ 0 := hall_d3 d hd
    rcases (mem_basisDiffs n m1 m2 S d).mp hd with ⟨m, hm, p, hpS, z, hz, rfl⟩
    dsimp only at hd_not hd3_nn ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
    have hbNat : ((bNat + 2 : Nat) : Int) ≥ p2 y22 - p2 m2 + 2 := by
      have : (bNat : Int) = p2 y22 - p2 m2 := Int.toNat_of_nonneg (by omega)
      omega
    by_cases hd3_pos : p3 m - p3 z ≥ 1
    · have hd2_lb : p2 m - p2 z ≥ -(p2 y22 - p2 m2) := by
        have : p2 z ≤ p2 y22 := by
          clear hdom hNo hall_d3 hy02_mem hy12_mem hd_not hd hp1_22_or hp1_12_or hp2_02_or
          rcases hpS with rfl | rfl | rfl | rfl | rfl
          · obtain ⟨_, hz1, hz2, hz3⟩ := candYij_eval_00 n m1 m2 z hm1 hm2 (by omega) hz
            rcases hp2_22_or with h_or | h_or <;> rcases hm with rfl | rfl <;> omega
          · obtain ⟨_, _, _, _, hz2, _⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2 hz
            clear hp2_22_or; omega
          · rw [hy22] at hz; rcases Option.some.inj hz with rfl; clear hp2_22_or; omega
          · rw [hy02] at hz; rcases Option.some.inj hz with rfl
            rcases hp2_22_or with h_or | h_or <;> omega
          · rw [hy12] at hz; rcases Option.some.inj hz with rfl
            clear hp2_22_or; omega
        rcases hm with rfl | rfl <;> omega
      have hmul : (p3 m - p3 z) * ((bNat + 2 : Nat) : Int) ≥ p2 y22 - p2 m2 + 2 := by
        have h1 : 1 * ((bNat + 2 : Nat) : Int) ≤ (p3 m - p3 z) * ((bNat + 2 : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right hd3_pos (by omega)
        omega
      simp only [Int.ofNat_one, Int.mul_one]; omega
    · have hd3_0 : p3 m - p3 z = 0 := by omega
      have hm_eq1 : m = m1 := by
        rcases hm with hm_eq | hm_eq
        · exact hm_eq
        · exfalso
          have hmem1 : (p1 m1 - p1 z, p2 m1 - p2 z, p3 m1 - p3 z) ∈ basisDiffs n m1 m2 S :=
            (mem_basisDiffs n m1 m2 S _).mpr ⟨m1, by simp, p, by simp [S, hpS], z, hz, rfl⟩
          have hd3_1 := hall_d3 _ hmem1
          dsimp only at hd3_1
          rw [hm_eq] at hd3_0; omega
      rw [hm_eq1] at hd_not hd3_0 ⊢
      rw [hd3_0, Int.zero_mul, Int.add_zero]
      simp only [Int.ofNat_one, Int.mul_one]
      clear hdom hNo hall_d3 hy02_mem hy12_mem hd hp1_22_or hp2_22_or hp1_12_or
      rcases hpS with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨_, hz1, hz2, hz3⟩ := candYij_eval_00 n m1 m2 z hm1 hm2 (by omega) hz
        clear hp2_02_or; omega
      · obtain ⟨_, _, _, _, hz2, hz3⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2 hz
        clear hp2_02_or; omega
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl; clear hp2_02_or; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl
        rcases hp2_02_or with h_or | h_or <;> omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl; clear hp2_02_or; omega

private theorem case2a_single22_00_gt (n m1 m2 y00 y22 y02 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (_hdp3 : p3 m1 < p3 m2) (hc1 : p3 m2 - p3 m1 = 1)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy12 : candYij n m1 m2 1 2 = some y12)
    (hy00_1 : p1 y00 = p1 m2 - 1) (hy00_2 : p2 y00 = p1 m2 - 1 + n.c2) (hy00_3 : p3 y00 = p1 m2 - 1 + n.c2 + n.c3)
    (_hy22_1_le3 : p1 y22 ≤ p3 m1 - 1) (_hy22_2_le3 : p2 y22 ≤ p3 m1 - 1) (hy22_3 : p3 y22 = p3 m1 - 1)
    (hy02_1 : p1 y02 = p1 m1 - 1) (hy02_2_le2 : p2 y02 ≤ p1 m1 - 1 + n.c2) (hy02_3 : p3 y02 = p3 m2 - 1)
    (hy12_2 : p2 y12 = p2 m1 - 1) (hy12_3 : p3 y12 = p3 m2 - 1)
    (hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2)) (hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2))
    (hp3_00_gt : p3 y00 ≥ p3 m2 + 1) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  have hy00_mem : y00 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) y00 hy00
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  by_cases h12_00_22 : p1 m1 + p1 m2 ≤ p1 y00 + p1 y22 ∧ p2 m1 + p2 m2 ≤ p2 y00 + p2 y22 ∧ p3 m1 + p3 m2 ≤ p3 y00 + p3 y22
  · exfalso; exact no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem h12_00_22.1 h12_00_22.2.1 h12_00_22.2.2
  · have hb0 : p2 m1 = p2 m2 := by omega
    have hm2c2 : m2.c2 = n.c2 := by omega
    have hp2_22_eq' : p2 y22 = p2 m1 := by omega
    by_cases hp2_02_gt : p2 y02 ≥ p2 m1 + 1
    · exfalso
      obtain ⟨y11, hy11⟩ := candYij_isSome_11 n m1 m2 hv hdp2 (by omega)
      have he11 := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
      have hp1_11_ge : p1 y11 ≥ (n.c1 : Int) ∨ p1 y11 ≥ p2 m2 - 1 := by
        have := he11.2.1 (min (n.c1 : Int) (p2 m2 - 1)) (by omega) (by omega); omega
      have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
      exact no2Psum_elim n m1 m2 m2 m2 y11 y02 hNo (by simp) (by simp) hy11_mem hy02_mem
        (by omega) (by omega) (by omega)
    · let M : Nat := (p3 y00 - p3 m1).toNat
      have hM : (M : Int) = p3 y00 - p3 m1 := Int.toNat_of_nonneg (by omega)
      refine slice_lex_u1_eps n m1 m2 S hdom (2 * M + 1) 1 (by omega) ?_
      intro d hd hd_not
      rcases (mem_basisDiffs n m1 m2 S d).mp hd with ⟨m, hm, p, hpS, z, hz, rfl⟩
      dsimp only at hd_not ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
      have hM2 : ((2 * M + 1 : Nat) : Int) = 2 * (p3 y00 - p3 m1) + 1 := by omega
      rw [hM2]; simp only [Int.ofNat_one, Int.mul_one]
      rcases hm with hm_eq | hm_eq <;> rw [hm_eq] at hd_not ⊢ <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
      · rw [hy00] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m1 - p2 y00 = 1 := by omega
        rw [h2, Int.one_mul]; omega
      · have := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2 hz
        have h2 : p2 m1 - p2 z = 1 := by omega
        rw [h2, Int.one_mul]; omega
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m1 - p2 y22 = 0 := by omega
        rw [h2, Int.zero_mul]; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m1 - p2 y02 ≥ 1 := by omega
        have hmul : (p2 m1 - p2 y02) * (2 * (p3 y00 - p3 m1) + 1) ≥ 1 * (2 * (p3 y00 - p3 m1) + 1) :=
          Int.mul_le_mul_of_nonneg_right h2 (by omega)
        omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m1 - p2 y12 = 1 := by omega
        rw [h2, Int.one_mul]; omega
      · rw [hy00] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m2 - p2 y00 = 1 := by omega
        rw [h2, Int.one_mul]; omega
      · have := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2 hz
        have h2 : p2 m2 - p2 z = 1 := by omega
        rw [h2, Int.one_mul]; omega
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m2 - p2 y22 = 0 := by omega
        rw [h2, Int.zero_mul]; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m2 - p2 y02 ≥ 0 := by omega
        have hmul : (p2 m2 - p2 y02) * (2 * (p3 y00 - p3 m1) + 1) ≥ 0 :=
          Int.mul_nonneg h2 (by omega)
        omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m2 - p2 y12 = 1 := by omega
        rw [h2, Int.one_mul]; omega

private theorem case2a_single22_11_gt (n m1 m2 y11 y22 y02 y12 : Vec3)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hc1 : p3 m2 - p3 m1 = 1)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (h00 : candYij n m1 m2 0 0 = none) (hy11 : candYij n m1 m2 1 1 = some y11)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy02 : candYij n m1 m2 0 2 = some y02)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (hm2_c1_0 : p1 m2 = 0)
    (hy11_2 : p2 y11 = p2 m2 - 1) (hy11_3 : p3 y11 = p2 m2 - 1 + n.c3)
    (_hy22_1_le3 : p1 y22 ≤ p3 m1 - 1) (_hy22_2_le3 : p2 y22 ≤ p3 m1 - 1) (hy22_3 : p3 y22 = p3 m1 - 1)
    (hy02_1 : p1 y02 = p1 m1 - 1) (hy02_3 : p3 y02 = p3 m2 - 1)
    (hy12_2 : p2 y12 = p2 m1 - 1) (hy12_3 : p3 y12 = p3 m2 - 1)
    (hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2)) (hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2))
    (hp3_11_gt : p3 y11 ≥ p3 m2 + 1) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  by_cases h12_11_22 : p1 m1 + p1 m2 ≤ p1 y11 + p1 y22 ∧ p2 m1 + p2 m2 ≤ p2 y11 + p2 y22 ∧ p3 m1 + p3 m2 ≤ p3 y11 + p3 y22
  · exfalso; exact no2Psum_elim n m1 m2 m1 m2 y11 y22 hNo (by simp) (by simp) hy11_mem hy22_mem h12_11_22.1 h12_11_22.2.1 h12_11_22.2.2
  · have hp1_11_ge0 : p1 y11 ≥ 0 := by simp only [p1]; omega
    have hb0 : p2 m1 = p2 m2 := by omega
    have hp2_22_eq' : p2 y22 = p2 m1 := by omega
    by_cases hp2_02_gt : p2 y02 ≥ p2 m1 + 1
    · exfalso
      exact no2Psum_elim n m1 m2 m2 m2 y11 y02 hNo (by simp) (by simp) hy11_mem hy02_mem
        (by omega) (by omega) (by omega)
    · let M : Nat := (p3 y11 - p3 m1).toNat
      have hM : (M : Int) = p3 y11 - p3 m1 := Int.toNat_of_nonneg (by omega)
      refine slice_lex_u1_eps n m1 m2 S hdom (2 * M + 1) 1 (by omega) ?_
      intro d hd hd_not
      rcases (mem_basisDiffs n m1 m2 S d).mp hd with ⟨m, hm, p, hpS, z, hz, rfl⟩
      dsimp only at hd_not ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
      have hM2 : ((2 * M + 1 : Nat) : Int) = 2 * (p3 y11 - p3 m1) + 1 := by omega
      rw [hM2]; simp only [Int.ofNat_one, Int.mul_one]
      rcases hm with hm_eq | hm_eq <;> rw [hm_eq] at hd_not ⊢ <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
      · rw [h00] at hz; cases hz
      · rw [hy11] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m1 - p2 y11 = 1 := by omega
        rw [h2, Int.one_mul]; omega
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m1 - p2 y22 = 0 := by omega
        rw [h2, Int.zero_mul]; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m1 - p2 y02 ≥ 1 := by omega
        have hmul : (p2 m1 - p2 y02) * (2 * (p3 y11 - p3 m1) + 1) ≥ 1 * (2 * (p3 y11 - p3 m1) + 1) :=
          Int.mul_le_mul_of_nonneg_right h2 (by omega)
        omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m1 - p2 y12 = 1 := by omega
        rw [h2, Int.one_mul]; omega
      · rw [h00] at hz; cases hz
      · rw [hy11] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m2 - p2 y11 = 1 := by omega
        rw [h2, Int.one_mul]; omega
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m2 - p2 y22 = 0 := by omega
        rw [h2, Int.zero_mul]; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m2 - p2 y02 ≥ 0 := by omega
        have hmul : (p2 m2 - p2 y02) * (2 * (p3 y11 - p3 m1) + 1) ≥ 0 :=
          Int.mul_nonneg h2 (by omega)
        omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl
        have h2 : p2 m2 - p2 y12 = 1 := by omega
        rw [h2, Int.one_mul]; omega

private theorem case2a_single_22 (n m1 m2 y22 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy22 : candYij n m1 m2 2 2 = some y22)
    (hq1 : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2) ≤ 0)
    (hq2 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2) ≤ 0) :
    Weighted n m1 m2 ∨ InFamily1 n m1 m2 ∨ InFamily2 n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
  obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
  have hc1 : p3 m2 - p3 m1 = 1 := case2a_single22_c1 n m1 m2 y22 y02 hv hNo hdp1 hdp2 hdp3 hy22 hy02 hq1 hq2
  obtain ⟨_, hy22_1_lb, hy22_1_le1, hy22_1_le3, hy22_2_lb, hy22_2_le2, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  obtain ⟨_, hy02_1, hy02_2_lb, hy02_2_le2, hy02_2_le3, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, hy12_1_le1, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  have hp1_22_or : p1 y22 ≥ (n.c1 : Int) ∨ p1 y22 ≥ p3 m1 - 1 := by
    have := hy22_1_lb (min (n.c1 : Int) (p3 m1 - 1)) (by omega) (by omega); omega
  have hp2_22_or : p2 y22 ≥ (n.c1 : Int) + n.c2 ∨ p2 y22 ≥ p3 m1 - 1 := by
    have := hy22_2_lb (min ((n.c1 : Int) + n.c2) (p3 m1 - 1)) (by omega) (by omega); omega
  have hp1_12_or : p1 y12 ≥ (n.c1 : Int) ∨ p1 y12 ≥ p2 m1 - 1 := by
    have := hy12_1_lb (min (n.c1 : Int) (p2 m1 - 1)) (by omega) (by omega); omega
  have hp2_02_or : p2 y02 ≥ p1 m1 - 1 + n.c2 ∨ p2 y02 ≥ p3 m2 - 1 := by
    have := hy02_2_lb (min (p1 m1 - 1 + n.c2) (p3 m2 - 1)) (by omega) (by omega); omega
  clear hy22_1_lb hy22_2_lb hy02_2_lb hy12_1_lb
  have hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2) := by
    rw [hc1, Int.mul_one] at hq1; have h3 : p3 m1 - p3 y22 = 1 := by omega
    rw [h3, Int.one_mul] at hq1; omega
  have hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2) := by
    rw [hc1, Int.mul_one] at hq2; have h3 : p3 m1 - p3 y22 = 1 := by omega
    rw [h3, Int.one_mul] at hq2; omega
  by_cases hall_d3 : ∀ d ∈ basisDiffs n m1 m2 S, d.2.2 ≥ 0
  · exact Or.inl (case2a_single22_all_d3 n m1 m2 y22 y02 y12 hNo hdp1 hdp2 hdp3 hm1 hm2 hdom
      hy22 hy02 hy12 hy22_1_le1 hy22_1_le3 hy22_2_le2 hy22_2_le3 hy22_3 hy02_1 hy02_2_le2 hy02_2_le3 hy02_3
      hy12_1_le1 hy12_1_le2 hy12_2 hy12_3 hp1_22_or hp2_22_or hp1_12_or hp2_02_or hp1_22 hp2_22 hall_d3)
  · have hex_d3 : ∃ d ∈ basisDiffs n m1 m2 S, d.2.2 < 0 := by
      apply Classical.byContradiction; intro hno
      apply hall_d3; intro d hd
      apply Classical.byContradiction; intro hlt
      exact hno ⟨d, hd, by omega⟩
    obtain ⟨d_neg, hd_neg_mem, hd_neg_lt⟩ := hex_d3
    cases h00 : candYij n m1 m2 0 0 with
    | some y00 =>
      have ⟨hy00_box, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) h00
      have hy00_c1_le : y00.c1 ≤ n.c1 := hy00_box.1
      have hp3_00_ge : p3 y00 ≥ p3 m1 + 1 := by
        rcases (mem_basisDiffs n m1 m2 S d_neg).mp hd_neg_mem with ⟨m0, hm0, p0, hp0S, z0, hz0, rfl⟩
        dsimp only at hd_neg_lt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp0S
        have hp3z0_gt : p3 z0 ≥ p3 m1 + 1 := by rcases hm0 with rfl | rfl <;> omega
        rcases hp0S with rfl | rfl | rfl | rfl | rfl
        · rw [h00] at hz0; rcases Option.some.inj hz0 with rfl; exact hp3z0_gt
        · have := candYij_eval_11 n m1 m2 z0 hm1 hm2 hdp2 hz0; omega
        · rw [hy22] at hz0; rcases Option.some.inj hz0 with rfl; omega
        · rw [hy02] at hz0; rcases Option.some.inj hz0 with rfl; omega
        · rw [hy12] at hz0; rcases Option.some.inj hz0 with rfl; omega
      by_cases hp3_00_eq : p3 y00 = p3 m1 + 1
      · have hp2_m2_ge1 : p2 m2 ≥ 1 := by
          have : p1 y00 ≥ 0 := by change (y00.c1 : Int) ≥ 0; omega
          omega
        obtain ⟨y11, hy11⟩ := candYij_isSome_11 n m1 m2 hv hdp2 hp2_m2_ge1
        obtain ⟨_, hy11_1_lb, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
        by_cases hp3_11_eq : p3 y11 = p3 m1 + 1
        · have hy00_cond : ∀ z, candYij n m1 m2 0 0 = some z → p1 z ≤ p1 y11 ∧ p2 z = p2 y11 ∧ p3 z = p3 y11 := by
            intro z hz
            rw [h00] at hz; rcases Option.some.inj hz with rfl
            have hz_le1 : p1 y00 ≤ (n.c1 : Int) := by simp only [p1]; omega
            have := hy11_1_lb (p1 y00) hz_le1 (by omega)
            clear hp1_22_or hp2_22_or hp1_12_or hp2_02_or; omega
          rcases case2a_single22_d0_11 n m1 m2 y11 y22 y02 y12 hv hNo hdp1 hdp2 hc1 hdom hy00_cond hy11 hy22 hy02 hy12 hp1_22 hp2_22 hp3_11_eq with hw | hf2
          · exact Or.inl hw
          · exact Or.inr (Or.inr hf2)
        · have hp3_11_m1 : p3 y11 = p3 m1 := by omega
          rcases case2a_single22_y00_some n m1 m2 y00 y11 y22 y02 y12 hv hNo hdp1 hdp2 hc1 hdom h00 hy11 hy22 hy02 hy12 hp1_22 hp2_22 hp3_00_eq hp3_11_m1 with hw | hf1
          · exact Or.inl hw
          · exact Or.inr (Or.inl hf1)
      · exact Or.inl (case2a_single22_00_gt n m1 m2 y00 y22 y02 y12 hv hNo hdp1 hdp2 hdp3 hc1 hdom
          h00 hy22 hy02 hy12 hy00_1 hy00_2 hy00_3 hy22_1_le3 hy22_2_le3 hy22_3 hy02_1 hy02_2_le2 hy02_3
          hy12_2 hy12_3 hp1_22 hp2_22 (by omega))
    | none =>
      have hm2_c1_0 : p1 m2 = 0 := by
        apply Classical.byContradiction; intro hpos
        obtain ⟨y, hy⟩ := candYij_isSome_00 n m1 m2 hv (by omega) (by omega)
        rw [h00] at hy; cases hy
      have hex11 : ∃ y11, candYij n m1 m2 1 1 = some y11 ∧ p3 y11 ≥ p3 m1 + 1 := by
        rcases (mem_basisDiffs n m1 m2 S d_neg).mp hd_neg_mem with ⟨m0, hm0, p0, hp0S, z0, hz0, rfl⟩
        dsimp only at hd_neg_lt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
        simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hp0S
        have hp3z0_gt : p3 z0 ≥ p3 m1 + 1 := by rcases hm0 with rfl | rfl <;> omega
        rcases hp0S with rfl | rfl | rfl | rfl | rfl
        · rw [h00] at hz0; cases hz0
        · exact ⟨z0, hz0, hp3z0_gt⟩
        · rw [hy22] at hz0; rcases Option.some.inj hz0 with rfl; omega
        · rw [hy02] at hz0; rcases Option.some.inj hz0 with rfl; omega
        · rw [hy12] at hz0; rcases Option.some.inj hz0 with rfl; omega
      obtain ⟨y11, hy11, hp3_11_ge⟩ := hex11
      obtain ⟨_, hy11_1_lb, hy11_1_le1, hy11_1_le2, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
      clear hy11_1_lb
      by_cases hp3_11_eq : p3 y11 = p3 m1 + 1
      · have hy00_cond : ∀ z, candYij n m1 m2 0 0 = some z → p1 z ≤ p1 y11 ∧ p2 z = p2 y11 ∧ p3 z = p3 y11 := by
          intro z hz; rw [h00] at hz; cases hz
        rcases case2a_single22_d0_11 n m1 m2 y11 y22 y02 y12 hv hNo hdp1 hdp2 hc1 hdom hy00_cond hy11 hy22 hy02 hy12 hp1_22 hp2_22 hp3_11_eq with hw | hf2
        · exact Or.inl hw
        · exact Or.inr (Or.inr hf2)
      · exact Or.inl (case2a_single22_11_gt n m1 m2 y11 y22 y02 y12 hNo hdp1 hdp2 hc1 hdom
          h00 hy11 hy22 hy02 hy12 hm2_c1_0 hy11_2 hy11_3 hy22_1_le3 hy22_2_le3 hy22_3 hy02_1 hy02_3
          hy12_2 hy12_3 hp1_22 hp2_22 (by omega))

private theorem case2a_plane_dot (d1 d2 d3 a b c u1 u2 : Int) :
    d1 * (u1 * c) + d2 * (u2 * c) + d3 * (u1 * a + u2 * b) =
    (d1 * c + d3 * a) * u1 + (d2 * c + d3 * b) * u2 := by
  have h1 : d1 * (u1 * c) = (d1 * c) * u1 := by rw [Int.mul_comm u1 c, Int.mul_assoc]
  have h2 : d2 * (u2 * c) = (d2 * c) * u2 := by rw [Int.mul_comm u2 c, Int.mul_assoc]
  have h3 : d3 * (u1 * a + u2 * b) = (d3 * a) * u1 + (d3 * b) * u2 := by
    rw [Int.mul_add, Int.mul_comm u1 a, Int.mul_comm u2 b, Int.mul_assoc, Int.mul_assoc]
  rw [h1, h2, h3, Int.add_mul, Int.add_mul]; omega

private theorem slice_plane_m12 (n m1 m2 : Vec3) (S : List (Nat × Nat))
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ S,
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (u1 u2 : Nat) (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hpos : ∀ d ∈ basisDiffs n m1 m2 S,
      (d.1 * (p3 m2 - p3 m1) + d.2.2 * (p1 m1 - p1 m2)) * (u1 : Int) +
      (d.2.1 * (p3 m2 - p3 m1) + d.2.2 * (p2 m1 - p2 m2)) * (u2 : Int) > 0) :
    Weighted n m1 m2 := by
  let aNat : Nat := (p1 m1 - p1 m2).toNat
  let bNat : Nat := (p2 m1 - p2 m2).toNat
  let cNat : Nat := (p3 m2 - p3 m1).toNat
  have haN : (aNat : Int) = p1 m1 - p1 m2 := Int.toNat_of_nonneg (by omega)
  have hbN : (bNat : Int) = p2 m1 - p2 m2 := Int.toNat_of_nonneg (by omega)
  have hcN : (cNat : Int) = p3 m2 - p3 m1 := Int.toNat_of_nonneg (by omega)
  have hc_pos : 0 < cNat := by omega
  refine weighted_of_u_on_basis n m1 m2 S hdom (u1 * cNat) (u2 * cNat) (u1 * aNat + u2 * bNat)
    (Nat.mul_pos hu1 hc_pos) (Nat.mul_pos hu2 hc_pos) ?_
  intro p hpS z hz m hm
  have hd_mem : (p1 m - p1 z, p2 m - p2 z, p3 m - p3 z) ∈ basisDiffs n m1 m2 S :=
    (mem_basisDiffs n m1 m2 S _).mpr ⟨m, hm, p, hpS, z, hz, rfl⟩
  have h := hpos _ hd_mem
  dsimp only at h
  simp only [Int.natCast_add, Int.natCast_mul, haN, hbN, hcN]
  rw [case2a_plane_dot (p1 m - p1 z) (p2 m - p2 z) (p3 m - p3 z)
    (p1 m1 - p1 m2) (p2 m1 - p2 m2) (p3 m2 - p3 m1) u1 u2]
  exact h

private theorem case2a_single_11_false (n m1 m2 y11 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy11 : candYij n m1 m2 1 1 = some y11)
    (hq2 : (p2 m1 - p2 y11) * (p3 m2 - p3 m1) + (p3 m1 - p3 y11) * (p2 m1 - p2 m2) ≤ 0) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy11_1_lb, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
  have hb_pos : p2 m1 - p2 m2 ≥ 1 := by
    apply Classical.byContradiction; intro hnot
    have heq : p2 m1 = p2 m2 := by omega
    have hdiff : p2 m2 - p2 y11 = 1 := by omega
    rw [heq] at hq2; rw [hdiff, Int.sub_self, Int.mul_zero, Int.add_zero, Int.one_mul] at hq2
    omega
  have hp3_y11_gt : p3 y11 ≥ p3 m2 + 1 := by
    apply Classical.byContradiction; intro hnot
    have hmul1 : (p3 m1 - p3 y11) * (p2 m1 - p2 m2) ≥ (-(p3 m2 - p3 m1)) * (p2 m1 - p2 m2) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hdiff : p2 m1 - p2 y11 = (p2 m1 - p2 m2) + 1 := by omega
    rw [hdiff, Int.add_mul, Int.one_mul] at hq2
    rw [Int.neg_mul, Int.mul_comm (p3 m2 - p3 m1) (p2 m1 - p2 m2)] at hmul1
    omega
  obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
  obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  by_cases ha1 : p1 m1 - p1 m2 = 1
  · by_cases hm2c2_n2 : m2.c2 = n.c2
    · rcases hv.2.2.2.2.2.2.2.1 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
    · by_cases hm2c2_0 : m2.c2 = 0
      · have hm1_c2_pos : m1.c2 ≥ 1 := by
          rcases hv.2.2.2.2.2.2.2.2.1 with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
        have hp1_12_n1 : p1 m1 ≤ (n.c1 : Int) := by omega
        have hp1_12_p2 : p1 m1 ≤ p2 m1 - 1 := by omega
        have hp1_12_ge : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) hp1_12_n1 hp1_12_p2
        have hp1_11_n1 : p1 m2 - 1 ≤ (n.c1 : Int) := by omega
        have hp1_11_p2 : p1 m2 - 1 ≤ p2 m2 - 1 := by omega
        have hp1_11_ge : p1 y11 ≥ p1 m2 - 1 := hy11_1_lb (p1 m2 - 1) hp1_11_n1 hp1_11_p2
        exact no2Psum_elim n m1 m2 m2 m2 y11 y12 hNo (by simp) (by simp) hy11_mem hy12_mem
          (by clear hq2; omega) (by clear hq2; omega) (by clear hq2; omega)
      · have hp1_11_n1 : p1 m2 ≤ (n.c1 : Int) := by omega
        have hp1_11_p2 : p1 m2 ≤ p2 m2 - 1 := by omega
        have hp1_11_ge : p1 y11 ≥ p1 m2 := hy11_1_lb (p1 m2) hp1_11_n1 hp1_11_p2
        have hp2_02_12 : p2 m2 + 1 ≤ p1 m1 - 1 + n.c2 := by omega
        have hp2_02_3 : p2 m2 + 1 ≤ p3 m2 - 1 := by omega
        have hp2_02_ge : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) hp2_02_12 hp2_02_3
        exact no2Psum_elim n m1 m2 m2 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
          (by clear hq2; omega) (by clear hq2; omega) (by clear hq2; omega)
  · have hp1_11_n1 : p1 m2 - 1 ≤ (n.c1 : Int) := by omega
    have hp1_11_p2 : p1 m2 - 1 ≤ p2 m2 - 1 := by omega
    have hp1_11_ge : p1 y11 ≥ p1 m2 - 1 := hy11_1_lb (p1 m2 - 1) hp1_11_n1 hp1_11_p2
    have hp2_02_12 : p2 m2 + 1 ≤ p1 m1 - 1 + n.c2 := by omega
    have hp2_02_3 : p2 m2 + 1 ≤ p3 m2 - 1 := by omega
    have hp2_02_ge : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) hp2_02_12 hp2_02_3
    exact no2Psum_elim n m1 m2 m2 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
      (by clear hq2; omega) (by clear hq2; omega) (by clear hq2; omega)

private theorem case2a_single_02_false (n m1 m2 y02 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy02 : candYij n m1 m2 0 2 = some y02)
    (hq1 : (p1 m1 - p1 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p1 m1 - p1 m2) ≤ 0)
    (_hq2 : (p2 m1 - p2 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p2 m1 - p2 m2) ≤ 0) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  have hc_ge2 : p3 m2 - p3 m1 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have hc1 : p3 m2 - p3 m1 = 1 := by omega
    have hz : p3 m1 - p3 y02 = 0 := by omega
    rw [hc1, hz] at hq1
    simp only [Int.zero_mul, Int.add_zero, Int.mul_one] at hq1; omega
  have ha_ge2 : p1 m1 - p1 m2 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have ha1 : p1 m1 - p1 m2 = 1 := by omega
    have h1 : p1 m1 - p1 y02 = 1 := by omega
    have h3 : p3 m1 - p3 y02 = -(p3 m2 - p3 m1) + 1 := by omega
    rw [ha1, h1, h3] at hq1
    simp only [Int.one_mul, Int.mul_one] at hq1; omega
  obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
  obtain ⟨y22, hy22⟩ := candYij_isSome_22 n m1 m2 hv (by omega) hdp3
  obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  obtain ⟨_, hy22_1_lb, _, _, hy22_2_lb, _, _, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  clear hq1
  by_cases hm1_c2_lt : m1.c2 + 2 ≤ n.c2
  · have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := hy02_2_lb (p2 m1 + 1) (by omega) (by omega)
    by_cases hp1_12_gt : p1 y12 ≥ p1 m1 + 1
    · exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
        (by omega) (by omega) (by omega)
    · by_cases hm1_n1 : m1.c1 < n.c1 ∧ m1.c2 ≥ 2
      · exact absurd (hy12_1_lb (p1 m1 + 1) (by omega) (by omega)) hp1_12_gt
      · have hp1_12_ge : p1 y12 ≥ p1 m1 - 1 := hy12_1_lb (p1 m1 - 1) (by omega) (by omega)
        exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)
  · have hp2_02_ge : p2 y02 ≥ p1 m1 - 1 + n.c2 := hy02_2_lb (p1 m1 - 1 + n.c2) (by omega) (by omega)
    by_cases hm1_c2_n2 : m1.c2 = n.c2
    · have hm2_c2_lt : m2.c2 < n.c2 := by
        rcases hv.2.2.2.2.2.2.2.1 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
      exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02_mem hy02_mem
        (by omega) (by omega) (by omega)
    · exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02_mem hy02_mem
        (by omega) (by omega) (by omega)

private theorem case2a_single_12_false (n m1 m2 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (_hq1 : (p1 m1 - p1 y12) * (p3 m2 - p3 m1) + (p3 m1 - p3 y12) * (p1 m1 - p1 m2) ≤ 0)
    (hq2 : (p2 m1 - p2 y12) * (p3 m2 - p3 m1) + (p3 m1 - p3 y12) * (p2 m1 - p2 m2) ≤ 0) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  have hc_ge2 : p3 m2 - p3 m1 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have hc1 : p3 m2 - p3 m1 = 1 := by omega
    have hz : p3 m1 - p3 y12 = 0 := by omega
    rw [hc1, hz] at hq2
    simp only [Int.zero_mul, Int.add_zero, Int.mul_one] at hq2; omega
  have hb_ge2 : p2 m1 - p2 m2 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have : p2 m1 - p2 m2 = 0 ∨ p2 m1 - p2 m2 = 1 := by omega
    rcases this with hb0 | hb1
    · rw [hb0] at hq2
      have hz2 : p2 m1 - p2 y12 = 1 := by omega
      rw [hz2] at hq2; simp only [Int.mul_zero, Int.add_zero, Int.one_mul] at hq2; omega
    · rw [hb1] at hq2
      have h2 : p2 m1 - p2 y12 = 1 := by omega
      have h3 : p3 m1 - p3 y12 = -(p3 m2 - p3 m1) + 1 := by omega
      rw [h2, h3] at hq2; simp only [Int.one_mul, Int.mul_one] at hq2; omega
  obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
  obtain ⟨y22, hy22⟩ := candYij_isSome_22 n m1 m2 hv (by omega) hdp3
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy22_1_lb, _, _, hy22_2_lb, _, _, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  clear hq2 _hq1
  by_cases hm1_c2_0 : m1.c2 = 0
  · rcases hv.2.2.2.2.2.2.2.2.1 with ⟨h1, _⟩ | ⟨h2, _⟩
    · omega
    · have hp1_12_ge : p1 y12 ≥ p1 m2 + 1 := hy12_1_lb (p1 m2 + 1) (by omega) (by omega)
      have hp2_02_ge : p2 y02 ≥ p2 m2 + 2 := hy02_2_lb (p2 m2 + 2) (by omega) (by omega)
      exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
        (by omega) (by omega) (by omega)
  · have hp1_12_ge : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) (by omega) (by omega)
    by_cases hm1_c2_lt : m1.c2 + 2 ≤ n.c2
    · have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := hy02_2_lb (p2 m1 + 1) (by omega) (by omega)
      by_cases hm1_n1 : m1.c1 < n.c1 ∧ m1.c2 ≥ 2
      · have hp1_12_gt : p1 y12 ≥ p1 m1 + 1 := hy12_1_lb (p1 m1 + 1) (by omega) (by omega)
        exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)
      · exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)
    · have hp2_02_ge : p2 y02 ≥ p1 m1 - 1 + n.c2 := hy02_2_lb (p1 m1 - 1 + n.c2) (by omega) (by omega)
      by_cases ha_ge2 : p1 m1 - p1 m2 ≥ 2
      · exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02_mem hy02_mem
          (by omega) (by omega) (by omega)
      · exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)

private theorem case2a_single_00_bpos_false (n m1 m2 y00 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 < p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hp3_00_gt : p3 y00 ≥ p3 m2 + 1) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨hy00_box, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  have hy00_c1 : y00.c1 ≤ n.c1 := hy00_box.1
  have hp1_m2_pos : p1 m2 ≥ 1 := by change (m2.c1 : Int) ≥ 1; simp only [p1] at hy00_1; omega
  have hdp2_le : p2 m2 ≤ p2 m1 := by omega
  obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
  obtain ⟨y11, hy11⟩ := candYij_isSome_11 n m1 m2 hv hdp2_le (by omega)
  obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
  obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2_le hdp3 hy12
  obtain ⟨_, hy11_1_lb, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2_le hy11
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  have hy00_mem : y00 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) y00 hy00
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hp2_m1_ge2 : p2 m1 ≥ p1 m2 + 2 := by
    apply Classical.byContradiction; intro hnot
    have hm_c2_0 : m1.c2 = 0 ∧ m2.c2 = 0 := by omega
    rcases hv.2.2.2.2.2.2.2.2.1 with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
  have hp1_12_ge : p1 y12 ≥ p1 m2 + 1 := hy12_1_lb (p1 m2 + 1) (by omega) (by omega)
  by_cases hgap : (n.c2 : Int) - m2.c2 + (p2 m1 - p2 m2) ≥ 2
  · exact no2Psum_elim n m1 m2 m2 m2 y00 y12 hNo (by simp) (by simp) hy00_mem hy12_mem
      (by omega) (by omega) (by omega)
  · have hm2_c2_n2 : m2.c2 = n.c2 := by omega
    have hm1_c2_lt : m1.c2 < n.c2 := by
      rcases hv.2.2.2.2.2.2.2.1 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
    have hp1_11_ge : p1 y11 ≥ p1 m2 := hy11_1_lb (p1 m2) (by omega) (by omega)
    have hp2_02_ge : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) (by omega) (by omega)
    exact no2Psum_elim n m1 m2 m2 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
      (by omega) (by omega) (by omega)

private theorem case2a_single_00_b0_u3_single (n m1 m2 y00 y11 y22 y02 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hb0 : p2 m1 = p2 m2) (hdp3 : p3 m1 < p3 m2)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy11 : candYij n m1 m2 1 1 = some y11)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy02 : candYij n m1 m2 0 2 = some y02)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (hp3_00_gt : p3 y00 ≥ p3 m2 + 1) (hp2_00_ge : p2 y00 ≥ p2 m2)
    (hu2_obs :
      (p1 y11 ≥ p1 m2 ∧ p3 y11 ≥ p3 m2 ∧ (p1 y11 ≥ p1 m2 + 1 ∨ p3 y11 ≥ p3 m2 + 1)) ∨
      (p1 y11 ≥ p1 m1 ∧ p3 y11 ≥ p3 m1 ∧ (p1 y11 ≥ p1 m1 + 1 ∨ p3 y11 ≥ p3 m1 + 1)) ∨
      (p1 y12 ≥ p1 m1 ∧ (p1 y12 ≥ p1 m1 + 1 ∨ p3 m2 - p3 m1 ≥ 2)) ∨
      (p1 y22 ≥ p1 m1 + 1) ∨
      (p1 y22 ≥ p1 m2 + 1 ∧ p3 y00 + p3 y22 ≥ p3 m2 + p3 m2))
    (m : Vec3) (_hm : m = m1 ∨ m = m2) (z : Vec3)
    (hz_cases : (m = m1 ∧ z = y22) ∨ (m = m2 ∧ z = y22) ∨ (m = m2 ∧ z = y02))
    (_hq1 : p1 m - p1 z ≤ 0) (hq2 : p2 m - p2 z ≤ 0)
    (hnot : ¬(p1 m - p1 z = 0 ∧ p2 m - p2 z = 0 ∧ p3 m - p3 z > 0)) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  obtain ⟨_, hy11_1_lb, hy11_1_le1, hy11_1_le2, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 (by omega) hy11
  obtain ⟨_, hy22_1_lb, hy22_1_le1, hy22_1_le3, hy22_2_lb, hy22_2_le2, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  obtain ⟨_, hy02_1, hy02_2_lb, hy02_2_le2, hy02_2_le3, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, hy12_1_le1, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 (by omega) hdp3 hy12
  have hy00_mem : y00 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) y00 hy00
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  have hp1_11_ge_12 : p1 y11 ≥ p1 y12 := hy11_1_lb (p1 y12) hy12_1_le1 (by omega)
  clear hy22_1_lb
  by_cases hm2_c3 : m2.c3 ≥ 2
  · have hp2_02_ge : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) (by omega) (by omega)
    rcases hu2_obs with ⟨h11a, h11b, h11c | h11c⟩ | ⟨h11a, h11b, h11c | h11c⟩ | ⟨h12a, h12b | h12b⟩ | h22_gt | ⟨h22_m2, h22_p3⟩
    · exact False.elim (no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem (by omega) (by omega) (by omega))
    · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem (by omega) (by omega) (by omega))
    · have hp1_m1_eq : p1 m1 = p1 m2 + 1 := by
        by_cases h : p1 m1 ≥ p1 m2 + 2
        · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem (by omega) (by omega) (by omega))
        · omega
      by_cases hp2_00 : p2 y00 ≥ p2 m2 + 1
      · exact False.elim (no2Psum_elim n m1 m2 m1 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem (by omega) (by omega) (by omega))
      · exact False.elim (no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem (by omega) (by omega) (by omega))
    · have hp1_m1_eq : p1 m1 = p1 m2 + 1 := by
        by_cases h : p1 m1 ≥ p1 m2 + 2
        · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem (by omega) (by omega) (by omega))
        · omega
      exact False.elim (no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem (by omega) (by omega) (by omega))
    · have hp1_m1_eq : p1 m1 = p1 m2 + 1 := by
        by_cases h : p1 m1 ≥ p1 m2 + 2
        · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem (by omega) (by omega) (by omega))
        · omega
      by_cases hp2_00 : p2 y00 ≥ p2 m2 + 1
      · exact False.elim (no2Psum_elim n m1 m2 m1 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem (by omega) (by omega) (by omega))
      · exact False.elim (no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem (by omega) (by omega) (by omega))
    · have hp1_m1_eq : p1 m1 = p1 m2 + 1 := by
        by_cases h : p1 m1 ≥ p1 m2 + 2
        · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem (by omega) (by omega) (by omega))
        · omega
      exact False.elim (no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem (by omega) (by omega) (by omega))
    · by_cases hp2_22 : p2 y22 ≥ p2 m1
      · exact False.elim (no2Psum_elim n m1 m2 m1 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem (by omega) (by omega) (by omega))
      · have hm1_c3_0 : m1.c3 = 0 := by
          apply Classical.byContradiction; intro hm1_c3_pos
          have : p2 y22 ≥ p2 m1 := hy22_2_lb (p2 m1) (by omega) (by omega)
          omega
        have hp1_11_ge_m1 : p1 y11 ≥ p1 m1 := hy11_1_lb (p1 m1) (by omega) (by omega)
        exact False.elim (no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem (by omega) (by omega) (by omega))
    · by_cases hp2_22 : p2 y22 ≥ p2 m2
      · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem (by omega) (by omega) (by omega))
      · have hm1_c3_0 : m1.c3 = 0 := by
          apply Classical.byContradiction; intro hm1_c3_pos
          have : p2 y22 ≥ p2 m2 := hy22_2_lb (p2 m2) (by omega) (by omega)
          omega
        have hp1_11_ge_m2 : p1 y11 ≥ p1 m2 + 1 := hy11_1_lb (p1 m2 + 1) (by omega) (by omega)
        exact False.elim (no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem (by omega) (by omega) (by omega))
  · have hm2_c3_1 : m2.c3 = 1 := by omega
    have hp2_02_ge : p2 y02 ≥ p2 m2 := hy02_2_lb (p2 m2) (by omega) (by omega)
    have hp1_m1_eq : p1 m1 = p1 m2 + 1 := by
      by_cases h : p1 m1 ≥ p1 m2 + 2
      · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem
          (by omega) (by omega) (by omega))
      · omega
    exfalso
    rcases hz_cases with ⟨hm_eq, hz_eq⟩ | ⟨hm_eq, hz_eq⟩ | ⟨hm_eq, hz_eq⟩
    · rw [hm_eq, hz_eq] at hq2 hnot
      have hp2_le_p3 : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
      omega
    · rw [hm_eq, hz_eq] at hq2 hnot
      have hp2_le_p3 : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
      omega
    · rw [hm_eq, hz_eq] at hq2 hnot
      omega

private theorem case2a_single_00_b0_u3_pair (n m1 m2 y00 y11 y22 y02 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hb0 : p2 m1 = p2 m2) (hdp3 : p3 m1 < p3 m2)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy11 : candYij n m1 m2 1 1 = some y11)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy02 : candYij n m1 m2 0 2 = some y02)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (hp3_00_gt : p3 y00 ≥ p3 m2 + 1) (hp2_00_ge : p2 y00 ≥ p2 m2)
    (mA zA : Vec3) (hmA : mA = m1 ∨ mA = m2)
    (hzA_eq : zA = y00 ∨ zA = y11 ∨ zA = y22 ∨ zA = y02 ∨ zA = y12)
    (hA2 : p2 mA - p2 zA < 0)
    (mB zB : Vec3) (hmB : mB = m1 ∨ mB = m2)
    (hzB_eq : zB = y00 ∨ zB = y11 ∨ zB = y22 ∨ zB = y02 ∨ zB = y12)
    (hB1 : p1 mB - p1 zB < 0) (hB2 : p2 mB - p2 zB > 0) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  obtain ⟨_, hy11_1_lb, hy11_1_le1, hy11_1_le2, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 (by omega) hy11
  obtain ⟨_, _, hy22_1_le1, hy22_1_le3, _, hy22_2_le2, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  obtain ⟨_, hy02_1, hy02_2_lb, hy02_2_le2, hy02_2_le3, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, hy12_1_le1, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 (by omega) hdp3 hy12
  have hy00_mem : y00 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) y00 hy00
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  have hm2_c2_ge2 : m2.c2 ≥ 2 := by
    have hp1_le_p2_22 : p1 y22 ≤ p2 y22 := by simp only [p1, p2]; omega
    rcases hmB with hmB_eq | hmB_eq <;> (try rw [hmB_eq] at hB1 hB2) <;>
      rcases hzB_eq with hzB_eq' | hzB_eq' | hzB_eq' | hzB_eq' | hzB_eq' <;> (try rw [hzB_eq'] at hB1 hB2) <;> omega
  have hp1_12_ge : p1 y12 ≥ p1 m2 + 1 := hy12_1_lb (p1 m2 + 1) (by omega) (by omega)
  by_cases ht1 : p1 m2 + p1 m2 ≤ p1 y00 + p1 y12 ∧ p2 m2 + p2 m2 ≤ p2 y00 + p2 y12 ∧ p3 m2 + p3 m2 ≤ p3 y00 + p3 y12
  · exact no2Psum_elim n m1 m2 m2 m2 y00 y12 hNo (by simp) (by simp) hy00_mem hy12_mem ht1.1 ht1.2.1 ht1.2.2
  · have hm2_c2_eq : (m2.c2 : Int) + 1 = n.c2 := by omega
    have hm2_c3_ge2 : m2.c3 ≥ 2 := by
      apply Classical.byContradiction; intro hle
      have hp2_le_p3_22 : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
      rcases hmA with hmA_eq | hmA_eq <;> (try rw [hmA_eq] at hA2) <;>
        rcases hzA_eq with hzA_eq' | hzA_eq' | hzA_eq' | hzA_eq' | hzA_eq' <;> (try rw [hzA_eq'] at hA2) <;> omega
    have hp2_02_gt : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) (by omega) (by omega)
    by_cases ht3 : p1 m2 + p1 m2 ≤ p1 y00 + p1 y02 ∧ p2 m2 + p2 m2 ≤ p2 y00 + p2 y02 ∧ p3 m2 + p3 m2 ≤ p3 y00 + p3 y02
    · exact no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem ht3.1 ht3.2.1 ht3.2.2
    · have ha1 : p1 m1 - p1 m2 = 1 := by omega
      have hp1_11_ge : p1 y11 ≥ p1 m2 + 1 := hy11_1_lb (p1 m2 + 1) (by omega) (by omega)
      exact no2Psum_elim n m1 m2 m1 m2 y02 y11 hNo (by simp) (by simp) hy02_mem hy11_mem
        (by omega) (by omega) (by omega)

private theorem case2a_single_00_b0_u3 (n m1 m2 y00 y11 y22 y02 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hb0 : p2 m1 = p2 m2) (hdp3 : p3 m1 < p3 m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy00 : candYij n m1 m2 0 0 = some y00) (hy11 : candYij n m1 m2 1 1 = some y11)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy02 : candYij n m1 m2 0 2 = some y02)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (hp3_00_gt : p3 y00 ≥ p3 m2 + 1) (hp2_00_ge : p2 y00 ≥ p2 m2)
    (hu2_obs :
      (p1 y11 ≥ p1 m2 ∧ p3 y11 ≥ p3 m2 ∧ (p1 y11 ≥ p1 m2 + 1 ∨ p3 y11 ≥ p3 m2 + 1)) ∨
      (p1 y11 ≥ p1 m1 ∧ p3 y11 ≥ p3 m1 ∧ (p1 y11 ≥ p1 m1 + 1 ∨ p3 y11 ≥ p3 m1 + 1)) ∨
      (p1 y12 ≥ p1 m1 ∧ (p1 y12 ≥ p1 m1 + 1 ∨ p3 m2 - p3 m1 ≥ 2)) ∨
      (p1 y22 ≥ p1 m1 + 1) ∨
      (p1 y22 ≥ p1 m2 + 1 ∧ p3 y00 + p3 y22 ≥ p3 m2 + p3 m2)) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  obtain ⟨_, _, _, _, hy11_2, _⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 (by omega) hy11
  obtain ⟨_, _, _, _, _, _, _, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  obtain ⟨_, hy02_1, _, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, _, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 (by omega) hdp3 hy12
  let diffs_ne := (basisDiffs n m1 m2 S).filter (fun d => !decide (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 > 0))
  let L := diffs_ne.map (fun d => (d.1, d.2.1))
  rcases feas_2d_pos_or_obs L with ⟨a', b', ha', hb', hposL⟩ | ⟨q, hqL, hq1, hq2⟩ | ⟨qA, hqAL, qB, hqBL, _hA1, hA2, hB1, hB2, _hcr⟩
  · refine slice_lex_u3_eps n m1 m2 S hdom a' b' ha' hb' ?_
    intro d hd hnot
    have hqm : (d.1, d.2.1) ∈ L := List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hnot]⟩, rfl⟩
    exact hposL _ hqm
  · exfalso
    rcases List.mem_map.mp hqL with ⟨d, hd, hdeq⟩
    have hd_f := List.mem_filter.mp hd
    have hnot : ¬ (d.1 = 0 ∧ d.2.1 = 0 ∧ d.2.2 > 0) := by
      intro hc; have hft := hd_f.2; simp only [hc] at hft; cases hft
    rcases (mem_basisDiffs n m1 m2 S d).mp hd_f.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
    dsimp only at hdeq hnot; rw [← hdeq] at hq1 hq2; dsimp only at hq1 hq2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
    rcases hm with hm_eq | hm_eq <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
    · rw [hy00] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2; omega
    · rw [hy11] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2; omega
    · rw [hy22] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2 hnot
      exact case2a_single_00_b0_u3_single n m1 m2 y00 y11 y22 y02 y12 hv hNo hdp1 hb0 hdp3 hy00 hy11 hy22 hy02 hy12
        hp3_00_gt hp2_00_ge hu2_obs m1 (Or.inl rfl) y22 (Or.inl ⟨rfl, rfl⟩) hq1 hq2 hnot
    · rw [hy02] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2; omega
    · rw [hy12] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2; omega
    · rw [hy00] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2; omega
    · rw [hy11] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2; omega
    · rw [hy22] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2 hnot
      exact case2a_single_00_b0_u3_single n m1 m2 y00 y11 y22 y02 y12 hv hNo hdp1 hb0 hdp3 hy00 hy11 hy22 hy02 hy12
        hp3_00_gt hp2_00_ge hu2_obs m2 (Or.inr rfl) y22 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hq1 hq2 hnot
    · rw [hy02] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2 hnot
      exact case2a_single_00_b0_u3_single n m1 m2 y00 y11 y22 y02 y12 hv hNo hdp1 hb0 hdp3 hy00 hy11 hy22 hy02 hy12
        hp3_00_gt hp2_00_ge hu2_obs m2 (Or.inr rfl) y02 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hq1 hq2 hnot
    · rw [hy12] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq1 hq2; omega
  · exfalso
    rcases List.mem_map.mp hqAL with ⟨dA, hdA, hAeq⟩
    have hdA_f := List.mem_filter.mp hdA
    rcases (mem_basisDiffs n m1 m2 S dA).mp hdA_f.1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
    dsimp only at hAeq; rw [← hAeq] at hA2; dsimp only at hA2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpAS
    have hzA_eq : zA = y00 ∨ zA = y11 ∨ zA = y22 ∨ zA = y02 ∨ zA = y12 := by
      rcases hpAS with rfl | rfl | rfl | rfl | rfl
      · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl; exact Or.inl rfl
      · rw [hy11] at hzA; rcases Option.some.inj hzA with rfl; exact Or.inr (Or.inl rfl)
      · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rcases List.mem_map.mp hqBL with ⟨dB, hdB, hBeq⟩
    have hdB_f := List.mem_filter.mp hdB
    rcases (mem_basisDiffs n m1 m2 S dB).mp hdB_f.1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
    dsimp only at hBeq; rw [← hBeq] at hB1 hB2; dsimp only at hB1 hB2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmB
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpBS
    have hzB_eq : zB = y00 ∨ zB = y11 ∨ zB = y22 ∨ zB = y02 ∨ zB = y12 := by
      rcases hpBS with rfl | rfl | rfl | rfl | rfl
      · rw [hy00] at hzB; rcases Option.some.inj hzB with rfl; exact Or.inl rfl
      · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl; exact Or.inr (Or.inl rfl)
      · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    exact case2a_single_00_b0_u3_pair n m1 m2 y00 y11 y22 y02 y12 hv hNo hdp1 hb0 hdp3 hy00 hy11 hy22 hy02 hy12
      hp3_00_gt hp2_00_ge mA zA hmA hzA_eq (by omega) mB zB hmB hzB_eq hB1 hB2

private theorem case2a_single_00 (n m1 m2 y00 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy00 : candYij n m1 m2 0 0 = some y00)
    (hq1 : (p1 m1 - p1 y00) * (p3 m2 - p3 m1) + (p3 m1 - p3 y00) * (p1 m1 - p1 m2) ≤ 0)
    (hq2 : (p2 m1 - p2 y00) * (p3 m2 - p3 m1) + (p3 m1 - p3 y00) * (p2 m1 - p2 m2) ≤ 0) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨hy00_box, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  have hy00_c1 : y00.c1 ≤ n.c1 := hy00_box.1
  have hp1_m2_pos : p1 m2 ≥ 1 := by change (m2.c1 : Int) ≥ 1; simp only [p1] at hy00_1; omega
  have hp3_00_gt : p3 y00 ≥ p3 m2 + 1 := by
    apply Classical.byContradiction; intro hnot
    have hmul1 : (p3 m1 - p3 y00) * (p1 m1 - p1 m2) ≥ (-(p3 m2 - p3 m1)) * (p1 m1 - p1 m2) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hdiff : p1 m1 - p1 y00 = (p1 m1 - p1 m2) + 1 := by omega
    rw [hdiff, Int.add_mul, Int.one_mul] at hq1
    rw [Int.neg_mul, Int.mul_comm (p3 m2 - p3 m1) (p1 m1 - p1 m2)] at hmul1
    omega
  by_cases hdp2_lt : p2 m2 < p2 m1
  · exact False.elim (case2a_single_00_bpos_false n m1 m2 y00 hv hNo hdp1 hdp2_lt hdp3 hy00 hp3_00_gt)
  · have hb0 : p2 m1 = p2 m2 := by omega
    have hp2_00_ge : p2 y00 ≥ p2 m2 := by
      rw [hb0, Int.sub_self, Int.mul_zero, Int.add_zero] at hq2
      apply Classical.byContradiction; intro hlt
      have : (p2 m2 - p2 y00) * (p3 m2 - p3 m1) ≥ 1 := Int.mul_pos (by omega) (by omega)
      omega
    obtain ⟨y11, hy11⟩ := candYij_isSome_11 n m1 m2 hv hdp2 (by omega)
    obtain ⟨y22, hy22⟩ := candYij_isSome_22 n m1 m2 hv (by omega) hdp3
    obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
    obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
    obtain ⟨_, _, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
    obtain ⟨_, _, _, hy22_1_le3, _, _, _, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
    obtain ⟨_, hy02_1, _, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
    obtain ⟨_, _, _, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
    let diffs_ne := (basisDiffs n m1 m2 S).filter (fun d => !decide (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0))
    let L := diffs_ne.map (fun d => (d.1, d.2.2))
    rcases feas_2d_pos_nonneg_or_obs L with ⟨a', c', ha', hposL⟩ | ⟨q, hqL, hq_1, hq_2⟩ | ⟨qA, hqAL, qB, hqBL, hA1, hA2, hB1, hB2, hcr⟩
    · refine slice_lex_u2_eps n m1 m2 S hdom a' c' ha' ?_
      intro d hd hnot
      have hqm : (d.1, d.2.2) ∈ L := List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hnot]⟩, rfl⟩
      exact hposL _ hqm
    · refine case2a_single_00_b0_u3 n m1 m2 y00 y11 y22 y02 y12 hv hNo hdp1 hb0 hdp3 hdom hy00 hy11 hy22 hy02 hy12 hp3_00_gt hp2_00_ge ?_
      rcases List.mem_map.mp hqL with ⟨d, hd, hdeq⟩
      have hd_f := List.mem_filter.mp hd
      have hnot : ¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0) := by
        intro hc; have hft := hd_f.2; simp only [hc] at hft; cases hft
      rcases (mem_basisDiffs n m1 m2 S d).mp hd_f.1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
      dsimp only at hdeq hnot; rw [← hdeq] at hq_1 hq_2; dsimp only at hq_1 hq_2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
      clear hq1 hq2 hdom hv hNo diffs_ne L hd hd_f hqL hdeq
      rcases hm with hm_eq | hm_eq <;> rcases hpS with rfl | rfl | rfl | rfl | rfl
      · rw [hy00] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2; omega
      · rw [hy11] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2 hnot
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2; omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2 hnot
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · rw [hy00] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2; omega
      · rw [hy11] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2 hnot
        exact Or.inl ⟨by omega, by omega, by omega⟩
      · rw [hy22] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2; omega
      · rw [hy02] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2; omega
      · rw [hy12] at hz; rcases Option.some.inj hz with rfl; rw [hm_eq] at hq_1 hq_2; omega
    · refine case2a_single_00_b0_u3 n m1 m2 y00 y11 y22 y02 y12 hv hNo hdp1 hb0 hdp3 hdom hy00 hy11 hy22 hy02 hy12 hp3_00_gt hp2_00_ge ?_
      have hp1_11_ge_12 : p1 y11 ≥ p1 y12 := by
        obtain ⟨_, hy11_1_lb, _, _, _, _⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
        exact hy11_1_lb (p1 y12) (by omega) (by omega)
      have hp1_11_ge_m2 : p1 y11 ≥ p1 m2 := by
        obtain ⟨_, hy11_1_lb, _, _, _, _⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
        exact hy11_1_lb (p1 m2) (by omega) (by omega)
      have hy00_mem : y00 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) y00 hy00
      have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
      have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
      have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
      have hp2_02_ge : p2 y02 ≥ p2 m2 := by
        obtain ⟨_, _, hy02_2_lb, _, _, _⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
        exact hy02_2_lb (p2 m2) (by omega) (by omega)
      have hp1_m1_eq : p1 m1 = p1 m2 + 1 := by
        by_cases h : p1 m1 ≥ p1 m2 + 2
        · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y02 hNo (by simp) (by simp) hy00_mem hy02_mem (by omega) (by omega) (by omega))
        · omega
      have hA1_neg : qA.1 < 0 := by
        apply Classical.byContradiction; intro hge
        have h0 : qA.1 = 0 := by omega
        rw [h0] at hcr
        have hp : qB.1 * qA.2 > 0 := Int.mul_pos hB1 hA2
        omega
      rcases List.mem_map.mp hqAL with ⟨dA, hdA, hAeq⟩
      have hdA_f := List.mem_filter.mp hdA
      rcases (mem_basisDiffs n m1 m2 S dA).mp hdA_f.1 with ⟨mA, hmA, pA, hpAS, zA, hzA, rfl⟩
      dsimp only at hAeq; rw [← hAeq] at hA1_neg hA2 hcr; dsimp only at hA1_neg hA2 hcr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmA
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpAS
      rcases hpAS with rfl | rfl | rfl | rfl | rfl
      · rw [hy00] at hzA; rcases Option.some.inj hzA with rfl
        exfalso; rcases hmA with hmA_eq | hmA_eq <;> (try rw [hmA_eq] at hA2) <;> omega
      · rw [hy11] at hzA; rcases Option.some.inj hzA with rfl
        have hmA2 : mA = m2 := by rcases hmA with hmA_eq | hmA_eq <;> (try rw [hmA_eq] at hA1_neg hA2) <;> omega
        rw [hmA2] at hA1_neg hA2
        exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y11 hNo (by simp) (by simp) hy00_mem hy11_mem (by omega) (by omega) (by omega))
      · rw [hy22] at hzA; rcases Option.some.inj hzA with rfl
        by_cases h22_gt : p1 y22 ≥ p1 m1 + 1
        · exact Or.inr (Or.inr (Or.inr (Or.inl h22_gt)))
        · have hmA2 : mA = m2 := by rcases hmA with hmA_eq | hmA_eq <;> (try rw [hmA_eq] at hA1_neg hA2) <;> omega
          rw [hmA2] at hA1_neg hA2 hcr
          have hp1_22_eq : p1 y22 = p1 m1 := by omega
          rcases List.mem_map.mp hqBL with ⟨dB, hdB, hBeq⟩
          have hdB_f := List.mem_filter.mp hdB
          rcases (mem_basisDiffs n m1 m2 S dB).mp hdB_f.1 with ⟨mB, hmB, pB, hpBS, zB, hzB, rfl⟩
          dsimp only at hBeq; rw [← hBeq] at hB1 hB2 hcr; dsimp only at hB1 hB2 hcr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmB
          simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpBS
          have hqA1_val : -(p1 m2 - p1 y22) = 1 := by omega
          rw [hqA1_val, Int.one_mul] at hcr
          rcases hpBS with rfl | rfl | rfl | rfl | rfl
          · rw [hy00] at hzB; rcases Option.some.inj hzB with rfl
            rcases hmB with hmB_eq | hmB_eq
            · rw [hmB_eq] at hcr
              have hp1_diff : p1 m1 - p1 y00 = 2 := by omega
              rw [hp1_diff] at hcr
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
            · rw [hmB_eq] at hcr
              have hp1_diff : p1 m2 - p1 y00 = 1 := by omega
              rw [hp1_diff, Int.one_mul] at hcr
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
          · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl
            have hmul : (p1 mB - p1 y11) * (p3 m2 - p3 y22) ≥ 1 * (p3 m2 - p3 y22) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            rw [Int.one_mul] at hmul
            rcases hmB with hmB_eq | hmB_eq <;> (try rw [hmB_eq] at hcr hmul hB1 hB2)
            · exact Or.inl ⟨by omega, by omega, Or.inr (by omega)⟩
            · exact Or.inl ⟨by omega, by omega, Or.inr (by omega)⟩
          · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl
            exfalso; rcases hmB with hmB_eq | hmB_eq <;> (try rw [hmB_eq] at hB1 hB2) <;> omega
          · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl
            exfalso
            have hmul : (p1 mB - p1 y02) * (p3 m2 - p3 y22) ≥ 1 * (p3 m2 - p3 y22) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            rw [Int.one_mul] at hmul
            rcases hmB with hmB_eq | hmB_eq <;> (try rw [hmB_eq] at hcr hmul hB1 hB2) <;> omega
          · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
            exfalso
            have hmul : (p1 mB - p1 y12) * (p3 m2 - p3 y22) ≥ 1 * (p3 m2 - p3 y22) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            rw [Int.one_mul] at hmul
            rcases hmB with hmB_eq | hmB_eq <;> (try rw [hmB_eq] at hcr hmul hB1 hB2) <;> omega
      · rw [hy02] at hzA; rcases Option.some.inj hzA with rfl
        exfalso; rcases hmA with hmA_eq | hmA_eq <;> (try rw [hmA_eq] at hA1_neg) <;> omega
      · rw [hy12] at hzA; rcases Option.some.inj hzA with rfl
        have hmA2 : mA = m2 := by rcases hmA with hmA_eq | hmA_eq <;> (try rw [hmA_eq] at hA1_neg hA2) <;> omega
        rw [hmA2] at hA1_neg hA2
        by_cases hp2_00 : p2 y00 ≥ p2 m2 + 1
        · exact False.elim (no2Psum_elim n m1 m2 m2 m2 y00 y12 hNo (by simp) (by simp) hy00_mem hy12_mem (by omega) (by omega) (by omega))
        · exact Or.inl ⟨by omega, by omega, Or.inl (by omega)⟩

private theorem mul3_swap (a b c : Int) : a * (b * c) = c * (b * a) := by
  calc a * (b * c) = (a * b) * c := (Int.mul_assoc a b c).symm
    _ = c * (a * b) := Int.mul_comm _ c
    _ = c * (b * a) := by rw [Int.mul_comm a b]

private theorem cross_sub_identity (a b c : Int) :
    b * ((a + 1) * c - 1) - a * ((b + 1) * c + 1) = (b - a) * c - (a + b) := by
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.sub_mul]
  have h1 : b * (a * c) = a * (b * c) := by
    rw [← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]
  rw [h1]
  omega

private theorem mul_sub_bound (x y c b : Int) (hx : x ≤ b) (hy : y ≤ -2 * c - 1) (hc : c ≥ 1) (hb : b ≥ 1) :
    x * c + y * b < 0 := by
  have h1 : x * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hx (by omega)
  have h2 : y * b ≤ (-2 * c - 1) * b := Int.mul_le_mul_of_nonneg_right hy (by omega)
  have h3 : (-2 * c - 1) * b = -(2 * (b * c)) - b := by
    rw [Int.sub_mul, Int.one_mul]
    have hmul : (-2 * c) * b = -(2 * (b * c)) := by
      rw [Int.neg_mul 2 c, Int.neg_mul (2 * c) b, Int.mul_assoc 2 c b, Int.mul_comm c b]
    rw [hmul]
  have h4 : b * c ≥ 1 := Int.mul_pos hb hc
  omega

private theorem mul_sub_bound2 (x y c b : Int) (hx : x ≤ b + 1) (hy : y ≤ -2 * c - 1) (hc : c ≥ 1) (hb : b ≥ 1) :
    x * c + y * b < 0 := by
  have h1 : x * c ≤ (b + 1) * c := Int.mul_le_mul_of_nonneg_right hx (by omega)
  have h2 : y * b ≤ (-2 * c - 1) * b := Int.mul_le_mul_of_nonneg_right hy (by omega)
  have h1' : (b + 1) * c = b * c + c := by rw [Int.add_mul, Int.one_mul]
  have h2' : (-2 * c - 1) * b = -(2 * (b * c)) - b := by
    rw [Int.sub_mul, Int.one_mul]
    have hmul : (-2 * c) * b = -(2 * (b * c)) := by
      rw [Int.neg_mul 2 c, Int.neg_mul (2 * c) b, Int.mul_assoc 2 c b, Int.mul_comm c b]
    rw [hmul]
  have h3 : b * c ≥ 1 * c := Int.mul_le_mul_of_nonneg_right hb (by omega)
  rw [Int.one_mul] at h3
  omega

private theorem case2a_pB_02_false (n m1 m2 y02 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy02 : candYij n m1 m2 0 2 = some y02)
    (hq1 : (p1 m1 - p1 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p1 m1 - p1 m2) ≤ 0) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  have hc_ge2 : p3 m2 - p3 m1 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have hc1 : p3 m2 - p3 m1 = 1 := by omega
    have hz : p3 m1 - p3 y02 = 0 := by omega
    rw [hc1, hz] at hq1
    simp only [Int.zero_mul, Int.add_zero, Int.mul_one] at hq1; omega
  have ha_ge2 : p1 m1 - p1 m2 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have ha1 : p1 m1 - p1 m2 = 1 := by omega
    have h1 : p1 m1 - p1 y02 = 1 := by omega
    have h3 : p3 m1 - p3 y02 = -(p3 m2 - p3 m1) + 1 := by omega
    rw [ha1, h1, h3] at hq1
    simp only [Int.one_mul, Int.mul_one] at hq1; omega
  obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
  obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  clear hq1
  by_cases hm1_c2_lt : m1.c2 + 2 ≤ n.c2
  · have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := hy02_2_lb (p2 m1 + 1) (by omega) (by omega)
    by_cases hp1_12_gt : p1 y12 ≥ p1 m1 + 1
    · exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
        (by omega) (by omega) (by omega)
    · by_cases hm1_n1 : m1.c1 < n.c1 ∧ m1.c2 ≥ 2
      · exact absurd (hy12_1_lb (p1 m1 + 1) (by omega) (by omega)) hp1_12_gt
      · have hp1_12_ge : p1 y12 ≥ p1 m1 - 1 := hy12_1_lb (p1 m1 - 1) (by omega) (by omega)
        exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)
  · have hp2_02_ge : p2 y02 ≥ p1 m1 - 1 + n.c2 := hy02_2_lb (p1 m1 - 1 + n.c2) (by omega) (by omega)
    by_cases hm1_c2_n2 : m1.c2 = n.c2
    · have hm2_c2_lt : m2.c2 < n.c2 := by
        rcases hv.2.2.2.2.2.2.2.1 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
      exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02_mem hy02_mem
        (by omega) (by omega) (by omega)
    · exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02_mem hy02_mem
        (by omega) (by omega) (by omega)

private theorem case2a_pA_12_false (n m1 m2 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy12 : candYij n m1 m2 1 2 = some y12)
    (hq2 : (p2 m1 - p2 y12) * (p3 m2 - p3 m1) + (p3 m1 - p3 y12) * (p2 m1 - p2 m2) ≤ 0) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  have hc_ge2 : p3 m2 - p3 m1 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have hc1 : p3 m2 - p3 m1 = 1 := by omega
    have hz : p3 m1 - p3 y12 = 0 := by omega
    rw [hc1, hz] at hq2
    simp only [Int.zero_mul, Int.add_zero, Int.mul_one] at hq2; omega
  have hb_ge2 : p2 m1 - p2 m2 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have : p2 m1 - p2 m2 = 0 ∨ p2 m1 - p2 m2 = 1 := by omega
    rcases this with hb0 | hb1
    · rw [hb0] at hq2
      have hz2 : p2 m1 - p2 y12 = 1 := by omega
      rw [hz2] at hq2; simp only [Int.mul_zero, Int.add_zero, Int.one_mul] at hq2; omega
    · rw [hb1] at hq2
      have h2 : p2 m1 - p2 y12 = 1 := by omega
      have h3 : p3 m1 - p3 y12 = -(p3 m2 - p3 m1) + 1 := by omega
      rw [h2, h3] at hq2; simp only [Int.one_mul, Int.mul_one] at hq2; omega
  obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  clear hq2
  by_cases hm1_c2_0 : m1.c2 = 0
  · rcases hv.2.2.2.2.2.2.2.2.1 with ⟨h1, _⟩ | ⟨h2, _⟩
    · omega
    · have hp1_12_ge : p1 y12 ≥ p1 m2 + 1 := hy12_1_lb (p1 m2 + 1) (by omega) (by omega)
      have hp2_02_ge : p2 y02 ≥ p2 m2 + 2 := hy02_2_lb (p2 m2 + 2) (by omega) (by omega)
      exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
        (by omega) (by omega) (by omega)
  · have hp1_12_ge : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) (by omega) (by omega)
    by_cases hm1_c2_lt : m1.c2 + 2 ≤ n.c2
    · have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := hy02_2_lb (p2 m1 + 1) (by omega) (by omega)
      by_cases hm1_n1 : m1.c1 < n.c1 ∧ m1.c2 ≥ 2
      · have hp1_12_gt : p1 y12 ≥ p1 m1 + 1 := hy12_1_lb (p1 m1 + 1) (by omega) (by omega)
        exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)
      · exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)
    · have hp2_02_ge : p2 y02 ≥ p1 m1 - 1 + n.c2 := hy02_2_lb (p1 m1 - 1 + n.c2) (by omega) (by omega)
      by_cases ha_ge2 : p1 m1 - p1 m2 ≥ 2
      · exact no2Psum_elim n m1 m2 m1 m2 y02 y02 hNo (by simp) (by simp) hy02_mem hy02_mem
          (by omega) (by omega) (by omega)
      · exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)

private theorem case2a_pair_00_imposs (n m1 m2 y00 zB : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy00 : candYij n m1 m2 0 0 = some y00)
    (hqA1 : (p1 m1 - p1 y00) * (p3 m2 - p3 m1) + (p3 m1 - p3 y00) * (p1 m1 - p1 m2) > 0)
    (hqA2 : (p2 m1 - p2 y00) * (p3 m2 - p3 m1) + (p3 m1 - p3 y00) * (p2 m1 - p2 m2) < 0)
    (pB : Nat × Nat) (hpB : pB = (1, 1) ∨ pB = (2, 2) ∨ pB = (1, 2))
    (hzB : candYij n m1 m2 pB.1 pB.2 = some zB)
    (hqB1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p1 m1 - p1 m2) < 0)
    (hqB2 : (p2 m1 - p2 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p2 m1 - p2 m2) > 0) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨hy00_box, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
  have hy00_p1_nn : 0 ≤ p1 y00 := by simp only [p1]; omega
  have hp1_m2_pos : p1 m2 ≥ 1 := by omega
  have hp2_m2_pos : p2 m2 ≥ 1 := by omega
  have hc_ge2 : p3 m2 - p3 m1 ≥ 2 := by
    apply Classical.byContradiction; intro hnot
    have hc1 : p3 m2 - p3 m1 = 1 := by omega
    have hp3_00_le : p3 y00 ≤ p3 m1 + 1 := by
      apply Classical.byContradiction; intro hgt
      have hmul : (p3 m1 - p3 y00) * (p1 m1 - p1 m2) ≤ (-2) * (p1 m1 - p1 m2) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [hc1, Int.mul_one] at hqA1
      omega
    have hp3_00_ge : p3 y00 ≥ p3 m1 + 1 := by
      apply Classical.byContradiction; intro hle
      have hp3_nonneg : p3 m1 - p3 y00 ≥ 0 := by omega
      have h1 : (p3 m1 - p3 y00) * (p2 m1 - p2 m2) ≥ 0 := Int.mul_nonneg hp3_nonneg (by omega)
      rw [hc1, Int.mul_one] at hqA2
      have h2 : (p2 m1 - p2 y00) ≥ 0 := by omega
      omega
    have hp3_diff : p3 m1 - p3 y00 = -1 := by omega
    rw [hc1, hp3_diff, Int.mul_one, Int.neg_mul, Int.one_mul] at hqA2
    have : p3 m2 - p2 m2 = m2.c3 := by simp only [p2, p3]; omega
    clear hqA1 hqB1 hqB2
    omega
  obtain ⟨y11, hy11⟩ := candYij_isSome_11 n m1 m2 hv hdp2 hp2_m2_pos
  obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
  obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
  obtain ⟨_, hy11_1_lb, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
  have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  by_cases hm1_c2_0 : m1.c2 = 0 ∧ p1 m1 = p1 m2 + 1
  · by_cases hb0 : p2 m1 = p2 m2
    · have hp2_00_gt : p2 y00 ≥ p2 m2 + 1 := by
        rw [hb0, Int.sub_self, Int.mul_zero, Int.add_zero] at hqA2
        apply Classical.byContradiction; intro hle
        have : (p2 m2 - p2 y00) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
        clear hqA1 hqB1 hqB2; omega
      have hm2_c3_ge2 : m2.c3 ≥ 2 := by
        have : p3 m2 - p3 m1 ≤ (m2.c3 : Int) - m1.c3 := by simp only [p2, p3] at hb0 ⊢; omega
        omega
      rcases hpB with rfl | rfl | rfl
      · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl
        have hp3_11_gt : p3 y11 ≥ p3 m2 + 1 := by
          have ha1 : p1 m1 - p1 m2 = 1 := by omega
          have hp1_eq : p1 y11 = p1 m2 := by
            have := hy11_1_lb (p1 m2) (by omega) (by omega)
            omega
          rw [ha1, (by omega : p1 m1 - p1 y11 = 1), Int.one_mul, Int.mul_one] at hqB1
          clear hqA1 hqA2 hqB2; omega
        have hp2_02_ge : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) (by omega) (by omega)
        have hp1_11_ge : p1 y11 ≥ p1 m2 := hy11_1_lb (p1 m2) (by omega) (by omega)
        clear hqA1 hqA2 hqB1 hqB2
        exact no2Psum_elim n m1 m2 m2 m2 y11 y02 hNo (by simp) (by simp) hy11_mem hy02_mem (by omega) (by omega) (by omega)
      · obtain ⟨_, _, _, _, _, _, _, _⟩ := candYij_eval_22 n m1 m2 zB hm1 hdp3 hzB
        have ha1 : p1 m1 - p1 m2 = 1 := by omega
        have hp1_22_gt : p1 zB ≥ p1 m1 + 1 := by
          apply Classical.byContradiction; intro hle
          have h1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          have h2 : (p3 m1 - p3 zB) * (p1 m1 - p1 m2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          omega
        have hp2_22_gt : p2 zB ≥ p2 m1 + 1 := by simp only [p1, p2] at hp1_22_gt ⊢; omega
        rw [hb0, Int.sub_self, Int.mul_zero, Int.add_zero] at hqB2
        have hnonpos : (p2 m2 - p2 zB) * (p3 m2 - p3 m1) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        clear hqA1 hqA2 hqB1
        omega
      · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
        have hp1_12_ge : p1 y12 ≥ p1 m2 := hy12_1_lb (p1 m2) (by omega) (by omega)
        have ha1 : p1 m1 - p1 m2 = 1 := by omega
        have hd1 : p1 m1 - p1 y12 = 1 := by omega
        rw [ha1, hd1, Int.one_mul, Int.mul_one] at hqB1; omega
    · have hm2_c2_0 : m2.c2 = 0 := by omega
      have hp1m1 : p1 m1 = p2 m1 := by simp only [p1, p2]; omega
      have hp1m2 : p1 m2 = p2 m2 := by simp only [p1, p2]; omega
      rcases hpB with rfl | rfl | rfl
      · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl
        have hp1_ge : p1 y11 ≥ p2 m2 - 1 := hy11_1_lb (p2 m2 - 1) (by omega) (by omega)
        have hp1_le : p1 y11 ≤ p2 y11 := by simp only [p1, p2]; omega
        have hp1_eq : p1 y11 = p2 y11 := by omega
        rw [hp1m1, hp1m2, hp1_eq] at hqB1
        omega
      · obtain ⟨_, _, _, _, _, _, _, _⟩ := candYij_eval_22 n m1 m2 zB hm1 hdp3 hzB
        have ha1 : p1 m1 - p1 m2 = 1 := by omega
        have hp1_22_gt : p1 zB ≥ p1 m1 + 1 := by
          apply Classical.byContradiction; intro hle
          have h1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          have h2 : (p3 m1 - p3 zB) * (p1 m1 - p1 m2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          omega
        have hp2_22_gt : p2 zB ≥ p2 m1 + 1 := by simp only [p1, p2] at hp1_22_gt ⊢; omega
        have hb1 : p2 m1 - p2 m2 = 1 := by omega
        have hmul : (p2 m1 - p2 zB) * (p3 m2 - p3 m1) ≤ (-1) * (p3 m2 - p3 m1) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        rw [Int.neg_mul, Int.one_mul] at hmul
        rw [hb1, Int.mul_one] at hqB2; omega
      · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl
        have hp1_ge : p1 y12 ≥ p1 m2 := hy12_1_lb (p1 m2) (by omega) (by omega)
        have hp1_le : p1 y12 ≤ p2 y12 := by simp only [p1, p2]; omega
        have hp1_eq : p1 y12 = p2 y12 := by omega
        rw [hp1m1, hp1m2, hp1_eq] at hqB1
        omega
  · have hp1_12 : p1 y12 ≥ p1 m2 + 1 := hy12_1_lb (p1 m2 + 1) (by omega) (by omega)
    by_cases hp2_02_ge : p2 y02 ≥ p2 m2 + 1
    · clear hqA1 hqA2 hqB1 hqB2
      exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem (by omega) (by omega) (by omega)
    · have hm2_c3_1_or_n2 : m2.c3 ≤ 1 ∨ n.c2 = m2.c2 := by
        apply Classical.byContradiction; intro hnot
        have : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) (by omega) (by omega)
        exact hp2_02_ge this
      rcases hm2_c3_1_or_n2 with hc3_le | hn2_eq
      · have : p3 m2 - p3 m1 ≤ (m2.c3 : Int) - m1.c3 := by simp only [p2, p3] at hdp2 ⊢; omega
        omega
      · have hm1_c2_lt : m1.c2 < n.c2 := by
          rcases hv.2.2.2.2.2.2.2.1 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
        have hb_lt_a : p2 m1 - p2 m2 ≤ p1 m1 - p1 m2 - 1 := by omega
        have hp2_00_eq : p2 y00 = p2 m2 - 1 := by omega
        have hp3_00_gt : p3 y00 - p3 m1 ≥ 1 := by
          have : p2 m1 - p2 y00 = p2 m1 - p2 m2 + 1 := by omega
          apply Classical.byContradiction; intro hle
          have : (p3 m1 - p3 y00) * (p2 m1 - p2 m2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          have : (p2 m1 - p2 y00) * (p3 m2 - p3 m1) ≥ 1 := Int.mul_pos (by omega) (by omega)
          omega
        have hA1' : (p3 y00 - p3 m1) * (p1 m1 - p1 m2) ≤ (p1 m1 - p1 m2 + 1) * (p3 m2 - p3 m1) - 1 := by
          have h1 : p1 m1 - p1 y00 = p1 m1 - p1 m2 + 1 := by omega
          have h2 : (p3 m1 - p3 y00) * (p1 m1 - p1 m2) = -((p3 y00 - p3 m1) * (p1 m1 - p1 m2)) := by
            rw [← Int.neg_mul]; congr 1; omega
          rw [h1, h2] at hqA1; omega
        have hA2' : (p3 y00 - p3 m1) * (p2 m1 - p2 m2) ≥ (p2 m1 - p2 m2 + 1) * (p3 m2 - p3 m1) + 1 := by
          have h1 : p2 m1 - p2 y00 = p2 m1 - p2 m2 + 1 := by omega
          have h2 : (p3 m1 - p3 y00) * (p2 m1 - p2 m2) = -((p3 y00 - p3 m1) * (p2 m1 - p2 m2)) := by
            rw [← Int.neg_mul]; congr 1; omega
          rw [h1, h2] at hqA2; omega
        have hm_eq := mul3_swap (p2 m1 - p2 m2) (p3 y00 - p3 m1) (p1 m1 - p1 m2)
        have hL : (p2 m1 - p2 m2) * ((p3 y00 - p3 m1) * (p1 m1 - p1 m2)) ≤
            (p2 m1 - p2 m2) * ((p1 m1 - p1 m2 + 1) * (p3 m2 - p3 m1) - 1) :=
          Int.mul_le_mul_of_nonneg_left hA1' (by omega)
        have hR : (p1 m1 - p1 m2) * ((p3 y00 - p3 m1) * (p2 m1 - p2 m2)) ≥
            (p1 m1 - p1 m2) * ((p2 m1 - p2 m2 + 1) * (p3 m2 - p3 m1) + 1) :=
          Int.mul_le_mul_of_nonneg_left hA2' (by omega)
        have hdiff_c := cross_sub_identity (p1 m1 - p1 m2) (p2 m1 - p2 m2) (p3 m2 - p3 m1)
        have hneg_c : ((p2 m1 - p2 m2) - (p1 m1 - p1 m2)) * (p3 m2 - p3 m1) ≤ (-1) * (p3 m2 - p3 m1) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        rw [Int.neg_mul, Int.one_mul] at hneg_c
        clear hqA1 hqA2 hqB1 hqB2 hA1' hA2'
        omega

private theorem case2a_pair_02_imposs (n m1 m2 y02 zB : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy02 : candYij n m1 m2 0 2 = some y02)
    (hqA1 : (p1 m1 - p1 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p1 m1 - p1 m2) > 0)
    (hqA2 : (p2 m1 - p2 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p2 m1 - p2 m2) < 0)
    (pB : Nat × Nat) (hpB : pB = (0, 0) ∨ pB = (1, 1) ∨ pB = (1, 2))
    (hzB : candYij n m1 m2 pB.1 pB.2 = some zB)
    (hqB1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p1 m1 - p1 m2) < 0)
    (hqB2 : (p2 m1 - p2 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p2 m1 - p2 m2) > 0) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hc_or_a : p3 m2 - p3 m1 = 1 ∨ p1 m1 - p1 m2 = 1 := by
    apply Classical.byContradiction; intro hnot
    have hmul : (p3 m2 - p3 m1 - 1) * (p1 m1 - p1 m2) ≥ (p3 m2 - p3 m1 - 1) * 2 :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hdiff1 : p1 m1 - p1 y02 = 1 := by omega
    have hdiff3 : p3 m1 - p3 y02 = -(p3 m2 - p3 m1 - 1) := by omega
    rw [hdiff1, hdiff3, Int.one_mul, Int.neg_mul] at hqA1
    omega
  have hp2_02_gt_m2 : p2 y02 ≥ p2 m2 + 1 := by
    apply Classical.byContradiction; intro hle
    have h1 : (p2 m1 - p2 y02) * (p3 m2 - p3 m1) ≥ (p2 m1 - p2 m2) * (p3 m2 - p3 m1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (p3 m1 - p3 y02) * (p2 m1 - p2 m2) ≥ (-(p3 m2 - p3 m1 - 1)) * (p2 m1 - p2 m2) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.mul_comm (p2 m1 - p2 m2) (p3 m2 - p3 m1)] at h1
    rw [Int.neg_mul] at h2
    have h3 : (p3 m2 - p3 m1 - 1) * (p2 m1 - p2 m2) =
        (p3 m2 - p3 m1) * (p2 m1 - p2 m2) - (p2 m1 - p2 m2) := by
      rw [Int.sub_mul, Int.one_mul]
    clear hqA1 hqB1 hqB2
    omega
  rcases hpB with rfl | rfl | rfl
  · obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 zB hm1 hm2 (by omega) hzB
    have hzB_mem : zB ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) zB hzB
    have hp3_00_gt : p3 zB ≥ p3 m2 + 1 := by
      apply Classical.byContradiction; intro hle
      have h1 : (p3 m1 - p3 zB) * (p1 m1 - p1 m2) ≥ (-(p3 m2 - p3 m1)) * (p1 m1 - p1 m2) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hdiff : p1 m1 - p1 zB = (p1 m1 - p1 m2) + 1 := by omega
      rw [hdiff, Int.add_mul, Int.one_mul] at hqB1
      rw [Int.neg_mul, Int.mul_comm (p3 m2 - p3 m1) (p1 m1 - p1 m2)] at h1
      omega
    have ha_ge2 : p1 m1 - p1 m2 ≥ 2 := by
      apply Classical.byContradiction; intro hle
      have ha1 : p1 m1 - p1 m2 = 1 := by omega
      have hdiff1 : p1 m1 - p1 zB = 2 := by omega
      rw [ha1, hdiff1, Int.mul_one] at hqB1
      have hp3_00_far : p3 zB - p3 m1 ≥ 2 * (p3 m2 - p3 m1) + 1 := by omega
      by_cases hb0 : p2 m1 - p2 m2 = 0
      · rw [hb0, Int.mul_zero, Int.add_zero] at hqA2 hqB2
        have hp2_02_gt_m1 : p2 y02 ≥ p2 m1 + 1 := by
          apply Classical.byContradiction; intro h
          have : (p2 m1 - p2 y02) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
          omega
        have hp2_00_lt_m1 : p2 zB ≤ p2 m1 - 1 := by
          apply Classical.byContradiction; intro h
          have : (p2 m1 - p2 zB) * (p3 m2 - p3 m1) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
        clear hqA1 hqA2 hqB1 hqB2
        omega
      · by_cases hn2 : n.c2 ≥ m2.c2 + 2
        · have := mul_sub_bound (p2 m1 - p2 zB) (p3 m1 - p3 zB) (p3 m2 - p3 m1) (p2 m1 - p2 m2)
            (by omega) (by omega) (by omega) (by omega)
          omega
        · by_cases hn2_eq : n.c2 = m2.c2 + 1
          · have := mul_sub_bound2 (p2 m1 - p2 zB) (p3 m1 - p3 zB) (p3 m2 - p3 m1) (p2 m1 - p2 m2)
              (by omega) (by omega) (by omega) (by omega)
            omega
          · clear hqA1 hqA2 hqB1 hqB2
            omega
    have hp2_00_ge : p2 zB ≥ p2 m2 - 1 := by omega
    clear hqA1 hqA2 hqB1 hqB2
    exact no2Psum_elim n m1 m2 m2 m2 zB y02 hNo (by simp) (by simp) hzB_mem hy02_mem
      (by omega) (by omega) (by omega)
  · obtain ⟨hzB_box, hy11_1_lb, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 zB hm1 hm2 hdp2 hzB
    have hzB_box' : zB.c1 ≤ n.c1 ∧ zB.c2 ≤ n.c2 ∧ zB.c3 ≤ n.c3 := hzB_box
    have hzB_p1_le_p2 : p1 zB ≤ p2 zB := by simp only [p1, p2]; omega
    have hzB_mem : zB ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) zB hzB
    obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
    obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
    have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
    by_cases hp3_11_le_m1 : p3 zB ≤ p3 m1
    · have hp1_11_gt : p1 zB ≥ p1 m1 + 1 := by
        apply Classical.byContradiction; intro hle
        have hdiff : p3 m1 - p3 zB = 0 := by omega
        rw [hdiff, Int.zero_mul, Int.add_zero] at hqB1
        have : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
        clear hqA1 hqA2 hqB2; omega
      have hc1 : p3 m2 - p3 m1 = 1 := by omega
      have hp3_eq : p3 zB = p3 m1 := by omega
      have hp2_02_gt_m1 : p2 y02 ≥ p2 m1 + 1 := by
        rw [hc1, (by omega : p3 m1 - p3 y02 = 0), Int.zero_mul, Int.add_zero, Int.mul_one] at hqA2
        clear hqA1 hqB1 hqB2; omega
      have hp1_12_gt : p1 y12 ≥ p1 m1 + 1 := hy12_1_lb (p1 m1 + 1) (by omega) (by omega)
      clear hqA1 hqA2 hqB1 hqB2
      exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
        (by omega) (by omega) (by omega)
    · have hp3_11_gt_m1 : p3 zB ≥ p3 m1 + 1 := by omega
      by_cases hc1 : p3 m2 - p3 m1 = 1
      · have hp2_02_gt_m1 : p2 y02 ≥ p2 m1 + 1 := by
          rw [hc1, (by omega : p3 m1 - p3 y02 = 0), Int.zero_mul, Int.add_zero, Int.mul_one] at hqA2
          clear hqA1 hqB1 hqB2; omega
        by_cases hm2_c2_0 : m2.c2 = 0
        · by_cases hm1_c2_0 : m1.c2 = 0
          · have hp1m1 : p1 m1 = p2 m1 := by simp only [p1, p2]; omega
            have hp1m2 : p1 m2 = p2 m2 := by simp only [p1, p2]; omega
            have hp1_ge : p1 zB ≥ p2 m2 - 1 := hy11_1_lb (p2 m2 - 1) (by omega) (by omega)
            have hp1_eq : p1 zB = p2 zB := by omega
            rw [hp1m1, hp1m2, hp1_eq] at hqB1
            clear hqA1 hqA2; omega
          · have hb_ge2 : p2 m1 - p2 m2 ≥ 2 := by omega
            have hp1_le : p1 zB ≤ p1 m2 - 1 := by omega
            have hp3_far : p3 zB - p3 m1 ≥ 2 := by
              apply Classical.byContradiction; intro hle
              have h3 : p3 m1 - p3 zB = -1 := by omega
              rw [hc1, h3, Int.mul_one, Int.neg_mul, Int.one_mul] at hqB1
              clear hqA1 hqA2 hqB2; omega
            have hmul : (p3 m1 - p3 zB) * (p2 m1 - p2 m2) ≤ (-2) * (p2 m1 - p2 m2) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            rw [hc1, Int.mul_one, (by omega : p2 m1 - p2 zB = (p2 m1 - p2 m2) + 1)] at hqB2
            clear hqA1 hqA2 hqB1; omega
        · have hp1_11_m2 : p1 zB ≥ p1 m2 := hy11_1_lb (p1 m2) (by omega) (by omega)
          by_cases hp3_11_gt : p3 zB ≥ p3 m2 + 1
          · clear hqA1 hqA2 hqB1 hqB2
            exact no2Psum_elim n m1 m2 m2 m2 zB y02 hNo (by simp) (by simp) hzB_mem hy02_mem
              (by omega) (by omega) (by omega)
          · have h3 : p3 m1 - p3 zB = -1 := by omega
            rw [hc1, h3, Int.mul_one, Int.neg_mul, Int.one_mul] at hqB1
            have hp1_11_gt_m2 : p1 zB ≥ p1 m2 + 1 := by clear hqA1 hqA2 hqB2; omega
            clear hqA1 hqA2 hqB1 hqB2
            exact no2Psum_elim n m1 m2 m1 m2 zB y02 hNo (by simp) (by simp) hzB_mem hy02_mem
              (by omega) (by omega) (by omega)
      · have ha1 : p1 m1 - p1 m2 = 1 := by rcases hc_or_a with h | h; exact absurd h hc1; exact h
        by_cases hgt : p3 zB ≥ p3 m2 + 1
        · by_cases hp1_11_m2 : p1 zB ≥ p1 m2
          · clear hqA1 hqA2 hqB1 hqB2
            exact no2Psum_elim n m1 m2 m2 m2 zB y02 hNo (by simp) (by simp) hzB_mem hy02_mem (by omega) (by omega) (by omega)
          · have hm2_c2_0 : m2.c2 = 0 := by
              apply Classical.byContradiction; intro hne
              exact hp1_11_m2 (hy11_1_lb (p1 m2) (by omega) (by omega))
            by_cases hm1_c2_0 : m1.c2 = 0
            · have hp1m1 : p1 m1 = p2 m1 := by simp only [p1, p2]; omega
              have hp1m2 : p1 m2 = p2 m2 := by simp only [p1, p2]; omega
              have hp1_ge : p1 zB ≥ p2 m2 - 1 := hy11_1_lb (p2 m2 - 1) (by omega) (by omega)
              have hp1_eq : p1 zB = p2 zB := by omega
              rw [hp1m1, hp1m2, hp1_eq] at hqB1
              clear hqA1 hqA2; omega
            · have hp1_12_m1 : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) (by omega) (by omega)
              clear hqA1 hqA2 hqB1 hqB2
              exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem (by omega) (by omega) (by omega)
        · have hz_le : p3 zB ≤ p3 m2 := by omega
          have hp1_11_ge : p1 zB ≥ p1 m1 := by
            apply Classical.byContradiction; intro hlt
            have h1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) ≥ 1 * (p3 m2 - p3 m1) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            rw [Int.one_mul] at h1
            rw [ha1, Int.mul_one] at hqB1
            clear hqA1 hqA2 hqB2; omega
          have hm1_c2_ge : m1.c2 ≥ 1 := by omega
          have hp1_12_m1 : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) (by omega) (by omega)
          clear hqA1 hqA2 hqB1 hqB2
          exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem (by omega) (by omega) (by omega)
  · obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 zB hm1 hm2 hdp2 hdp3 hzB
    have hzB_mem : zB ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) zB hzB
    rcases hc_or_a with hc1 | ha1
    · rw [hc1, (by omega : p3 m1 - p3 zB = 0), Int.zero_mul, Int.add_zero, Int.mul_one] at hqB1
      rw [hc1, (by omega : p3 m1 - p3 y02 = 0), Int.zero_mul, Int.add_zero, Int.mul_one] at hqA2
      clear hqA1 hqB2
      exact no2Psum_elim n m1 m2 m1 m1 y02 zB hNo (by simp) (by simp) hy02_mem hzB_mem (by omega) (by omega) (by omega)
    · have hp1_12_ge : p1 zB ≥ p1 m1 := by
        apply Classical.byContradiction; intro hlt
        have h1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) ≥ 1 * (p3 m2 - p3 m1) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        rw [Int.one_mul] at h1
        rw [ha1, Int.mul_one] at hqB1; omega
      by_cases hc_ge2 : p3 m2 - p3 m1 ≥ 2
      · clear hqA1 hqA2 hqB1 hqB2
        exact no2Psum_elim n m1 m2 m1 m2 y02 zB hNo (by simp) (by simp) hy02_mem hzB_mem (by omega) (by omega) (by omega)
      · have hc1 : p3 m2 - p3 m1 = 1 := by omega
        rw [hc1, (by omega : p3 m1 - p3 y02 = 0), Int.zero_mul, Int.add_zero, Int.mul_one] at hqA2
        rw [hc1, (by omega : p3 m1 - p3 zB = 0), Int.zero_mul, Int.add_zero, Int.mul_one] at hqB1
        clear hqA1 hqB2
        exact no2Psum_elim n m1 m2 m1 m1 y02 zB hNo (by simp) (by simp) hy02_mem hzB_mem (by omega) (by omega) (by omega)

private theorem case2a_pair_22_imposs (n m1 m2 y22 zB : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hy22 : candYij n m1 m2 2 2 = some y22)
    (hqA1 : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2) > 0)
    (hqA2 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2) < 0)
    (pB : Nat × Nat) (hpB : pB = (0, 0) ∨ pB = (1, 1))
    (hzB : candYij n m1 m2 pB.1 pB.2 = some zB)
    (hqB1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p1 m1 - p1 m2) < 0)
    (hqB2 : (p2 m1 - p2 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p2 m1 - p2 m2) > 0)
    (hcross : (-((p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2))) *
              (-((p1 m1 - p1 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p1 m1 - p1 m2))) ≥
              ((p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2)) *
              ((p2 m1 - p2 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p2 m1 - p2 m2))) :
    False := by
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨hy22_box, hy22_1_lb, _, hy22_1_le3, hy22_2_lb, _, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
  have hy22_box' : y22.c1 ≤ n.c1 ∧ y22.c2 ≤ n.c2 ∧ y22.c3 ≤ n.c3 := hy22_box
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hp2_22_gt : p2 y22 ≥ p2 m1 + 1 := by
    apply Classical.byContradiction; intro hle
    have h1 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h2 : (p3 m1 - p3 y22) * (p2 m1 - p2 m2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    omega
  rcases hpB with rfl | rfl
  · obtain ⟨hzB_box0, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 zB hm1 hm2 (by omega) hzB
    have hp1_m2_pos : p1 m2 ≥ 1 := by simp only [p1] at hy00_1 ⊢; omega
    have hp2_m2_pos : p2 m2 ≥ 1 := by omega
    obtain ⟨y11, hy11⟩ := candYij_isSome_11 n m1 m2 hv hdp2 hp2_m2_pos
    obtain ⟨_, hy11_1_lb, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
    have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
    have hp3_00_gt : p3 zB ≥ p3 m2 + 1 := by
      apply Classical.byContradiction; intro hle
      have h1 : (p3 m1 - p3 zB) * (p1 m1 - p1 m2) ≥ (-(p3 m2 - p3 m1)) * (p1 m1 - p1 m2) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hdiff : p1 m1 - p1 zB = (p1 m1 - p1 m2) + 1 := by omega
      rw [hdiff, Int.add_mul, Int.one_mul] at hqB1
      rw [Int.neg_mul, Int.mul_comm (p3 m2 - p3 m1) (p1 m1 - p1 m2)] at h1
      omega
    have hp2_00_lt_m2 : p2 zB ≤ p2 m2 - 1 := by
      apply Classical.byContradiction; intro hge
      have h1 : (p2 m1 - p2 zB) * (p3 m2 - p3 m1) ≤ (p2 m1 - p2 m2) * (p3 m2 - p3 m1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : (p3 m1 - p3 zB) * (p2 m1 - p2 m2) ≤ (-(p3 m2 - p3 m1) - 1) * (p2 m1 - p2 m2) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.mul_comm (p2 m1 - p2 m2) (p3 m2 - p3 m1)] at h1
      have h3 : (-(p3 m2 - p3 m1) - 1) * (p2 m1 - p2 m2) =
          -((p3 m2 - p3 m1) * (p2 m1 - p2 m2)) - (p2 m1 - p2 m2) := by
        rw [Int.sub_mul, Int.one_mul, Int.neg_mul]
      clear hqA1 hqA2 hqB1 hcross
      omega
    have hn2_pos : n.c2 > 0 := hv.2.1
    have hm2_c2_eq : m2.c2 = n.c2 ∧ m2.c2 ≥ 1 := by omega
    have hp1_11_ge : p1 y11 ≥ p1 m2 := hy11_1_lb (p1 m2) (by omega) (by omega)
    have hp1_22_ge : p1 y22 ≥ p1 m1 := hy22_1_lb (p1 m1) (by omega) (by omega)
    clear hqA1 hqA2 hqB1 hqB2 hcross
    exact no2Psum_elim n m1 m2 m1 m2 y11 y22 hNo (by simp) (by simp) hy11_mem hy22_mem
      (by omega) (by omega) (by omega)
  · obtain ⟨hzB_box, hy11_1_lb, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 zB hm1 hm2 hdp2 hzB
    have hzB_box' : zB.c1 ≤ n.c1 ∧ zB.c2 ≤ n.c2 ∧ zB.c3 ≤ n.c3 := hzB_box
    have hzB_p1_le_p2 : p1 zB ≤ p2 zB := by simp only [p1, p2]; omega
    have hzB_mem : zB ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) zB hzB
    have hp1_22_ge : p1 y22 ≥ p1 m1 := hy22_1_lb (p1 m1) (by omega) (by omega)
    by_cases hp3_11_gt : p3 zB ≥ p3 m2 + 1
    · by_cases hp1_11_m2 : p1 zB ≥ p1 m2
      · clear hqA1 hqA2 hqB1 hqB2 hcross
        exact no2Psum_elim n m1 m2 m1 m2 zB y22 hNo (by simp) (by simp) hzB_mem hy22_mem
          (by omega) (by omega) (by omega)
      · have hm2_c2_0 : m2.c2 = 0 := by
          apply Classical.byContradiction; intro hne
          exact hp1_11_m2 (hy11_1_lb (p1 m2) (by omega) (by omega))
        by_cases hm1_c2_0 : m1.c2 = 0
        · have hp1m1 : p1 m1 = p2 m1 := by simp only [p1, p2]; omega
          have hp1m2 : p1 m2 = p2 m2 := by simp only [p1, p2]; omega
          have hp1_ge : p1 zB ≥ p2 m2 - 1 := hy11_1_lb (p2 m2 - 1) (by omega) (by omega)
          have hp1_eq : p1 zB = p2 zB := by omega
          rw [hp1m1, hp1m2, hp1_eq] at hqB1
          clear hqA1 hqA2 hcross
          omega
        · have hb_gt_a : p2 m1 - p2 m2 ≥ p1 m1 - p1 m2 + 1 := by omega
          have hc1_or : p3 m2 - p3 m1 = 1 ∨ p3 m2 - p3 m1 ≥ 2 := by omega
          rcases hc1_or with hc1 | hc_ge2
          · have hp3_far : p3 zB - p3 m1 ≥ 2 := by
              rw [hc1, Int.mul_one] at hqB1; omega
            have hmul : (p3 m1 - p3 zB) * (p2 m1 - p2 m2) ≤ (-2) * (p2 m1 - p2 m2) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            rw [hc1, (by omega : p2 m1 - p2 zB = (p2 m1 - p2 m2) + 1), Int.mul_one] at hqB2
            clear hqA1 hqA2 hqB1 hcross
            omega
          · obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
            obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
            obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
            obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
            have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
            have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
            have hp1_12 : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) (by omega) (by omega)
            by_cases hn2_c2 : m2.c3 ≥ 2
            · have hp2_02 : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) (by omega) (by omega)
              clear hqA1 hqA2 hqB1 hqB2 hcross
              exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
                (by omega) (by omega) (by omega)
            · have : p3 m2 ≤ p3 m1 := by simp only [p2, p3] at hdp2 ⊢; omega
              omega
    · have hp3_11_le : p3 zB ≤ p3 m2 := by omega
      have hm2_c3_ge2 : m2.c3 ≥ 2 := by
        have hp2_le_p3 : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
        have hc_diff : p3 m2 - p3 m1 ≤ (p2 m2 - p2 m1) + ((m2.c3 : Int) - m1.c3) := by
          simp only [p2, p3]; omega
        omega
      obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
      obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
      obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
      obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
      have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
      have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
      by_cases hp3_le_m1 : p3 zB ≤ p3 m1
      · have hc1 : p3 m2 - p3 m1 = 1 := by omega
        have hp3_eq : p3 zB = p3 m1 := by omega
        have hd3_22 : p3 m1 - p3 y22 = 1 := by omega
        have hd3_11 : p3 m1 - p3 zB = 0 := by omega
        have hqA1_eq : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2) =
            (p1 m1 - p1 y22) + (p1 m1 - p1 m2) := by rw [hc1, hd3_22, Int.mul_one, Int.one_mul]
        have hqA2_eq : -((p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2)) =
            (p2 y22 - p2 m1) - (p2 m1 - p2 m2) := by rw [hc1, hd3_22, Int.mul_one, Int.one_mul]; omega
        have hqB1_eq : -((p1 m1 - p1 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p1 m1 - p1 m2)) =
            p1 zB - p1 m1 := by rw [hc1, hd3_11, Int.mul_one, Int.zero_mul, Int.add_zero]; omega
        have hqB2_eq : (p2 m1 - p2 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p2 m1 - p2 m2) =
            p2 m1 - p2 zB := by rw [hc1, hd3_11, Int.mul_one, Int.zero_mul, Int.add_zero]
        have hqA1_pos : (p1 m1 - p1 y22) + (p1 m1 - p1 m2) ≥ 1 := by rw [← hqA1_eq]; exact hqA1
        have hmqA2_pos : (p2 y22 - p2 m1) - (p2 m1 - p2 m2) ≥ 1 := by rw [← hqA2_eq]; omega
        have hp1_11_gt : p1 zB ≥ p1 m1 + 1 := by
          have : p1 zB - p1 m1 ≥ 1 := by rw [← hqB1_eq]; omega
          omega
        have hp3_m1_ge : p3 m1 ≥ p2 m1 + 2 := by
          have hp2_le_p3 : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
          omega
        have hn2_ge : n.c2 ≥ m1.c2 + 2 := by
          apply Classical.byContradiction; intro hn2_le
          have hy22_c2 : p2 y22 - p1 y22 ≤ (n.c2 : Int) := by simp only [p1, p2]; omega
          have hm1_c2_diff : (m1.c2 : Int) = p2 m1 - p1 m1 := by omega
          have hm2_c2_diff : (m2.c2 : Int) = p2 m2 - p1 m2 := by omega
          have hm2_c2_le : (m2.c2 : Int) ≤ n.c2 := by omega
          have hsum_le2 : ((p1 m1 - p1 y22) + (p1 m1 - p1 m2)) + ((p2 y22 - p2 m1) - (p2 m1 - p2 m2)) ≤ 2 := by
            omega
          have h1_eq : (p1 m1 - p1 y22) + (p1 m1 - p1 m2) = 1 := by omega
          have h2_eq : (p2 y22 - p2 m1) - (p2 m1 - p2 m2) = 1 := by omega
          have hm2_c2_eq : (m2.c2 : Int) = m1.c2 + 1 := by omega
          have hdiff_ab : p1 m1 - p1 m2 = (p2 m1 - p2 m2) + 1 := by omega
          rw [hqA1_eq, hqA2_eq, hqB1_eq, hqB2_eq, h1_eq, h2_eq, Int.one_mul, Int.one_mul] at hcross
          have hp1_11_ge_a : p1 zB ≥ p1 m1 + (p1 m1 - p1 m2) := by omega
          have hp1_22_ge_a : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2) := hy22_1_lb _ (by omega) (by omega)
          omega
        have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := hy02_2_lb (p2 m1 + 1) (by omega) (by omega)
        have hp1_12_gt : p1 y12 ≥ p1 m1 + 1 := hy12_1_lb (p1 m1 + 1) (by omega) (by omega)
        clear hqA1 hqA2 hqB1 hqB2 hcross
        exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
          (by omega) (by omega) (by omega)
      · have hp3_gt_m1 : p3 zB ≥ p3 m1 + 1 := by omega
        by_cases hm2_c2_n2 : m2.c2 = n.c2
        · have hm1_c2_lt : m1.c2 < n.c2 := by
            rcases hv.2.2.2.2.2.2.2.1 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
          have hp2_02 : p2 y02 ≥ p2 m2 := hy02_2_lb (p2 m2) (by omega) (by omega)
          have hp1_11 : p1 zB ≥ p1 m2 + 1 := by
            by_cases h11_m1 : p1 zB ≥ p1 m2 + 1
            · exact h11_m1
            · exfalso
              have h1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) ≥ (p1 m1 - p1 m2) * (p3 m2 - p3 m1) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              have h2 : (p3 m1 - p3 zB) * (p1 m1 - p1 m2) ≥ (-(p3 m2 - p3 m1)) * (p1 m1 - p1 m2) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              rw [Int.neg_mul, Int.mul_comm (p3 m2 - p3 m1) (p1 m1 - p1 m2)] at h2
              clear hqA1 hqA2 hqB2 hcross
              omega
          by_cases hb0 : p2 m1 - p2 m2 = 0
          · by_cases hm1_c2_0 : m1.c2 = 0
            · have hm2_c2_ge2 : m2.c2 ≥ 2 := by
                apply Classical.byContradiction; intro hle
                have ha1 : p1 m1 - p1 m2 = 1 := by omega
                have hd1 : p1 m1 - p1 zB = 1 := by omega
                rw [ha1, hd1, Int.one_mul, Int.mul_one] at hqB1
                clear hqA1 hqA2 hqB2 hcross
                omega
              have hp2_02_gt : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) (by omega) (by omega)
              clear hqA1 hqA2 hqB1 hqB2 hcross
              exact no2Psum_elim n m1 m2 m1 m2 zB y02 hNo (by simp) (by simp) hzB_mem hy02_mem
                (by omega) (by omega) (by omega)
            · have hp1_11_m1 : p1 zB ≥ p1 m1 := hy11_1_lb (p1 m1) (by omega) (by omega)
              clear hqA1 hqA2 hqB1 hqB2 hcross
              exact no2Psum_elim n m1 m2 m1 m1 zB y22 hNo (by simp) (by simp) hzB_mem hy22_mem
                (by omega) (by omega) (by omega)
          · have hm2_c2_ge1 : m2.c2 ≥ 1 := by omega
            by_cases ha1 : p1 m1 - p1 m2 = 1
            · have hle0 : (m1.c1 : Int) + m1.c2 ≤ m2.c1 + m2.c2 := by omega
              exfalso; exact hb0 (by omega)
            · by_cases hc_ge2 : p3 m2 - p3 m1 ≥ 2
              · have hp2_02_m1 : p2 y02 ≥ p2 m1 := hy02_2_lb (p2 m1) (by omega) (by omega)
                have hp1_12 : p1 y12 ≥ p1 m2 + 1 := hy12_1_lb (p1 m2 + 1) (by omega) (by omega)
                clear hqA1 hqA2 hqB1 hqB2 hcross
                exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
                  (by omega) (by omega) (by omega)
              · have hc1 : p3 m2 - p3 m1 = 1 := by omega
                have hp3_11_eq : p3 zB = p3 m2 := by omega
                have hp2_22 : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2) + 1 := by
                  rw [hc1, (by omega : p3 m1 - p3 y22 = 1), Int.mul_one, Int.one_mul] at hqA2
                  omega
                have hp3_m1_ge : p3 m1 ≥ p2 m1 + 2 := by
                  have : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
                  omega
                by_cases hn2_ge : n.c2 ≥ m1.c2 + 2
                · have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := hy02_2_lb (p2 m1 + 1) (by omega) (by omega)
                  clear hqA1 hqA2 hqB1 hqB2 hcross
                  exact no2Psum_elim n m1 m2 m1 m2 zB y02 hNo (by simp) (by simp) hzB_mem hy02_mem
                    (by omega) (by omega) (by omega)
                · have hy22_c2 : p2 y22 - p1 y22 ≤ (n.c2 : Int) := by simp only [p1, p2]; omega
                  clear hqA1 hqA2 hqB1 hqB2 hcross
                  have hp1_22 : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2) - 1 := by omega
                  exact no2Psum_elim n m1 m2 m1 m1 zB y22 hNo (by simp) (by simp) hzB_mem hy22_mem
                    (by omega) (by omega) (by omega)
        · have hp2_02 : p2 y02 ≥ p2 m2 + 1 := hy02_2_lb (p2 m2 + 1) (by omega) (by omega)
          by_cases hc_ge2 : p3 m2 - p3 m1 ≥ 2
          · by_cases hm1_c2_0 : m1.c2 = 0
            · by_cases ha1 : p1 m1 - p1 m2 = 1
              · have hp1_11_le : p1 zB ≤ p1 m2 := by omega
                have h1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) ≥ 1 * (p3 m2 - p3 m1) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                rw [Int.one_mul] at h1
                rw [ha1, Int.mul_one] at hqB1
                clear hqA1 hqA2 hqB2 hcross
                omega
              · have hp1_12 : p1 y12 ≥ p1 m2 + 1 := hy12_1_lb (p1 m2 + 1) (by omega) (by omega)
                clear hqA1 hqA2 hqB1 hqB2 hcross
                exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
                  (by omega) (by omega) (by omega)
            · have hp1_12 : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) (by omega) (by omega)
              clear hqA1 hqA2 hqB1 hqB2 hcross
              exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem
                (by omega) (by omega) (by omega)
          · have hc1 : p3 m2 - p3 m1 = 1 := by omega
            have hp3_11_eq : p3 zB = p3 m2 := by omega
            have hp1_11_gt_m2 : p1 zB ≥ p1 m2 + 1 := by
              rw [hc1, (by omega : p3 m1 - p3 zB = -1), Int.mul_one] at hqB1; omega
            have hp1_22_ub : p1 y22 ≤ p1 m1 + (p1 m1 - p1 m2) - 1 := by
              rw [hc1, (by omega : p3 m1 - p3 y22 = 1), Int.mul_one, Int.one_mul] at hqA1; omega
            have hp2_22_lb : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2) + 1 := by
              rw [hc1, (by omega : p3 m1 - p3 y22 = 1), Int.mul_one, Int.one_mul] at hqA2; omega
            have hy22_c2 : p2 y22 - p1 y22 ≤ (n.c2 : Int) := by simp only [p1, p2]; omega
            clear hqA1 hqA2 hqB1 hqB2 hcross
            have hn2_ge : n.c2 ≥ m1.c2 + 2 := by omega
            have hp3_m1_ge : p3 m1 ≥ p2 m1 + 2 := by
              have : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
              omega
            have hp2_02_m1 : p2 y02 ≥ p2 m1 + 1 := hy02_2_lb (p2 m1 + 1) (by omega) (by omega)
            exact no2Psum_elim n m1 m2 m1 m2 zB y02 hNo (by simp) (by simp) hzB_mem hy02_mem
              (by omega) (by omega) (by omega)

private theorem case2a_pairs_02_22_c1 (n m1 m2 y02 y22 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hc1 : p3 m2 - p3 m1 = 1)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hqA2 : (p2 m1 - p2 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p2 m1 - p2 m2) < 0)
    (hqB1 : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2) < 0)
    (hqB2 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2) > 0) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨_, hy02_1, hy02_2_lb, hy02_2_le1, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) (by omega) hy02
  obtain ⟨hy22_box, _, hy22_1_le1, _, _, _, hy22_2_le3, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 (by omega) hy22
  have hy22_box' : y22.c1 ≤ n.c1 ∧ y22.c2 ≤ n.c2 ∧ y22.c3 ≤ n.c3 := hy22_box
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hp2_02_gt : p2 y02 ≥ p2 m1 + 1 := by
    rw [hc1, (by omega : p3 m1 - p3 y02 = 0), Int.zero_mul, Int.add_zero, Int.mul_one] at hqA2
    clear hqB1 hqB2; omega
  have hp1_22_gt : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2) + 1 := by
    rw [hc1, (by omega : p3 m1 - p3 y22 = 1), Int.mul_one, Int.one_mul] at hqB1
    clear hqA2 hqB2; omega
  have hp2_22_lt : p2 y22 ≤ p2 m1 + (p2 m1 - p2 m2) - 1 := by
    rw [hc1, (by omega : p3 m1 - p3 y22 = 1), Int.mul_one, Int.one_mul] at hqB2
    clear hqA2 hqB1; omega
  clear hqA2 hqB1 hqB2
  obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) (by omega)
  obtain ⟨_, hy12_1_lb, hy12_1_le1, hy12_1_le2, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 (by omega) hy12
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  have hp1_12_le : p1 y12 ≤ p1 m1 := by
    apply Classical.byContradiction; intro hgt
    exact no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem (by omega) (by omega) (by omega)
  have hm1_c2_le1 : m1.c2 ≤ 1 := by
    apply Classical.byContradiction; intro hge2
    have := hy12_1_lb (p1 m1 + 1) (by omega) (by omega)
    omega
  have hp1_22_le_p2 : p1 y22 ≤ p2 y22 := by simp only [p1, p2]; omega
  have hm1_c2_1 : m1.c2 = 1 := by omega
  have hm2_c2_0 : m2.c2 = 0 := by omega
  have hp1_22_eq : p1 y22 = p1 m1 + (p1 m1 - p1 m2) + 1 := by omega
  have hp2_22_eq : p2 y22 = p2 m1 + (p2 m1 - p2 m2) - 1 := by omega
  have hn2_ge3 : n.c2 ≥ 3 := by omega
  have hp1_12_eq : p1 y12 = p1 m1 := by
    have := hy12_1_lb (p1 m1) (by omega) (by omega)
    omega
  let D := basisDiffs n m1 m2 S
  let filt := D.filter (fun d => decide (¬ (d.1 = 0 ∧ d.2.2 = 0 ∧ d.2.1 > 0)))
  rcases feas_2d_pos_nonneg_or_obs (filt.map (fun d => (d.1, d.2.2))) with
      ⟨u, v, hu, hfeas⟩ | ⟨q, hq_mem, hq1, hq2⟩ | ⟨qA, hqA_mem, qB, hqB_mem, hqA1, hqA2, hqB1, hqB2, hcross0⟩
  · refine slice_lex_u2_eps n m1 m2 S hdom u v hu ?_
    intro d hd hnot
    have hd_f : d ∈ filt := List.mem_filter.mpr ⟨hd, by simp only [decide_eq_true_eq]; exact hnot⟩
    exact hfeas (d.1, d.2.2) (List.mem_map.mpr ⟨d, hd_f, rfl⟩)
  · exfalso
    rcases List.mem_map.mp hq_mem with ⟨d, hd_f, rfl⟩
    have hd_filt := (List.mem_filter.mp hd_f).2
    simp only [decide_eq_true_eq] at hd_filt
    rcases (mem_basisDiffs n m1 m2 S d).mp (List.mem_filter.mp hd_f).1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
    dsimp only at hq1 hq2 hd_filt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, hz1, _, _⟩ := candYij_eval_00 n m1 m2 z hm1 hm2 (by omega) hz
      rcases hm with rfl | rfl <;> omega
    · obtain ⟨hz_box, _, _, _, hz2, _⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2 hz
      have : p1 z ≤ p2 z := by simp only [p1, p2]; omega
      rcases hm with rfl | rfl <;> omega
    · rw [hy22] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl <;> omega
    · rw [hy02] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl <;> omega
    · rw [hy12] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl
      · apply hd_filt; refine ⟨by omega, by omega, by omega⟩
      · omega
  · exfalso
    rcases List.mem_map.mp hqB_mem with ⟨dB, hdB_f, rfl⟩
    rcases (mem_basisDiffs n m1 m2 S dB).mp (List.mem_filter.mp hdB_f).1 with ⟨mB, hmB, pB, hpB, zB, hzB, rfl⟩
    dsimp only at hqB1 hqB2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmB
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpB
    have hp3_zB : p3 zB ≥ p3 m1 + 1 := by clear hcross0 qA hqA_mem hqA1 hqA2; rcases hmB with rfl | rfl <;> omega
    have hp1_m2_ge1 : p1 m2 ≥ 1 := by
      rcases hpB with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨hzB_box, hzB1, _, _⟩ := candYij_eval_00 n m1 m2 zB hm1 hm2 (by omega) hzB
        have : (0 : Int) ≤ p1 zB := by simp only [p1]; omega
        omega
      · obtain ⟨hzB_box, _, _, _, hzB2, _⟩ := candYij_eval_11 n m1 m2 zB hm1 hm2 hdp2 hzB
        have : (0 : Int) ≤ p2 zB := by simp only [p2]; omega
        omega
      · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl; omega
      · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl; omega
      · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl; omega
    obtain ⟨y00, hy00⟩ := candYij_isSome_00 n m1 m2 hv (by omega) hp1_m2_ge1
    obtain ⟨_, hy00_1, hy00_2, hy00_3⟩ := candYij_eval_00 n m1 m2 y00 hm1 hm2 (by omega) hy00
    have hy00_mem : y00 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 0 (by simp) (by simp) y00 hy00
    have hp3_00_gt : p3 y00 ≥ p3 m1 + 1 := by
      rcases hpB with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨_, hzB1, hzB2, hzB3⟩ := candYij_eval_00 n m1 m2 zB hm1 hm2 (by omega) hzB; omega
      · obtain ⟨_, _, _, _, hzB2, hzB3⟩ := candYij_eval_11 n m1 m2 zB hm1 hm2 hdp2 hzB; omega
      · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl; omega
      · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl; omega
      · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl; omega
    exact no2Psum_elim n m1 m2 m1 m1 y00 y22 hNo (by simp) (by simp) hy00_mem hy22_mem
      (by omega) (by omega) (by omega)

private theorem case2a_pairs_02_22 (n m1 m2 y02 y22 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy02 : candYij n m1 m2 0 2 = some y02) (hy22 : candYij n m1 m2 2 2 = some y22)
    (hqA1 : (p1 m1 - p1 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p1 m1 - p1 m2) > 0)
    (hqA2 : (p2 m1 - p2 y02) * (p3 m2 - p3 m1) + (p3 m1 - p3 y02) * (p2 m1 - p2 m2) < 0)
    (hqB1 : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2) < 0)
    (hqB2 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2) > 0) :
    Weighted n m1 m2 := by
  by_cases hc1 : p3 m2 - p3 m1 = 1
  · exact case2a_pairs_02_22_c1 n m1 m2 y02 y22 hv hNo hdp1 hdp2 hc1 hdom hy02 hy22 hqA2 hqB1 hqB2
  · exfalso
    have hm1 : InBox n m1 := hv.2.2.2.1
    have hm2 : InBox n m2 := hv.2.2.2.2.1
    have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
    have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
    obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
    obtain ⟨_, _, _, _, _, _, _, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
    have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
    have ha1 : p1 m1 - p1 m2 = 1 := by
      apply Classical.byContradiction; intro hnot
      have hmul : (p3 m2 - p3 m1 - 1) * (p1 m1 - p1 m2) ≥ (p3 m2 - p3 m1 - 1) * 2 :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hdiff1 : p1 m1 - p1 y02 = 1 := by omega
      have hdiff3 : p3 m1 - p3 y02 = -(p3 m2 - p3 m1 - 1) := by omega
      rw [hdiff1, hdiff3, Int.one_mul, Int.neg_mul] at hqA1
      clear hqA2 hqB1 hqB2; omega
    have hp2_02_gt : p2 y02 ≥ p2 m2 + 1 := by
      apply Classical.byContradiction; intro hle
      have h1 : (p2 m1 - p2 y02) * (p3 m2 - p3 m1) ≥ (p2 m1 - p2 m2) * (p3 m2 - p3 m1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : (p3 m1 - p3 y02) * (p2 m1 - p2 m2) ≥ (-(p3 m2 - p3 m1 - 1)) * (p2 m1 - p2 m2) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.mul_comm (p2 m1 - p2 m2) (p3 m2 - p3 m1)] at h1
      rw [Int.neg_mul] at h2
      have h3 : (p3 m2 - p3 m1 - 1) * (p2 m1 - p2 m2) =
          (p3 m2 - p3 m1) * (p2 m1 - p2 m2) - (p2 m1 - p2 m2) := by rw [Int.sub_mul, Int.one_mul]
      clear hqA1 hqB1 hqB2; omega
    have hm1_c2_ge1 : m1.c2 ≥ 1 := by
      apply Classical.byContradiction; intro h0
      have hb_le1 : p2 m1 - p2 m2 ≤ 1 := by omega
      have hp1_22_gt : p1 y22 ≥ p1 m1 + 1 := by
        apply Classical.byContradiction; intro hle
        have : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
        rw [ha1, (by omega : p3 m1 - p3 y22 = 1), Int.mul_one] at hqB1
        clear hqA1 hqA2 hqB2; omega
      have hp2_22_gt : p2 y22 ≥ p2 m1 + 1 := by simp only [p1, p2] at hp1_22_gt ⊢; omega
      have hnonpos : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) ≤ (-1) * (p3 m2 - p3 m1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.neg_mul, Int.one_mul] at hnonpos
      rw [(by omega : p3 m1 - p3 y22 = 1), Int.one_mul] at hqB2
      clear hqA1 hqA2 hqB1; omega
    obtain ⟨y12, hy12⟩ := candYij_isSome_12 n m1 m2 hv (by omega) hdp3
    obtain ⟨_, hy12_1_lb, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
    have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
    have hm1_box : m1.c1 ≤ n.c1 := hm1.1
    have hp1_12_ge : p1 y12 ≥ p1 m1 := hy12_1_lb (p1 m1) (by omega) (by omega)
    clear hqA1 hqA2 hqB1 hqB2
    exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem (by omega) (by omega) (by omega)

private theorem case2a_pairs_22_12_c1 (n m1 m2 y22 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hc1 : p3 m2 - p3 m1 = 1)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy12 : candYij n m1 m2 1 2 = some y12)
    (hqA1 : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2) > 0)
    (hqA2 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2) < 0)
    (hqB1 : (p1 m1 - p1 y12) * (p3 m2 - p3 m1) + (p3 m1 - p3 y12) * (p1 m1 - p1 m2) < 0) :
    Weighted n m1 m2 := by
  let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
  have hm1 : InBox n m1 := hv.2.2.2.1
  have hm2 : InBox n m2 := hv.2.2.2.2.1
  have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
  have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
  have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
  have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
  obtain ⟨hy22_box, _, _, _, _, _, _, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 (by omega) hy22
  obtain ⟨hy12_box, _, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 (by omega) hy12
  have hy22_box' : y22.c1 ≤ n.c1 ∧ y22.c2 ≤ n.c2 ∧ y22.c3 ≤ n.c3 := hy22_box
  have hy12_box' : y12.c1 ≤ n.c1 ∧ y12.c2 ≤ n.c2 ∧ y12.c3 ≤ n.c3 := hy12_box
  have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
  have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
  have hp1_12_gt : p1 y12 ≥ p1 m1 + 1 := by
    rw [hc1, (by omega : p3 m1 - p3 y12 = 0), Int.zero_mul, Int.add_zero, Int.mul_one] at hqB1
    clear hqA1 hqA2; omega
  have hp1_22_ub : p1 y22 ≤ p1 m1 + (p1 m1 - p1 m2) - 1 := by
    rw [hc1, (by omega : p3 m1 - p3 y22 = 1), Int.mul_one, Int.one_mul] at hqA1
    clear hqA2 hqB1; omega
  have hp2_22_lb : p2 y22 ≥ p2 m1 + (p2 m1 - p2 m2) + 1 := by
    rw [hc1, (by omega : p3 m1 - p3 y22 = 1), Int.mul_one, Int.one_mul] at hqA2
    clear hqA1 hqB1; omega
  clear hqA1 hqA2 hqB1
  have hp3_m1_ge : p3 m1 ≥ p2 m1 + 2 := by
    have : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
    omega
  obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) (by omega)
  obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) (by omega) hy02
  have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
  have hno_02 : p2 y02 ≥ p2 m1 + 1 → False := fun h =>
    no2Psum_elim n m1 m2 m1 m1 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem (by omega) (by omega) (by omega)
  have hy22_c2 : p2 y22 - p1 y22 ≤ (n.c2 : Int) := by simp only [p1, p2]; omega
  let D := basisDiffs n m1 m2 S
  let filt := D.filter (fun d => decide (¬ (d.2.1 = 0 ∧ d.2.2 = 0 ∧ d.1 > 0)))
  rcases feas_2d_pos_nonneg_or_obs (filt.map (fun d => (d.2.1, d.2.2))) with
      ⟨u, v, hu, hfeas⟩ | ⟨q, hq_mem, hq1, hq2⟩ | ⟨qA, hqA_mem, qB, hqB_mem, hqA1, hqA2, hqB1, hqB2, hcross0⟩
  · refine slice_lex_u1_eps n m1 m2 S hdom u v hu ?_
    intro d hd hnot
    have hd_f : d ∈ filt := List.mem_filter.mpr ⟨hd, by simp only [decide_eq_true_eq]; exact hnot⟩
    exact hfeas (d.2.1, d.2.2) (List.mem_map.mpr ⟨d, hd_f, rfl⟩)
  · exfalso
    rcases List.mem_map.mp hq_mem with ⟨d, hd_f, rfl⟩
    have hd_filt := (List.mem_filter.mp hd_f).2
    simp only [decide_eq_true_eq] at hd_filt
    rcases (mem_basisDiffs n m1 m2 S d).mp (List.mem_filter.mp hd_f).1 with ⟨m, hm, p, hpS, z, hz, rfl⟩
    dsimp only at hq1 hq2 hd_filt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨_, hz1, hz2, _⟩ := candYij_eval_00 n m1 m2 z hm1 hm2 (by omega) hz
      have hn2_ge : n.c2 ≥ m2.c2 + 1 := by rcases hm with rfl | rfl <;> omega
      have hn2_ge_m1 : n.c2 ≥ m1.c2 + 2 := by omega
      exact hno_02 (hy02_2_lb (p2 m1 + 1) (by omega) (by omega))
    · obtain ⟨_, _, _, _, hz2, _⟩ := candYij_eval_11 n m1 m2 z hm1 hm2 hdp2 hz
      rcases hm with rfl | rfl <;> omega
    · rw [hy22] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl <;> omega
    · rw [hy02] at hz; rcases Option.some.inj hz with rfl
      rcases hm with hm_eq | hm_eq
      · rw [hm_eq] at hq1 hq2 hd_filt
        by_cases hgt : p2 y02 ≥ p2 m1 + 1
        · exact hno_02 hgt
        · apply hd_filt; refine ⟨by omega, by omega, by omega⟩
      · rw [hm_eq] at hq1 hq2; omega
    · rw [hy12] at hz; rcases Option.some.inj hz with rfl
      rcases hm with rfl | rfl <;> omega
  · exfalso
    rcases List.mem_map.mp hqB_mem with ⟨dB, hdB_f, rfl⟩
    rcases (mem_basisDiffs n m1 m2 S dB).mp (List.mem_filter.mp hdB_f).1 with ⟨mB, hmB, pB, hpB, zB, hzB, rfl⟩
    dsimp only at hqB1 hqB2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmB
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpB
    have hp3_zB : p3 zB ≥ p3 m1 + 1 := by clear hcross0 qA hqA_mem hqA1 hqA2; rcases hmB with rfl | rfl <;> omega
    by_cases hgt02 : p2 y02 ≥ p2 m1 + 1
    · exact hno_02 hgt02
    · have hn2_le : n.c2 ≤ m1.c2 + 1 := by
        apply Classical.byContradiction; intro hgt
        exact hgt02 (hy02_2_lb (p2 m1 + 1) (by omega) (by omega))
      have hm2_c2_eq : m2.c2 = n.c2 ∧ n.c2 = m1.c2 + 1 := by omega
      have hp1_22_lb : p1 y22 ≥ p1 m1 + (p1 m1 - p1 m2) - 1 := by omega
      have hp1_12_le_p2 : p1 y12 ≤ p2 y12 := by simp only [p1, p2]; omega
      have hm1_c2_ge1 : m1.c2 ≥ 1 := by omega
      have hp2_m2_pos : p2 m2 ≥ 1 := by omega
      obtain ⟨y11, hy11⟩ := candYij_isSome_11 n m1 m2 hv hdp2 hp2_m2_pos
      obtain ⟨_, hy11_1_lb, _, _, hy11_2, hy11_3⟩ := candYij_eval_11 n m1 m2 y11 hm1 hm2 hdp2 hy11
      have hy11_mem : y11 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 1 (by simp) (by simp) y11 hy11
      have hp3_11_gt : p3 y11 ≥ p3 m1 + 1 := by
        rcases hpB with rfl | rfl | rfl | rfl | rfl
        · obtain ⟨_, _, hzB2, hzB3⟩ := candYij_eval_00 n m1 m2 zB hm1 hm2 (by omega) hzB; omega
        · rw [hy11] at hzB; rcases Option.some.inj hzB with rfl; exact hp3_zB
        · rw [hy22] at hzB; rcases Option.some.inj hzB with rfl; omega
        · rw [hy02] at hzB; rcases Option.some.inj hzB with rfl; omega
        · rw [hy12] at hzB; rcases Option.some.inj hzB with rfl; omega
      have hp1_11_gt : p1 y11 ≥ p1 m2 + 1 := hy11_1_lb (p1 m2 + 1) (by omega) (by omega)
      exact no2Psum_elim n m1 m2 m1 m1 y11 y22 hNo (by simp) (by simp) hy11_mem hy22_mem
        (by omega) (by omega) (by omega)

private theorem case2a_pairs_22_12 (n m1 m2 y22 y12 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (hy22 : candYij n m1 m2 2 2 = some y22) (hy12 : candYij n m1 m2 1 2 = some y12)
    (hqA1 : (p1 m1 - p1 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p1 m1 - p1 m2) > 0)
    (hqA2 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) + (p3 m1 - p3 y22) * (p2 m1 - p2 m2) < 0)
    (hqB1 : (p1 m1 - p1 y12) * (p3 m2 - p3 m1) + (p3 m1 - p3 y12) * (p1 m1 - p1 m2) < 0)
    (hqB2 : (p2 m1 - p2 y12) * (p3 m2 - p3 m1) + (p3 m1 - p3 y12) * (p2 m1 - p2 m2) > 0) :
    Weighted n m1 m2 := by
  have hc1 : p3 m2 - p3 m1 = 1 := by
    apply Classical.byContradiction; intro hc_ne
    have hm1 : InBox n m1 := hv.2.2.2.1
    have hm2 : InBox n m2 := hv.2.2.2.2.1
    have hm1_box : m1.c1 ≤ n.c1 ∧ m1.c2 ≤ n.c2 ∧ m1.c3 ≤ n.c3 := hm1
    have hm2_box : m2.c1 ≤ n.c1 ∧ m2.c2 ≤ n.c2 ∧ m2.c3 ≤ n.c3 := hm2
    have hp_m1 : p1 m1 = (m1.c1 : Int) ∧ p2 m1 = (m1.c1 : Int) + m1.c2 ∧ p3 m1 = (m1.c1 : Int) + m1.c2 + m1.c3 := ⟨rfl, rfl, rfl⟩
    have hp_m2 : p1 m2 = (m2.c1 : Int) ∧ p2 m2 = (m2.c1 : Int) + m2.c2 ∧ p3 m2 = (m2.c1 : Int) + m2.c2 + m2.c3 := ⟨rfl, rfl, rfl⟩
    obtain ⟨hy22_box, _, _, _, _, _, _, hy22_3⟩ := candYij_eval_22 n m1 m2 y22 hm1 hdp3 hy22
    obtain ⟨_, _, _, _, hy12_2, hy12_3⟩ := candYij_eval_12 n m1 m2 y12 hm1 hm2 hdp2 hdp3 hy12
    have hy22_mem : y22 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 2 2 (by simp) (by simp) y22 hy22
    have hy12_mem : y12 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 1 2 (by simp) (by simp) y12 hy12
    have hb_le1 : p2 m1 - p2 m2 ≤ 1 := by
      apply Classical.byContradiction; intro hb2
      have hmul : (p3 m2 - p3 m1 - 1) * (p2 m1 - p2 m2) ≥ (p3 m2 - p3 m1 - 1) * 2 :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hdiff2 : p2 m1 - p2 y12 = 1 := by omega
      have hdiff3 : p3 m1 - p3 y12 = -(p3 m2 - p3 m1 - 1) := by omega
      rw [hdiff2, hdiff3, Int.one_mul, Int.neg_mul] at hqB2
      clear hqA1 hqA2 hqB1; omega
    have hp2_22_gt : p2 y22 ≥ p2 m1 + 1 := by
      apply Classical.byContradiction; intro hle
      have h1 : (p2 m1 - p2 y22) * (p3 m2 - p3 m1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      have h2 : (p3 m1 - p3 y22) * (p2 m1 - p2 m2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
      clear hqA1 hqB1 hqB2; omega
    have hp1_12_gt : p1 y12 ≥ p1 m2 + 1 := by
      apply Classical.byContradiction; intro hle
      have h1 : (p1 m1 - p1 y12) * (p3 m2 - p3 m1) ≥ (p1 m1 - p1 m2) * (p3 m2 - p3 m1) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : (p3 m1 - p3 y12) * (p1 m1 - p1 m2) ≥ (-(p3 m2 - p3 m1 - 1)) * (p1 m1 - p1 m2) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [Int.mul_comm (p1 m1 - p1 m2) (p3 m2 - p3 m1)] at h1
      rw [Int.neg_mul] at h2
      have h3 : (p3 m2 - p3 m1 - 1) * (p1 m1 - p1 m2) =
          (p3 m2 - p3 m1) * (p1 m1 - p1 m2) - (p1 m1 - p1 m2) := by rw [Int.sub_mul, Int.one_mul]
      clear hqA1 hqA2 hqB2; omega
    clear hqA1 hqA2 hqB1 hqB2
    obtain ⟨y02, hy02⟩ := candYij_isSome_02 n m1 m2 hv (by omega) hdp3
    obtain ⟨_, hy02_1, hy02_2_lb, _, _, hy02_3⟩ := candYij_eval_02 n m1 m2 y02 hm1 hm2 (by omega) hdp3 hy02
    have hy02_mem : y02 ∈ candYmax n m1 m2 := candYij_mem_candYmax n m1 m2 0 2 (by simp) (by simp) y02 hy02
    by_cases hp2_02 : p2 y02 ≥ p2 m2 + 1
    · exact no2Psum_elim n m1 m2 m1 m2 y02 y12 hNo (by simp) (by simp) hy02_mem hy12_mem (by omega) (by omega) (by omega)
    · have hp3_m1_ge : p3 m1 ≥ p2 m1 + 2 := by
        have : p2 y22 ≤ p3 y22 := by simp only [p2, p3]; omega
        omega
      have hn2_le : n.c2 ≤ m2.c2 - (p1 m1 - p1 m2) + 1 := by
        apply Classical.byContradiction; intro hgt
        exact hp2_02 (hy02_2_lb (p2 m2 + 1) (by omega) (by omega))
      have hm2_c2_n2 : m2.c2 = n.c2 := by omega
      have ha1 : p1 m1 - p1 m2 = 1 := by omega
      have hm1_c2_lt : m1.c2 < n.c2 := by
        rcases hv.2.2.2.2.2.2.2.1 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
      have hm1_c2_eq : m1.c2 + 1 = n.c2 := by omega
      have hy22_c2 : p2 y22 - p1 y22 ≤ (n.c2 : Int) := by
        have : y22.c2 ≤ n.c2 := hy22_box.2.1
        simp only [p1, p2]; omega
      have hp1_22_ge : p1 y22 ≥ p1 m1 := by omega
      exact no2Psum_elim n m1 m2 m1 m1 y22 y12 hNo (by simp) (by simp) hy22_mem hy12_mem (by omega) (by omega) (by omega)
  exact case2a_pairs_22_12_c1 n m1 m2 y22 y12 hv hNo hdp1 hdp2 hc1 hdom hy22 hy12 hqA1 hqA2 hqB1

private theorem case2a_pairs (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2) (hNo : No2PsumObs n m1 m2)
    (hdp1 : p1 m2 < p1 m1) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2)
    (hdom : ∀ i ∈ [0, 1, 2], ∀ j ∈ [0, 1, 2], ∃ p ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)],
      (candBound n m1 m2 i j).1 ≤ (candBound n m1 m2 p.1 p.2).1 ∧
      (candBound n m1 m2 i j).2.1 ≤ (candBound n m1 m2 p.1 p.2).2.1 ∧
      (candBound n m1 m2 i j).2.2 ≤ (candBound n m1 m2 p.1 p.2).2.2)
    (pA pB : Nat × Nat)
    (hpA : pA ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)])
    (hpB : pB ∈ [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)])
    (zA zB : Vec3) (hzA : candYij n m1 m2 pA.1 pA.2 = some zA) (hzB : candYij n m1 m2 pB.1 pB.2 = some zB)
    (hqA1 : (p1 m1 - p1 zA) * (p3 m2 - p3 m1) + (p3 m1 - p3 zA) * (p1 m1 - p1 m2) > 0)
    (hqA2 : (p2 m1 - p2 zA) * (p3 m2 - p3 m1) + (p3 m1 - p3 zA) * (p2 m1 - p2 m2) < 0)
    (hqB1 : (p1 m1 - p1 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p1 m1 - p1 m2) < 0)
    (hqB2 : (p2 m1 - p2 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p2 m1 - p2 m2) > 0)
    (hcross : (-((p2 m1 - p2 zA) * (p3 m2 - p3 m1) + (p3 m1 - p3 zA) * (p2 m1 - p2 m2))) *
              (-((p1 m1 - p1 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p1 m1 - p1 m2))) ≥
              ((p1 m1 - p1 zA) * (p3 m2 - p3 m1) + (p3 m1 - p3 zA) * (p1 m1 - p1 m2)) *
              ((p2 m1 - p2 zB) * (p3 m2 - p3 m1) + (p3 m1 - p3 zB) * (p2 m1 - p2 m2))) :
    Weighted n m1 m2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpA hpB
  rcases hpA with rfl | rfl | rfl | rfl | rfl
  · rcases hpB with rfl | rfl | rfl | rfl | rfl
    · rw [hzA] at hzB; cases hzB; exfalso; omega
    · exact False.elim (case2a_pair_00_imposs n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hzA hqA1 hqA2 (1, 1) (Or.inl rfl) hzB hqB1 hqB2)
    · exact False.elim (case2a_pair_00_imposs n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hzA hqA1 hqA2 (2, 2) (Or.inr (Or.inl rfl)) hzB hqB1 hqB2)
    · exact False.elim (case2a_pB_02_false n m1 m2 zB hv hNo hdp1 hdp2 hdp3 hzB (by omega))
    · exact False.elim (case2a_pair_00_imposs n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hzA hqA1 hqA2 (1, 2) (Or.inr (Or.inr rfl)) hzB hqB1 hqB2)
  · exact False.elim (case2a_single_11_false n m1 m2 zA hv hNo hdp1 hdp2 hdp3 hzA (by omega))
  · rcases hpB with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (case2a_pair_22_imposs n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hzA hqA1 hqA2 (0, 0) (Or.inl rfl) hzB hqB1 hqB2 hcross)
    · exact False.elim (case2a_pair_22_imposs n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hzA hqA1 hqA2 (1, 1) (Or.inr rfl) hzB hqB1 hqB2 hcross)
    · rw [hzA] at hzB; cases hzB; exfalso; omega
    · exact False.elim (case2a_pB_02_false n m1 m2 zB hv hNo hdp1 hdp2 hdp3 hzB (by omega))
    · exact case2a_pairs_22_12 n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hdom hzA hzB hqA1 hqA2 hqB1 hqB2
  · rcases hpB with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (case2a_pair_02_imposs n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hzA hqA1 hqA2 (0, 0) (Or.inl rfl) hzB hqB1 hqB2)
    · exact False.elim (case2a_pair_02_imposs n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hzA hqA1 hqA2 (1, 1) (Or.inr (Or.inl rfl)) hzB hqB1 hqB2)
    · exact case2a_pairs_02_22 n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hdom hzA hzB hqA1 hqA2 hqB1 hqB2
    · rw [hzA] at hzB; cases hzB; exfalso; omega
    · exact False.elim (case2a_pair_02_imposs n m1 m2 zA zB hv hNo hdp1 hdp2 hdp3 hzA hqA1 hqA2 (1, 2) (Or.inr (Or.inr rfl)) hzB hqB1 hqB2)
  · exact False.elim (case2a_pA_12_false n m1 m2 zA hv hNo hdp1 hdp2 hdp3 hzA (by omega))

private theorem case2a_classification (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (hNo : No2PsumObs n m1 m2) (hdp2 : p2 m2 ≤ p2 m1) (hdp3 : p3 m1 < p3 m2) :
    Weighted n m1 m2 ∨ InFamily1 n m1 m2 ∨ InFamily2 n m1 m2 := by
  by_cases hp1_eq : p1 m1 = p1 m2
  · have hdp2_lt : p2 m2 < p2 m1 := by
      have hp12 : p1N m1 > p1N m2 ∨ (p1N m1 = p1N m2 ∧ p2N m1 > p2N m2) := hv.2.2.2.2.2.2.2.2.2
      simp only [p1, p2, p1N, p2N] at hp1_eq hdp2 hp12 ⊢; omega
    exact Or.inl (case2a_branchA n m1 m2 hv hNo hp1_eq hdp2_lt hdp3)
  · have hdp1 : p1 m2 < p1 m1 := by
      have : p1N m1 ≥ p1N m2 := by
        rcases hv.2.2.2.2.2.2.2.2.2 with h | ⟨h, _⟩
        · exact Nat.le_of_lt h
        · exact Nat.le_of_eq h.symm
      simp only [p1, p1N] at hp1_eq this ⊢; omega
    let S : List (Nat × Nat) := [(0, 0), (1, 1), (2, 2), (0, 2), (1, 2)]
    have hdom := basis_case2a_dom n m1 m2 hv hdp2
    let D := basisDiffs n m1 m2 S
    let L := D.map (fun d => (d.1 * (p3 m2 - p3 m1) + d.2.2 * (p1 m1 - p1 m2),
                              d.2.1 * (p3 m2 - p3 m1) + d.2.2 * (p2 m1 - p2 m2)))
    have hD_m1 : ∀ d ∈ D, ∃ p ∈ S, ∃ z, candYij n m1 m2 p.1 p.2 = some z ∧
        (d.1 * (p3 m2 - p3 m1) + d.2.2 * (p1 m1 - p1 m2) =
          (p1 m1 - p1 z) * (p3 m2 - p3 m1) + (p3 m1 - p3 z) * (p1 m1 - p1 m2)) ∧
        (d.2.1 * (p3 m2 - p3 m1) + d.2.2 * (p2 m1 - p2 m2) =
          (p2 m1 - p2 z) * (p3 m2 - p3 m1) + (p3 m1 - p3 z) * (p2 m1 - p2 m2)) := by
      intro d hd
      rcases (mem_basisDiffs n m1 m2 S d).mp hd with ⟨m, hm, p, hpS, z, hz, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm_eq | hm_eq
      · rw [hm_eq]; exact ⟨p, hpS, z, hz, rfl, rfl⟩
      · rw [hm_eq]; have heq := case2a_m2_q_eq m1 m2 z
        exact ⟨p, hpS, z, hz, heq.1, heq.2⟩
    rcases feas_2d_pos_or_obs L with ⟨u, v, hu, hv_pos, hfeas⟩ | ⟨q, hq_mem, hq1, hq2⟩ |
        ⟨qA, hqA_mem, qB, hqB_mem, hqA1, hqA2, hqB1, hqB2, hcross⟩
    · refine Or.inl (slice_plane_m12 n m1 m2 S hdom hdp1 hdp2 hdp3 u v hu hv_pos ?_)
      intro d hd
      exact hfeas _ (List.mem_map.mpr ⟨d, hd, rfl⟩)
    · rcases List.mem_map.mp hq_mem with ⟨d, hd, rfl⟩
      rcases hD_m1 d hd with ⟨p, hpS, z, hz, hq1_eq, hq2_eq⟩
      rw [hq1_eq] at hq1; rw [hq2_eq] at hq2
      simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (case2a_single_00 n m1 m2 z hv hNo hdp1 hdp2 hdp3 hdom hz hq1 hq2)
      · exact False.elim (case2a_single_11_false n m1 m2 z hv hNo hdp1 hdp2 hdp3 hz hq2)
      · exact case2a_single_22 n m1 m2 z hv hNo hdp1 hdp2 hdp3 hdom hz hq1 hq2
      · exact False.elim (case2a_single_02_false n m1 m2 z hv hNo hdp1 hdp2 hdp3 hz hq1 hq2)
      · exact False.elim (case2a_single_12_false n m1 m2 z hv hNo hdp1 hdp2 hdp3 hz hq1 hq2)
    · rcases List.mem_map.mp hqA_mem with ⟨dA, hdA, rfl⟩
      rcases List.mem_map.mp hqB_mem with ⟨dB, hdB, rfl⟩
      rcases hD_m1 dA hdA with ⟨pA, hpAS, zA, hzA, hA1, hA2⟩
      rcases hD_m1 dB hdB with ⟨pB, hpBS, zB, hzB, hB1, hB2⟩
      rw [hA1] at hqA1 hcross; rw [hA2] at hqA2 hcross
      rw [hB1] at hqB1 hcross; rw [hB2] at hqB2 hcross
      exact Or.inl (case2a_pairs n m1 m2 hv hNo hdp1 hdp2 hdp3 hdom pA pB hpAS hpBS zA zB hzA hzB
        hqA1 hqA2 hqB1 hqB2 hcross)

/-! ## Sub-block 6E: Global 2-TR Classification & Conjecture 8.4 (Ct3r2) -/

theorem playerTradeRobust_mono (n m1 m2 : Vec3) {k k' : Nat} (hle : k ≤ k')
    (h : PlayerTradeRobust n m1 m2 k') : PlayerTradeRobust n m1 m2 k :=
  fun xs ys hpos hk hlen hxs hys hsum => h xs ys hpos (Nat.le_trans hk hle) hlen hxs hys hsum

theorem classification_2TR (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2)
    (h2 : PlayerTradeRobust n m1 m2 2) :
    Weighted n m1 m2 ∨ InFamily1 n m1 m2 ∨ InFamily2 n m1 m2 := by
  have hNo : No2PsumObs n m1 m2 :=
    (vectorTradeRobust2_iff_no2PsumObs n m1 m2 hv.2.2.2.1 hv.2.2.2.2.1).mp
      ((playerTradeRobust_iff_vectorTradeRobust n m1 m2 ⟨hv.1, hv.2.1, hv.2.2.1⟩ 2).mp h2)
  by_cases hdp2 : p2 m2 > p2 m1
  · have htri : p3 m2 < p3 m1 ∨ p3 m2 = p3 m1 ∨ p3 m2 > p3 m1 := by omega
    rcases htri with hlt | heq | hgt
    · exact Or.inl (case2c_weighted n m1 m2 hv hNo hdp2 hlt)
    · exact Or.inl (case2b_weighted n m1 m2 hv hNo hdp2 heq)
    · exact Or.inl (case1_weighted n m1 m2 hv hNo hdp2 hgt)
  · have hdp2_le : p2 m2 ≤ p2 m1 := by omega
    have hdp3 : p3 m1 < p3 m2 := by
      have hp12 : p1N m1 > p1N m2 ∨ (p1N m1 = p1N m2 ∧ p2N m1 > p2N m2) := hv.2.2.2.2.2.2.2.2.2
      have hnot : ¬ ShiftLe m2 m1 := hv.2.2.2.2.2.2.1
      simp only [ShiftLe, p1N, p2N, p3N, p2, p3] at hnot hp12 hdp2_le ⊢
      omega
    exact case2a_classification n m1 m2 hv hNo hdp2_le hdp3

theorem conjecture_8_4_part1 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2) :
    Weighted n m1 m2 ↔ PlayerTradeRobust n m1 m2 3 := by
  constructor
  · exact weighted_implies_playerTradeRobust n m1 m2 hv 3
  · intro h3
    have h2 : PlayerTradeRobust n m1 m2 2 := playerTradeRobust_mono n m1 m2 (by omega) h3
    rcases classification_2TR n m1 m2 hv h2 with hw | hf1 | hf2
    · exact hw
    · exact absurd h3 (family1_not_3TR n m1 m2 hf1)
    · exact absurd h3 (family2_not_3TR n m1 m2 hf2)

theorem conjecture_8_4_part2 (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2) :
    (PlayerTradeRobust n m1 m2 2 ∧ ¬ PlayerTradeRobust n m1 m2 3) ↔
    (InFamily1 n m1 m2 ∨ InFamily2 n m1 m2) := by
  constructor
  · rintro ⟨h2, hn3⟩
    rcases classification_2TR n m1 m2 hv h2 with hw | hf
    · exact absurd (weighted_implies_playerTradeRobust n m1 m2 hv 3 hw) hn3
    · exact hf
  · rintro (hf1 | hf2)
    · exact ⟨family1_2TR n m1 m2 hf1, family1_not_3TR n m1 m2 hf1⟩
    · exact ⟨family2_2TR n m1 m2 hf2, family2_not_3TR n m1 m2 hf2⟩

theorem conjecture_8_4_complete (n m1 m2 : Vec3) (hv : ValidT3R2 n m1 m2) :
    (Weighted n m1 m2 ↔ PlayerTradeRobust n m1 m2 3) ∧
    ((PlayerTradeRobust n m1 m2 2 ∧ ¬ PlayerTradeRobust n m1 m2 3) ↔
      (InFamily1 n m1 m2 ∨ InFamily2 n m1 m2)) :=
  ⟨conjecture_8_4_part1 n m1 m2 hv, conjecture_8_4_part2 n m1 m2 hv⟩

#print axioms conjecture_8_4_part1
#print axioms conjecture_8_4_part2
#print axioms conjecture_8_4_complete

end ARXC30163C84
