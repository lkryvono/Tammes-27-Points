import Tammes.GenGateK
import Tammes.FaceStar
import Tammes.GenRoot
import Tammes.DegHub

/-! # Which stars are possible at one marked vertex: soundness (worker B)

`rim_sum`: from the prices around a marked vertex `h` (`PricesHub`, worker E) and payments of the corners, an inequality that contains only the numbers of the vertices of each degree
and the pairs of consecutive letters of the word of `h`. `gate_ok`: if the kernel check `gate` is true, the word of `h`, read from a neighbour of least degree, is an image of a word of
the list. Mathematics: workers X1, X4 (cert/work/x4/SECOND.md, independent rooted check). -/

noncomputable section
open Finset
namespace Tammes.Gate
open Hull27 Hull27.Atlas Gen
variable {nv : ℕ} {T : Atlas nv} {h : Fin nv} {k0 : ℕ}

/-- the labels with the degrees as colours -/
def lb (T : Atlas nv) (h : Fin nv) (k0 : ℕ) : Fin nv → ℕ := hubLab T h k0 fun v => (T.nbr v).card

open Classical in
/-- payment of the corner of `x` in the tile `x u (turn x u)` -/
def ch (T : Atlas nv) (h : Fin nv) (k0 : ℕ) (M : ℕ → ℕ → ℕ → ℤ) (p U : ℕ → ℤ) (Z : ℕ → ℕ → ℤ) (x u : Fin nv) : ℤ :=
  if x = h then M (lb T h k0 h) (lb T h k0 u) (lb T h k0 (T.turn x u))
  else if T.edge h x then
    if u = h ∨ T.turn x u = h then 0
    else if T.edge h u then Z (T.nbr x).card (T.nbr u).card - M (lb T h k0 h) (lb T h k0 x) (lb T h k0 u)
    else if T.edge h (T.turn x u) then 0 else U (T.nbr x).card
  else p (T.nbr x).card

/-- the tables and the triangulation fit together -/
structure Fit (T : Atlas nv) (h : Fin nv) (k0 : ℕ) (M : ℕ → ℕ → ℕ → ℤ) (p U : ℕ → ℤ) (Z : ℕ → ℕ → ℤ) : Prop where
  rot : ∀ a b c, M b c a = M a b c
  hub : ∀ x u, T.edge h x → T.edge h u → M (lb T h k0 h) (lb T h k0 x) (lb T h k0 u) = M (lb T h k0 h) (lb T h k0 u) (lb T h k0 x)
  out : ∀ x u y, x ≠ h → u ≠ h → y ≠ h → ¬T.edge h x → ¬T.edge h u → ¬T.edge h y → M (T.nbr x).card (T.nbr u).card (T.nbr y).card ≤ p (T.nbr x).card + p (T.nbr u).card + p (T.nbr y).card
  one : ∀ x u y, T.edge h x → u ≠ h → y ≠ h → ¬T.edge h u → ¬T.edge h y → M (10 + (T.nbr x).card) (T.nbr u).card (T.nbr y).card ≤ U (T.nbr x).card + p (T.nbr u).card + p (T.nbr y).card
  two : ∀ x u y, T.edge h x → T.edge h u → y ≠ h → ¬T.edge h y →
    M (10 + (T.nbr x).card) (10 + (T.nbr u).card) (T.nbr y).card + M (lb T h k0 h) (10 + (T.nbr x).card) (10 + (T.nbr u).card) ≤ Z (T.nbr x).card (T.nbr u).card + p (T.nbr y).card

theorem lab_in {x : Fin nv} (r : T.Regular) (e : T.edge h x) : lb T h k0 x = 10 + (T.nbr x).card := by
  unfold lb hubLab; rw [if_neg (r.ne e).symm, if_pos e]
theorem lab_out {x : Fin nv} (n : x ≠ h) (e : ¬T.edge h x) : lb T h k0 x = (T.nbr x).card := by
  unfold lb hubLab; rw [if_neg n, if_neg e]

variable {M : ℕ → ℕ → ℕ → ℤ} {p U : ℕ → ℤ} {Z : ℕ → ℕ → ℤ}

/-- the three corners of a tile pay its price -/
theorem tile_le (r : T.Regular) (F : Fit T h k0 M p U Z) (rim : ∀ x u, T.edge h x → T.edge h u → T.edge x u → T.turn x u = h ∨ T.turn u x = h)
    (three : ∀ x u y, T.Tri x u y → ¬(T.edge h x ∧ T.edge h u ∧ T.edge h y)) {x u y : Fin nv} (t : T.Tri x u y) :
    M (lb T h k0 x) (lb T h k0 u) (lb T h k0 y) ≤ ch T h k0 M p U Z x u + ch T h k0 M p U Z u y + ch T h k0 M p U Z y x := by
  have hu := t.a.next; have hy := t.b.next; have hx := t.c.next
  have key : ∀ x u y, T.Tri x u y → x = h → M (lb T h k0 x) (lb T h k0 u) (lb T h k0 y) = ch T h k0 M p U Z x u + ch T h k0 M p U Z u y + ch T h k0 M p U Z y x := by
    intro x u y t e
    subst e
    have n1 := (r.ne t.a.edge).symm; have n2 := r.ne t.c.edge
    unfold ch
    rw [if_pos rfl, t.a.next, if_neg n1, if_pos t.a.edge, t.b.next, if_pos (Or.inr rfl), if_neg n2, if_pos (r.rev t.c.edge), if_pos (Or.inl rfl)]; ring
  by_cases e1 : x = h
  · exact (key x u y t e1).le
  by_cases e2 : u = h
  · have := key u y x t.rot e2; rw [F.rot] at this; rw [this]; exact le_of_eq (by ring)
  by_cases e3 : y = h
  · have := key y x u t.rot.rot e3; rw [← F.rot] at this; rw [this]; exact le_of_eq (by ring)
  by_cases l1 : T.edge h x <;> by_cases l2 : T.edge h u <;> by_cases l3 : T.edge h y
  · exact absurd ⟨l1, l2, l3⟩ (three x u y t)
  · have := F.two x u y l1 l2 e3 l3
    unfold ch
    simp only [hu, hy, hx, e1, e2, e3, l1, l2, l3, if_true, if_false, or_self, lab_in r l1, lab_in r l2, lab_out e3 l3]; linarith
  · have := F.two y x u l3 l1 e2 l2
    unfold ch
    simp only [hu, hy, hx, e1, e2, e3, l1, l2, l3, if_true, if_false, or_self, lab_in r l1, lab_in r l3, lab_out e2 l2]; rw [← F.rot] at this; linarith
  · have := F.one x u y l1 e2 e3 l2 l3
    unfold ch
    simp only [hu, hy, hx, e1, e2, e3, l1, l2, l3, if_true, if_false, or_self, lab_in r l1, lab_out e2 l2, lab_out e3 l3]; linarith
  · have := F.two u y x l2 l3 e1 l1
    unfold ch
    simp only [hu, hy, hx, e1, e2, e3, l1, l2, l3, if_true, if_false, or_self, lab_in r l2, lab_in r l3, lab_out e1 l1]; rw [F.rot] at this; linarith
  · have := F.one u y x l2 e3 e1 l3 l1
    unfold ch
    simp only [hu, hy, hx, e1, e2, e3, l1, l2, l3, if_true, if_false, or_self, lab_in r l2, lab_out e1 l1, lab_out e3 l3]; rw [F.rot] at this; linarith
  · have := F.one y x u l3 e1 e2 l1 l2
    unfold ch
    simp only [hu, hy, hx, e1, e2, e3, l1, l2, l3, if_true, if_false, or_self, lab_in r l3, lab_out e1 l1, lab_out e2 l2]; rw [← F.rot] at this; linarith
  · have := F.out x u y e1 e2 e3 l1 l2 l3
    unfold ch
    simp only [e1, e2, e3, l1, l2, l3, if_false, lab_out e1 l1, lab_out e2 l2, lab_out e3 l3]; exact this

/-- the payments at a neighbour of `h` -/
theorem link_sum (r : T.Regular) (rim : ∀ x u, T.edge h x → T.edge h u → T.edge x u → T.turn x u = h ∨ T.turn u x = h) {x : Fin nv} (e : T.edge h x) (d4 : 4 ≤ (T.nbr x).card) :
    ∑ u ∈ T.nbr x, ch T h k0 M p U Z x u = Z (T.nbr x).card (T.nbr (T.turn x h)).card - M (lb T h k0 h) (lb T h k0 x) (lb T h k0 (T.turn x h)) +
      ((T.nbr x).card - 4 : ℤ) * U (T.nbr x).card := by
  classical
  have xh := (r.ne e).symm
  have t := r.corner (r.rev e)
  set a := T.turn x h with ha
  have xa : T.edge x a := r.rev t.c.edge
  have R0 : T.ringAt x a 0 = a := rfl
  have R1 : T.ringAt x a 1 = h := by rw [ringAt_succ, R0]; exact t.c.next
  have R2 : T.ringAt x a 2 = T.turn h x := by rw [ringAt_succ, R1]
  have inj {i j : ℕ} (hi : i < (T.nbr x).card) (hj : j < (T.nbr x).card) (q : T.ringAt x a i = T.ringAt x a j) : i = j :=
    ringAt_injOn r xa (mem_coe.mpr (mem_range.mpr hi)) (mem_coe.mpr (mem_range.mpr hj)) q
  have ed (i : ℕ) : T.edge x (T.ringAt x a i) := ringAt_edge r xa i
  have prev (i : ℕ) : T.turn x (T.ringAt x a (i + 1)) = T.ringAt x a i := by
    have := (r.corner (r.rev (ed i))).b.next
    rw [ringAt_succ]; exact this
  -- the common neighbours of `h` and `x`
  have com (i : ℕ) (hi : i < (T.nbr x).card) (l : T.edge h (T.ringAt x a i)) : i = 0 ∨ i = 2 := by
    rcases rim x _ e l (ed i) with q | q
    · right; refine inj hi (by omega) ?_
      have k := r.corner (ed i); rw [q] at k; rw [R2]; exact k.c.next.symm
    · left; refine inj hi (by omega) ?_
      have k := r.corner (r.rev (ed i)); rw [q] at k; rw [R0]; exact k.b.next.symm
  have hub (i : ℕ) (hi : i < (T.nbr x).card) (q : T.ringAt x a i = h) : i = 1 := inj hi (by omega) (q.trans R1.symm)
  have ea : T.edge h a := t.b.edge
  rw [← ringAt_image r xa, sum_image (ringAt_injOn r xa), ringAt_image r xa]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' d4
  have f0 : ch T h k0 M p U Z x (T.ringAt x a 0) = Z (T.nbr x).card (T.nbr a).card - M (lb T h k0 h) (lb T h k0 x) (lb T h k0 a) := by
    have n1 : ¬(T.ringAt x a 0 = h ∨ T.turn x (T.ringAt x a 0) = h) := by
      rintro (q | q)
      · exact absurd (hub 0 (by omega) q) (by norm_num)
      · have k := r.corner (ed 0); rw [q] at k
        exact absurd (inj (by omega) (by omega) (k.c.next.symm.trans R2.symm)) (by norm_num : ¬(0 : ℕ) = 2)
    unfold ch; rw [if_neg xh, if_pos e, if_neg n1, R0, if_pos ea]
  have f1 : ch T h k0 M p U Z x (T.ringAt x a 1) = 0 := by unfold ch; rw [if_neg xh, if_pos e, if_pos (Or.inl R1)]
  have f2 : ch T h k0 M p U Z x (T.ringAt x a 2) = 0 := by unfold ch; rw [if_neg xh, if_pos e, if_pos (Or.inr ((prev 1).trans R1))]
  have f3 : ch T h k0 M p U Z x (T.ringAt x a 3) = 0 := by
    have n1 : ¬(T.ringAt x a 3 = h ∨ T.turn x (T.ringAt x a 3) = h) := by
      rintro (q | q)
      · exact absurd (hub 3 (by omega) q) (by norm_num)
      · rw [prev 2] at q; exact absurd (hub 2 (by omega) q) (by norm_num)
    have n2 : ¬T.edge h (T.ringAt x a 3) := fun q => by have := com 3 (by omega) q; omega
    have n3 : T.edge h (T.turn x (T.ringAt x a 3)) := by rw [prev 2, R2]; exact (r.corner e).c.edge |> r.rev
    unfold ch; rw [if_neg xh, if_pos e, if_neg n1, if_neg n2, if_pos n3]
  have f4 (i : ℕ) (hi : i < m) : ch T h k0 M p U Z x (T.ringAt x a (i + 4)) = U (T.nbr x).card := by
    have n1 : ¬(T.ringAt x a (i + 4) = h ∨ T.turn x (T.ringAt x a (i + 4)) = h) := by
      rintro (q | q)
      · exact absurd (hub (i + 4) (by omega) q) (by omega)
      · rw [prev (i + 3)] at q; exact absurd (hub (i + 3) (by omega) q) (by omega)
    have n2 : ¬T.edge h (T.ringAt x a (i + 4)) := fun q => by have := com (i + 4) (by omega) q; omega
    have n3 : ¬T.edge h (T.turn x (T.ringAt x a (i + 4))) := by rw [prev (i + 3)]; exact fun q => by have := com (i + 3) (by omega) q; omega
    unfold ch; rw [if_neg xh, if_pos e, if_neg n1, if_neg n2, if_neg n3]
  have hm' : ((T.nbr x).card : ℤ) - 4 = m := by rw [hm]; push_cast; ring
  rw [hm', show range (T.nbr x).card = range (m + 4) by rw [hm], sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ', f0, f1, f2, f3]
  rw [sum_congr rfl fun i hi => f4 i (mem_range.mp hi), sum_const, card_range, nsmul_eq_mul]
  ring

/-- **The inequality at a marked vertex.** -/
theorem rim_sum {V : ℕ → ℤ} (r : T.Regular) (P : 3 * ∑ v, V (lb T h k0 v) ≤ ∑ x, ∑ u ∈ T.nbr x, M (lb T h k0 x) (lb T h k0 u) (lb T h k0 (T.turn x u))) (F : Fit T h k0 M p U Z) (rim : ∀ x u, T.edge h x → T.edge h u → T.edge x u → T.turn x u = h ∨ T.turn u x = h)
    (three : ∀ x u y, T.Tri x u y → ¬(T.edge h x ∧ T.edge h u ∧ T.edge h y)) (d4 : ∀ x, T.edge h x → 4 ≤ (T.nbr x).card) :
    V k0 + ∑ v ∈ univ.erase h, V (T.nbr v).card ≤ ∑ v ∈ univ.erase h, ((T.nbr v).card : ℤ) * p (T.nbr v).card +
      ∑ x ∈ T.nbr h, (Z (T.nbr x).card (T.nbr (T.turn x h)).card + ((T.nbr x).card - 4 : ℤ) * U (T.nbr x).card - ((T.nbr x).card : ℤ) * p (T.nbr x).card
        + V (T.nbr x).card - V (10 + (T.nbr x).card)) := by
  classical
  -- three corners
  have s1 : ∑ x, ∑ u ∈ T.nbr x, M (lb T h k0 x) (lb T h k0 u) (lb T h k0 (T.turn x u)) ≤ 3 * ∑ x, ∑ u ∈ T.nbr x, ch T h k0 M p U Z x u := by
    have a1 := sum_turn r fun x u => ch T h k0 M p U Z x u
    have a2 : ∑ x, ∑ u ∈ T.nbr x, ch T h k0 M p U Z (T.turn x u) x = ∑ x, ∑ u ∈ T.nbr x, ch T h k0 M p U Z x u := by
      rw [← a1, ← sum_turn r fun x u => ch T h k0 M p U Z u (T.turn x u)]
      exact sum_congr rfl fun x _ => sum_congr rfl fun u hu => by rw [(r.corner (mem_nbr.mp hu)).b.next]
    have key := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun u (hu : u ∈ T.nbr x) => tile_le r F rim three (r.corner (mem_nbr.mp hu))
    simp only [sum_add_distrib] at key
    rw [a1, a2] at key; linarith
  have s2 : ∑ v, V (lb T h k0 v) ≤ ∑ x, ∑ u ∈ T.nbr x, ch T h k0 M p U Z x u := by linarith
  -- the marked vertex
  have sub : T.nbr h ⊆ univ.erase h := fun x hx => mem_erase.mpr ⟨(r.ne (mem_nbr.mp hx)).symm, mem_univ _⟩
  have sp (f g : Fin nv → ℤ) : ∑ v ∈ univ.erase h, (if T.edge h v then f v else g v) = ∑ v ∈ univ.erase h, g v + ∑ v ∈ T.nbr h, (f v - g v) := by
    have : ∑ v ∈ T.nbr h, (f v - g v) = ∑ v ∈ univ.erase h, if T.edge h v then f v - g v else 0 := by
      rw [← sum_filter]; congr 1; ext x; simp only [mem_nbr, mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun e => ⟨(r.ne e).symm, e⟩, fun e => e.2⟩
    rw [this, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by split_ifs <;> ring
  have lh : lb T h k0 h = k0 := by unfold lb hubLab; rw [if_pos rfl]
  have l1 : ∑ v, V (lb T h k0 v) = V k0 + (∑ v ∈ univ.erase h, V (T.nbr v).card + ∑ v ∈ T.nbr h, (V (10 + (T.nbr v).card) - V (T.nbr v).card)) := by
    rw [← add_sum_erase _ _ (mem_univ h), lh, ← sp]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    unfold lb hubLab; rw [if_neg (mem_erase.mp hv).1]; split_ifs <;> rfl
  have hb : ∑ u ∈ T.nbr h, ch T h k0 M p U Z h u = ∑ x ∈ T.nbr h, M (lb T h k0 h) (lb T h k0 x) (lb T h k0 (T.turn x h)) := by
    refine sum_bij' (fun u _ => T.turn h u) (fun x _ => T.turn x h) (fun u hu => ?_) (fun x hx => ?_) (fun u hu => ?_) (fun x hx => ?_) fun u hu => ?_
    · exact mem_nbr.mpr (r.rev (r.corner (mem_nbr.mp hu)).c.edge)
    · exact mem_nbr.mpr (r.post (r.rev (mem_nbr.mp hx)))
    · exact (r.corner (mem_nbr.mp hu)).c.next
    · exact (r.corner (r.rev (mem_nbr.mp hx))).b.next
    · have t := r.corner (mem_nbr.mp hu)
      unfold ch; rw [if_pos rfl, t.c.next]; exact F.hub _ _ t.a.edge (r.rev t.c.edge)
  have l2 : ∑ x, ∑ u ∈ T.nbr x, ch T h k0 M p U Z x u = ∑ v ∈ univ.erase h, ((T.nbr v).card : ℤ) * p (T.nbr v).card +
      ∑ x ∈ T.nbr h, (Z (T.nbr x).card (T.nbr (T.turn x h)).card + ((T.nbr x).card - 4 : ℤ) * U (T.nbr x).card - ((T.nbr x).card : ℤ) * p (T.nbr x).card) := by
    rw [← add_sum_erase _ _ (mem_univ h), hb]
    have q : ∑ v ∈ univ.erase h, ∑ u ∈ T.nbr v, ch T h k0 M p U Z v u = ∑ v ∈ univ.erase h, if T.edge h v then
        Z (T.nbr v).card (T.nbr (T.turn v h)).card - M (lb T h k0 h) (lb T h k0 v) (lb T h k0 (T.turn v h)) + ((T.nbr v).card - 4 : ℤ) * U (T.nbr v).card
        else ((T.nbr v).card : ℤ) * p (T.nbr v).card := by
      refine sum_congr rfl fun v hv => ?_
      split_ifs with e
      · exact link_sum r rim e (d4 v e)
      · rw [← nsmul_eq_mul, ← sum_const]; refine sum_congr rfl fun u _ => ?_
        unfold ch; rw [if_neg (mem_erase.mp hv).1, if_neg e]
    rw [q, sp, add_left_comm, ← sum_add_distrib]
    congr 1; exact sum_congr rfl fun x _ => by ring
  rw [l1, l2] at s2
  simp only [sum_add_distrib, sum_sub_distrib] at s2 ⊢
  linarith

/-! ### One table -/
theorem fq_eq (Q i j k : ℕ) : fq Q i j k = Q / 2 ^ (32 * (81 * i + (9 * j + k))) % 2 ^ 32 := by
  show Nat.land (Q >>> (32 * (81 * i + (9 * j + k)))) (2 ^ 32 - 1) = _
  rw [show Nat.land _ (2 ^ 32 - 1) = _ from Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.shiftRight_eq_div_pow]

/-- the marked vertex has another degree than all others -/
def Own (k0 : ℕ) : Prop := k0 < 4 ∨ (8 ≤ k0 ∧ k0 < 10)
theorem pl_own {k0 : ℕ} : pl k0 k0 = 8 := by unfold pl; rw [show Nat.beq k0 k0 = true from Nat.beq_refl _]
theorem pl_out {k0 d : ℕ} (o : Own k0) (h4 : 4 ≤ d) (h7 : d ≤ 7) : pl k0 d = d - 4 := by
  unfold pl Own at *
  rw [show Nat.beq d k0 = false from Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega,
    show Nat.ble 10 d = false from Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; omega]
  show (d - 4) % 8 = _; omega
theorem pl_in {k0 d : ℕ} (o : Own k0) (h4 : 4 ≤ d) (h7 : d ≤ 7) : pl k0 (10 + d) = 4 + (d - 4) := by
  unfold pl Own at *
  rw [show Nat.beq (10 + d) k0 = false from Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega,
    show Nat.ble 10 (10 + d) = true from Nat.ble_eq.mpr (by omega)]
  show (10 + d - 10) % 8 = _; omega

variable {t : Tab}
theorem ok_all (o : t.ok = true) {a b c : ℕ} (ha : a < 4) (hb : b < 4) (hc : c < 4) : fq t.Q 8 (4 + a) (4 + b) = fq t.Q 8 (4 + b) (4 + a) ∧
    -(fq t.Q a b c : ℤ) ≤ t.p.getD a 0 + t.p.getD b 0 + t.p.getD c 0 ∧ -(fq t.Q (4 + a) b c : ℤ) ≤ t.u.getD a 0 + t.p.getD b 0 + t.p.getD c 0 ∧
    -(fq t.Q (4 + a) (4 + b) c : ℤ) - fq t.Q 8 (4 + a) (4 + b) ≤ t.z.getD (4 * a + b) 0 + t.p.getD c 0 := by
  have o := List.all_eq_true.mp o a (List.mem_range.mpr ha)
  obtain ⟨o1, o⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp o b (List.mem_range.mpr hb))
  obtain ⟨o2, o⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp o c (List.mem_range.mpr hc))
  obtain ⟨o3, o4⟩ := (Bool.and_eq_true _ _).mp o
  exact ⟨Nat.eq_of_beq_eq_true o1, of_decide_eq_true o2, of_decide_eq_true o3, of_decide_eq_true o4⟩

theorem fit_of (r : T.Regular) (o : Own k0) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (ok : t.ok = true)
    (rot : ∀ a b c, t.M k0 b c a = t.M k0 a b c) :
    Fit T h k0 (t.M k0) (fun d => t.p.getD (d - 4) 0) (fun d => t.u.getD (d - 4) 0) fun a b => t.z.getD (4 * (a - 4) + (b - 4)) 0 := by
  have lh : lb T h k0 h = k0 := by unfold lb hubLab; rw [if_pos rfl]
  have c {v} (n : v ≠ h) : (T.nbr v).card - 4 < 4 := by have := reg v n; omega
  have nh {x} (e : T.edge h x) : x ≠ h := (r.ne e).symm
  have po {v} (n : v ≠ h) : pl k0 (T.nbr v).card = (T.nbr v).card - 4 := pl_out o (reg v n).1 (reg v n).2
  have pi {v} (n : v ≠ h) : pl k0 (10 + (T.nbr v).card) = 4 + ((T.nbr v).card - 4) := pl_in o (reg v n).1 (reg v n).2
  refine ⟨rot, fun x u ex eu => ?_, fun x u y x' u' y' _ _ _ => ?_, fun x u y ex u' y' _ _ => ?_, fun x u y ex eu y' _ => ?_⟩
  · rw [lh, lab_in r ex, lab_in r eu]
    show -(_ : ℤ) = -(_ : ℤ)
    rw [pl_own, pi (nh ex), pi (nh eu), (ok_all ok (c (nh ex)) (c (nh eu)) (c (nh ex))).1]
  · have := (ok_all ok (c x') (c u') (c y')).2.1
    show -(fq t.Q _ _ _ : ℤ) ≤ _
    rw [po x', po u', po y']; exact this
  · have := (ok_all ok (c (nh ex)) (c u') (c y')).2.2.1
    show -(fq t.Q _ _ _ : ℤ) ≤ _
    rw [pi (nh ex), po u', po y']; exact this
  · have := (ok_all ok (c (nh ex)) (c (nh eu)) (c y')).2.2.2
    show -(fq t.Q _ _ _ : ℤ) + -(fq t.Q _ _ _ : ℤ) ≤ _
    rw [lh, pi (nh ex), pi (nh eu), po y', pl_own]; exact this

/-- a sum over all other vertices -/
theorem sum_others {n0 n1 n2 n3 : ℕ} (n : Counts T [n0, n1, n2, n3]) (hh : ∀ d, 4 ≤ d → d ≤ 7 → (T.nbr h).card ≠ d) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (f : ℕ → ℤ) : ∑ v ∈ univ.erase h, f (T.nbr v).card = n0 * f 4 + n1 * f 5 + n2 * f 6 + n3 * f 7 := by
  classical
  have h' := sum_fiberwise_of_maps_to (s := univ.erase h) (t := Icc 4 7) (g := fun v => (T.nbr v).card) (fun v hv => mem_Icc.mpr (reg v (mem_erase.mp hv).1)) fun v => f (T.nbr v).card
  rw [← h']
  have k : ∀ d ∈ Icc 4 7, (∑ v ∈ (univ.erase h).filter fun v => (T.nbr v).card = d, f (T.nbr v).card) = ([n0, n1, n2, n3].getD (d - 4) 0 : ℤ) * f d := fun d hd => by
    have hd := mem_Icc.mp hd
    have e : (univ.erase h).filter (fun v => (T.nbr v).card = d) = univ.filter fun v => (T.nbr v).card = d := by
      ext v; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
      exact ⟨fun a => a.2, fun a => ⟨fun q => hh d hd.1 hd.2 (q ▸ a), a⟩⟩
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, nsmul_eq_mul, e, n d hd.1 hd.2]
  rw [sum_congr rfl k, show Icc 4 7 = {4, 5, 6, 7} from rfl, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  show (n0 : ℤ) * _ + ((n1 : ℤ) * _ + ((n2 : ℤ) * _ + (n3 : ℤ) * _)) = _; ring

/-- the letter `i` of the word of `h` from `u` on -/
def let4 (T : Atlas nv) (h u : Fin nv) (i : ℕ) : ℕ := (T.nbr (T.ringAt h u i)).card - 4

/-- **The inequality of one table.** -/
theorem table_le {n0 n1 n2 n3 : ℕ} (r : T.Regular) (hk : (T.nbr h).card = k0) (o : Own k0) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (n : Counts T [n0, n1, n2, n3]) (rim : ∀ x u, T.edge h x → T.edge h u → T.edge x u → T.turn x u = h ∨ T.turn u x = h)
    (three : ∀ x u y, T.Tri x u y → ¬(T.edge h x ∧ T.edge h u ∧ T.edge h y)) {L : List ℕ} (hL : ∀ v, v ≠ h → lb T h k0 v ∈ L) (P : PricesHub T h k0 L (t.V k0) (t.M k0)) (ok : t.ok = true)
    (rot : ∀ a b c, t.M k0 b c a = t.M k0 a b c) {u : Fin nv} (e : T.edge h u) :
    t.v.getD 8 0 ≤ n0 * t.kk 0 + n1 * t.kk 1 + n2 * t.kk 2 + n3 * t.kk 3 + ∑ i ∈ range k0, t.zz (let4 T h u i) (let4 T h u (i + 1)) := by
  classical
  have F := fit_of r o reg ok rot
  have nh {x} (e : T.edge h x) : x ≠ h := (r.ne e).symm
  have K := rim_sum r (P (fun v => (T.nbr v).card) fun v hv => ⟨by have := reg v hv; omega, hL v hv⟩) F rim three fun x ex => (reg x (nh ex)).1
  have hh : ∀ d, 4 ≤ d → d ≤ 7 → (T.nbr h).card ≠ d := fun d h4 h7 q => by unfold Own at o; omega
  have s1 := sum_others n hh reg fun d => t.V k0 d
  have s2 := sum_others n hh reg fun d => (d : ℤ) * t.p.getD (d - 4) 0
  have pv (d : ℕ) (h4 : 4 ≤ d) (h7 : d ≤ 7) : t.V k0 d = t.v.getD (d - 4) 0 := by unfold Tab.V; rw [pl_out o h4 h7]
  have pw (d : ℕ) (h4 : 4 ≤ d) (h7 : d ≤ 7) : t.V k0 (10 + d) = t.v.getD (4 + (d - 4)) 0 := by unfold Tab.V; rw [pl_in o h4 h7]
  rw [pv 4 (by norm_num) (by norm_num), pv 5 (by norm_num) (by norm_num), pv 6 (by norm_num) (by norm_num), pv 7 (by norm_num) (by norm_num)] at s1
  rw [s1, s2] at K
  rw [show t.V k0 k0 = t.v.getD 8 0 by unfold Tab.V; rw [pl_own]] at K
  have s3 : ∑ i ∈ range k0, t.zz (let4 T h u i) (let4 T h u (i + 1)) = ∑ x ∈ T.nbr h, (t.z.getD (4 * ((T.nbr x).card - 4) + ((T.nbr (T.turn x h)).card - 4)) 0
      + ((T.nbr x).card - 4 : ℤ) * t.u.getD ((T.nbr x).card - 4) 0 - ((T.nbr x).card : ℤ) * t.p.getD ((T.nbr x).card - 4) 0 + t.V k0 (T.nbr x).card - t.V k0 (10 + (T.nbr x).card)) := by
    rw [← ringAt_image r e, sum_image (ringAt_injOn r e), hk]
    refine sum_congr rfl fun i _ => ?_
    have q := reg _ (nh (ringAt_edge r e i))
    rw [pv _ q.1 q.2, pw _ q.1 q.2, ← ringAt_succ]
    unfold Tab.zz let4
    have c : (((T.nbr (T.ringAt h u i)).card - 4 : ℕ) : ℤ) = ((T.nbr (T.ringAt h u i)).card : ℤ) - 4 := by have := q.1; omega
    push_cast; rw [c]; ring
  rw [s3]
  unfold Tab.kk
  push_cast at K ⊢
  norm_num at K ⊢
  linarith

/-! ### The number with a lane for each table -/
theorem pack_cons (f : Tab → ℕ) (t : Tab) (A : List Tab) : pack f (t :: A) = f t + 2 ^ 48 * pack f A := rfl
theorem pack_add (f g : Tab → ℕ) : ∀ A : List Tab, pack f A + pack g A = pack (fun t => f t + g t) A
  | [] => rfl
  | t :: A => by rw [pack_cons, pack_cons, pack_cons, ← pack_add f g A]; ring
theorem pack_mul (c : ℕ) (f : Tab → ℕ) : ∀ A : List Tab, c * pack f A = pack (fun t => c * f t) A
  | [] => Nat.mul_zero c
  | t :: A => by rw [pack_cons, pack_cons, ← pack_mul c f A]; ring
/-- if all tables have the bit 47, nothing is missing -/
theorem pack_full {f : Tab → ℕ} : ∀ {A : List Tab}, (∀ t ∈ A, 2 ^ 47 ≤ f t ∧ f t < 2 ^ 48) → pack f A &&& pack (fun _ => 140737488355328) A = pack (fun _ => 140737488355328) A
  | [], _ => Nat.zero_and 0
  | t :: A, h => by
    obtain ⟨h1, h2⟩ := h t (by simp)
    have ih := pack_full fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [pack_cons, pack_cons]
    refine Nat.eq_of_testBit_eq fun i => ?_
    have c (x y : ℕ) (hx : x < 2 ^ 48) : (x + 2 ^ 48 * y).testBit i = if i < 48 then x.testBit i else y.testBit (i - 48) := by
      rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx]
    rw [Nat.testBit_and, c _ _ h2, c _ _ (by norm_num)]
    split_ifs with hi
    · rw [show (140737488355328 : ℕ) = 2 ^ 47 by norm_num, Nat.testBit_two_pow]
      by_cases e : 47 = i
      · subst e
        have : (f t).testBit 47 = true := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
        rw [this]; rfl
      · rw [decide_eq_false e, Bool.and_false]
    · rw [← Nat.testBit_and, ih]

/-! ### The walk through all words -/
/-- the sum over the steps from `a` through the letters of `l` to `f` -/
def run (z : ℕ → ℕ → ℕ) : ℕ → List ℕ → ℕ → ℕ
  | a, [], f => z a f
  | a, d :: l, f => z a d + run z d l f

theorem run_pack {z : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Tab → ℕ} {A : List Tab} (hz : ∀ a < 4, ∀ b < 4, z a b = pack (g a b) A) :
    ∀ {l : List ℕ} {a f : ℕ}, a < 4 → f < 4 → (∀ d ∈ l, d < 4) → run z a l f = pack (fun t => run (fun a b => g a b t) a l f) A
  | [], a, f, ha, hf, _ => hz a ha f hf
  | d :: l, a, f, ha, hf, hl => by
    have hd := hl d (by simp)
    show z a d + run z d l f = _
    rw [hz a ha d hd, run_pack hz hd hf fun x hx => hl x (by simp [hx]), pack_add]; rfl
theorem run_le {g : ℕ → ℕ → ℕ} {B : ℕ} (hg : ∀ a < 4, ∀ b < 4, g a b ≤ B) : ∀ {l : List ℕ} {a f : ℕ}, a < 4 → f < 4 → (∀ d ∈ l, d < 4) → run g a l f ≤ (l.length + 1) * B
  | [], a, f, ha, hf, _ => by have := hg a ha f hf; simpa [run] using this
  | d :: l, a, f, ha, hf, hl => by
    have hd := hl d (by simp)
    have := run_le hg (l := l) hd hf fun x hx => hl x (by simp [hx])
    have := hg a ha d hd
    show g a d + run g d l f ≤ _
    rw [List.length_cons]; nlinarith
theorem run_cast {g : ℕ → ℕ → ℕ} {w : ℕ → ℕ → ℤ} {o : ℕ} (hg : ∀ a < 4, ∀ b < 4, (g a b : ℤ) = w a b + o) (c : ℕ → ℕ) (hc : ∀ i, c i < 4) : ∀ m s,
    (run g (c s) ((List.range m).map fun i => c (s + 1 + i)) (c (s + 1 + m)) : ℤ) = ∑ i ∈ range (m + 1), w (c (s + i)) (c (s + i + 1)) + (m + 1 : ℕ) * o
  | 0, s => by
    rw [sum_range_one]
    show (g (c s) (c (s + 1 + 0)) : ℤ) = _
    rw [hg _ (hc _) _ (hc _)]; push_cast; simp
  | m + 1, s => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ']
    have ih := run_cast hg c hc m (s + 1)
    show ((g (c s) (c (s + 1 + 0)) + run g (c (s + 1 + 0)) _ _ : ℕ) : ℤ) = _
    rw [show ((fun i => c (s + 1 + i)) ∘ Nat.succ) = fun i => c (s + 1 + 1 + i) from funext fun i => by simp only [Function.comp]; congr 1; omega,
      show s + 1 + (m + 1) = s + 1 + 1 + m by omega]
    push_cast; rw [Nat.add_zero, ih, hg _ (hc _) _ (hc _)]
    rw [sum_congr rfl fun i _ => show w (c (s + (i + 1))) (c (s + (i + 1) + 1)) = w (c (s + 1 + i)) (c (s + 1 + i + 1)) by rw [show s + (i + 1) = s + 1 + i by omega]]
    push_cast; simp only [Nat.add_zero]; ring

open Star4 (Fits pick_ok)
variable {z : ℕ → ℕ → ℕ} {H K f : ℕ}
theorem walk_ok : ∀ {l : List ℕ} {a X P n0 n1 n2 n3 : ℕ}, walk z H K f l.length a X P n0 n1 n2 n3 = true → Fits n0 n1 n2 n3 l →
    (X + run z a l f) &&& H ≠ H ∨ K.testBit (l.foldl (fun P d => 4 * P + d) P) = true
  | [], a, X, P, _, _, _, _, h, _ => by
    rcases (Bool.or_eq_true _ _).mp (show (!Nat.beq (Nat.land (X + z a f) H) H || Nat.beq (Nat.land (Nat.shiftRight K P) 1) 1) = true from h) with h | h
    · left; intro e
      have : Nat.beq (Nat.land (X + z a f) H) H = true := by
        rw [show Nat.land (X + z a f) H = H from e]; exact Nat.beq_refl _
      rw [this] at h; exact absurd h (by decide)
    · right
      have := Nat.eq_of_beq_eq_true h
      rw [List.foldl_nil, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]; exact this
  | d :: l, a, X, P, _, _, _, _, h, F => by
    obtain ⟨m0, m1, m2, m3, h, F⟩ := pick_ok (k := fun d n0 n1 n2 n3 => force (Nat.add X (z a d)) fun X => force (Nat.add (Nat.mul 4 P) d) fun P => walk z H K f l.length d X P n0 n1 n2 n3) h F
    have h : walk z H K f l.length d (X + z a d) (4 * P + d) m0 m1 m2 m3 = true := h
    have := walk_ok h F
    rw [List.foldl_cons]
    show (X + (z a d + run z d l f)) &&& H ≠ H ∨ _
    rwa [← Nat.add_assoc]

theorem cut_eq (d i n : ℕ) : cut d i n = if i < d then 0 else n := by
  unfold cut
  by_cases h : i < d
  · rw [if_pos h, show Nat.blt i d = true from Nat.ble_eq.mpr h]
  · rw [if_neg h, show Nat.blt i d = false from Bool.eq_false_iff.mpr fun e => h (Nat.ble_eq.mp e)]

theorem first_ok {lo m X n0 n1 n2 n3 : ℕ} (h : first z H K lo m X n0 n1 n2 n3 = true) {l : List ℕ} (F : Fits n0 n1 n2 n3 (f :: l)) (len : l.length = m) (hlo : lo ≤ f) (hl : ∀ d ∈ l, f ≤ d) :
    (X + run z f l f) &&& H ≠ H ∨ K.testBit (l.foldl (fun P d => 4 * P + d) f) = true := by
  obtain ⟨m0, m1, m2, m3, h, F⟩ := pick_ok h F
  have h := ((Bool.or_eq_true _ _).mp h).resolve_left fun e => absurd (Nat.ble_eq.mp e) (by omega)
  subst len
  refine walk_ok h ⟨F.lt, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [cut_eq]
    split_ifs with q
    · rw [List.count_eq_zero.mpr fun e => absurd (hl _ e) (by omega)]
    · first | exact F.c0 | exact F.c1 | exact F.c2 | exact F.c3

theorem pl_le (k0 l : ℕ) : pl k0 l < 9 := by
  unfold pl
  cases Nat.beq l k0
  · exact (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
  · norm_num
theorem rot_ok {t : Tab} (h : t.rot = true) (k0 a b c : ℕ) : t.M k0 b c a = t.M k0 a b c := by
  have h := List.all_eq_true.mp h _ (List.mem_range.mpr (pl_le k0 a))
  have h := List.all_eq_true.mp h _ (List.mem_range.mpr (pl_le k0 b))
  have h := List.all_eq_true.mp h _ (List.mem_range.mpr (pl_le k0 c))
  show -(_ : ℤ) = -(_ : ℤ)
  rw [Nat.eq_of_beq_eq_true h]

theorem nm4_map (l : List ℕ) : ∀ a, (l.map (· + 4)).foldl (fun a p => Nat.add (Nat.mul 4 a) (Nat.sub p 4)) a = l.foldl (fun P d => 4 * P + d) a := by
  induction l with
  | nil => intro a; rfl
  | cons d l ih => intro a; rw [List.map_cons, List.foldl_cons, List.foldl_cons, ih]; congr 1

/-- **The gate.** The word of the marked vertex, read from a neighbour of least degree, is an image of a word of the list `R`. -/
theorem gate_ok {A : List Tab} {C D Z H s lo o1 o2 B1 B2 m n0 n1 n2 n3 : ℕ} {R : List (List ℕ)} (r : T.Regular) (hk : (T.nbr h).card = m + 1) (o : Own (m + 1))
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3]) (low : ∀ x, T.edge h x → 4 + lo ≤ (T.nbr x).card)
    (rim : ∀ x u, T.edge h x → T.edge h u → T.edge x u → T.turn x u = h ∨ T.turn u x = h) (three : ∀ x u y, T.Tri x u y → ¬(T.edge h x ∧ T.edge h u ∧ T.edge h y))
    (pk : packOK A C D Z H s o1 o2 B1 B2 (n0 + n1 + n2 + n3) m = true) (tb : ∀ t ∈ A, t.ok = true ∧ t.rot = true)
    {L : List ℕ} (hL : ∀ v, v ≠ h → lb T h (m + 1) v ∈ L) (P : ∀ t ∈ A, PricesHub T h (m + 1) L (t.V (m + 1)) (t.M (m + 1)))
    (g : gate C D Z H s lo m R n0 n1 n2 n3 = true) : ∃ u, T.edge h u ∧ ∃ x ∈ R, T.word h u ∈ imgs x := by
  classical
  obtain ⟨u, hu, mn⟩ := exists_min_image (T.nbr h) (fun u => (T.nbr u).card) (card_pos.mp (by omega))
  have e := mem_nbr.mp hu
  refine ⟨u, e, ?_⟩
  have nh {x} (e : T.edge h x) : x ≠ h := (r.ne e).symm
  -- the letters
  set c := let4 T h u with hc
  have c4 (i : ℕ) : c i < 4 := by have := reg _ (nh (ringAt_edge r e i)); show (T.nbr _).card - 4 < 4; omega
  have ca (i : ℕ) : c i + 4 = (T.nbr (T.ringAt h u i)).card := by have := reg _ (nh (ringAt_edge r e i)); show (T.nbr _).card - 4 + 4 = _; omega
  have per : c (m + 1) = c 0 := by show (T.nbr _).card - 4 = (T.nbr _).card - 4; rw [← hk, ← Nat.zero_add (T.nbr h).card, ringAt_add_card r e]
  set l := (List.range m).map fun i => c (0 + 1 + i) with hl
  have ll : l.length = m := by simp [hl]
  have word : T.word h u = (c 0 :: l).map (· + 4) := by
    unfold Atlas.word
    rw [hk, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons, hl, List.map_map, ca 0]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp]; rw [ca, show 0 + 1 + i = i.succ by omega]
  have w4 : ∀ p ∈ T.word h u, 4 ≤ p ∧ p ≤ 7 := by
    intro p hp; rw [word] at hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    have : d < 4 := by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact c4 0
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd; exact c4 _
    omega
  have least : ∀ d ∈ l, c 0 ≤ d := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
    have a := mn _ (mem_nbr.mpr (ringAt_edge r e (0 + 1 + i)))
    have b := ca (0 + 1 + i); have b0 := ca 0
    have a : (T.nbr (T.ringAt h u 0)).card ≤ (T.nbr (T.ringAt h u (0 + 1 + i))).card := a
    omega
  have lo0 : lo ≤ c 0 := by have := low _ (ringAt_edge r e 0); have := ca 0; omega
  -- they fit
  have F : Fits n0 n1 n2 n3 (c 0 :: l) := by
    set B : List (Fin nv) := (List.range (m + 1)).map (T.ringAt h u) with hB
    have nd : B.Nodup := List.Nodup.map_on (fun i hi j hj q => ringAt_injOn r e (by simpa [hk] using hi) (by simpa [hk] using hj) q) List.nodup_range
    have mp : c 0 :: l = B.map fun v => (T.nbr v).card - 4 := by
      rw [hB, List.map_map, List.range_succ_eq_map, List.map_cons, List.map_map, hl]
      refine congrArg _ (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp]; rw [show 0 + 1 + i = i.succ by omega]; rfl
    have key (d : ℕ) (hd : d < 4) : (c 0 :: l).count d ≤ [n0, n1, n2, n3].getD d 0 := by
      have a := n (d + 4) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at a
      rw [mp, ← a, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
      refine card_le_card fun x hx => ?_
      obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp h1
      have := reg _ (nh (ringAt_edge r e i))
      have h2 : (T.nbr (T.ringAt h u i)).card - 4 = d := by simpa using h2
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    refine ⟨fun d hd => ?_, key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num)⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact c4 0
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd; exact c4 _
  -- the check
  unfold gate at g
  rw [force_eq] at g
  obtain ⟨gR, g⟩ := (Bool.and_eq_true _ _).mp g
  have gr (x) (hx : x ∈ R) : x.length = m + 1 ∧ ∀ p ∈ x, 4 ≤ p ∧ p ≤ 7 := by
    obtain ⟨g1, g2⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp gR x hx)
    refine ⟨Nat.eq_of_beq_eq_true g1, fun p hp => ?_⟩
    have := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp g2 p hp)
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  obtain ⟨K, g, hK⟩ := marks_sound (h := m) (P := fun i => ∃ x ∈ R, ∃ y ∈ imgs x, nm4 y = i) g
    (fun x hx => ⟨(gr x hx).1, (gr x hx).2, fun y hy => ⟨x, hx, y, hy, rfl⟩⟩) (by simp)
  rw [force_eq] at g
  rcases first_ok g F ll lo0 least with q | q
  · -- a table excludes the word: impossible
    exfalso; apply q
    unfold packOK at pk
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at pk
    obtain ⟨pt, ⟨pC, pH⟩, pD⟩ := pk
    have eC := Nat.eq_of_beq_eq_true pC
    have eH := Nat.eq_of_beq_eq_true pH
    have eD : ∀ a < 4, pr D s (2 ^ s - 1) 0 a = pack (fun t => (t.kk a + o1).toNat) A := fun a ha => Nat.eq_of_beq_eq_true (pD a ha).1
    have eZ : ∀ a < 4, ∀ b < 4, pr Z s (2 ^ s - 1) a b = pack (fun t => (t.zz a b + o2).toNat) A := fun a ha b hb => Nat.eq_of_beq_eq_true ((pD a ha).2 b hb)
    have hl4 : ∀ d ∈ l, d < 4 := fun d hd => F.lt d (List.mem_cons_of_mem _ hd)
    have st : start C D s (Nat.sub (Nat.pow 2 s) 1) n0 n1 n2 n3 + run (pr Z s (Nat.sub (Nat.pow 2 s) 1)) (c 0) l (c 0) = pack (fun t =>
        ((140737488355328 - t.v.getD 8 0 - ((n0 + n1 + n2 + n3 : ℕ) : ℤ) * o1 - ((m + 1 : ℕ) : ℤ) * o2).toNat + (n0 * (t.kk 0 + o1).toNat + n1 * (t.kk 1 + o1).toNat
          + (n2 * (t.kk 2 + o1).toNat + n3 * (t.kk 3 + o1).toNat))) + run (fun a b => (t.zz a b + o2).toNat) (c 0) l (c 0)) A := by
      show C + ((n0 * pr D s (2 ^ s - 1) 0 0 + n1 * pr D s (2 ^ s - 1) 0 1) + (n2 * pr D s (2 ^ s - 1) 0 2 + n3 * pr D s (2 ^ s - 1) 0 3)) + run (pr Z s (2 ^ s - 1)) (c 0) l (c 0) = _
      rw [run_pack (g := fun a b t => (t.zz a b + o2).toNat) eZ (c4 0) (c4 0) hl4, eD 0 (by norm_num), eD 1 (by norm_num), eD 2 (by norm_num), eD 3 (by norm_num), eC]
      simp only [pack_mul, pack_add]
    rw [st, eH]
    refine pack_full fun t ht => ?_
    obtain ⟨⟨p1, p2⟩, p3⟩ := pt t ht
    have k0 (a) (ha : a < 4) : (((t.kk a + o1).toNat : ℕ) : ℤ) = t.kk a + o1 := Int.toNat_of_nonneg (p3 a ha).1.1
    have k1 (a) (ha : a < 4) := (p3 a ha).1.2
    have z0 : ∀ a < 4, ∀ b < 4, (((t.zz a b + o2).toNat : ℕ) : ℤ) = t.zz a b + o2 := fun a ha b hb => Int.toNat_of_nonneg ((p3 a ha).2 b hb).1
    have z1 : ∀ a < 4, ∀ b < 4, (t.zz a b + o2).toNat ≤ B2 := fun a ha b hb => by have := ((p3 a ha).2 b hb).2; have := z0 a ha b hb; omega
    have le := table_le (t := t) r hk o reg n rim three hL (P t ht) (tb t ht).1 (rot_ok (tb t ht).2 _) e
    have rc := run_cast z0 c c4 m 0
    rw [show 0 + 1 + m = m + 1 by omega, per, ← hl] at rc
    rw [sum_congr rfl fun i _ => show t.zz (c (0 + i)) (c (0 + i + 1)) = t.zz (c i) (c (i + 1)) by rw [Nat.zero_add]] at rc
    have rl := run_le z1 (c4 0) (c4 0) hl4
    rw [ll] at rl
    set rr := run (fun a b => (t.zz a b + o2).toNat) (c 0) l (c 0)
    have q1 := Int.toNat_of_nonneg p1
    have b0 := k1 0 (by norm_num); have b1 := k1 1 (by norm_num); have b2 := k1 2 (by norm_num); have b3 := k1 3 (by norm_num)
    have rl' : (rr : ℤ) ≤ ((m + 1 : ℕ) : ℤ) * B2 := by exact_mod_cast rl
    have m0 := mul_le_mul_of_nonneg_left b0 (Int.natCast_nonneg n0); have m1 := mul_le_mul_of_nonneg_left b1 (Int.natCast_nonneg n1)
    have m2 := mul_le_mul_of_nonneg_left b2 (Int.natCast_nonneg n2); have m3 := mul_le_mul_of_nonneg_left b3 (Int.natCast_nonneg n3)
    have e0 := k0 0 (by norm_num); have e1 := k0 1 (by norm_num); have e2 := k0 2 (by norm_num); have e3 := k0 3 (by norm_num)
    generalize (140737488355328 - t.v.getD 8 0 - ((n0 + n1 + n2 + n3 : ℕ) : ℤ) * o1 - ((m + 1 : ℕ) : ℤ) * o2).toNat = w at q1 ⊢
    generalize (t.kk 0 + o1).toNat = w0 at e0 ⊢
    generalize (t.kk 1 + o1).toNat = w1 at e1 ⊢
    generalize (t.kk 2 + o1).toNat = w2 at e2 ⊢
    generalize (t.kk 3 + o1).toNat = w3 at e3 ⊢
    constructor
    · zify; rw [q1, e0, e1, e2, e3, rc]; push_cast at le ⊢; linarith
    · zify; rw [q1, e0, e1, e2, e3]; push_cast at p2 rl' ⊢; linarith
  · -- the word is in the list
    obtain ⟨x, hx, y, hy, ey⟩ := hK _ q
    obtain ⟨y1, y2⟩ := mem_imgs hy
    have nm : nm4 (T.word h u) = l.foldl (fun P d => 4 * P + d) (c 0) := by
      rw [word]; unfold nm4; rw [nm4_map, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
    obtain ⟨-, q⟩ := nm4_inj y (T.word h u) 0 0 (by rw [y1, (gr x hx).1, word, List.length_map, List.length_cons, ll]) (fun p hp => (gr x hx).2 p (y2 p hp)) w4 (ey.trans nm.symm)
    exact ⟨x, hx, q ▸ hy⟩

end Tammes.Gate
