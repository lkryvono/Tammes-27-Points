module

public import Tammes.GenRootK
public import Tammes.FaceStarK

/-! # Which stars are possible at one marked vertex (worker B), `Init` only

The marked vertex has degree `k` (8, or 3); all others have degrees 4 to 7 (codes 0 to 3), `n0, n1, n2, n3` of them. For every price table `j` (label sets with own labels for the
neighbours of the marked vertex) the prices give `0 ≤ S j`, where `S j` is a constant of the numbers `n` and a sum over the pairs of consecutive letters of the word of the star.
All tables at the same time: lane `j` with 48 bits of the number `X` is `2 ^ 47 + S j`; a word is impossible if one of the bits 47 is missing. `walk` runs through all words whose first
letter is the least one; the words that remain must be in the list `R`. -/

@[expose] public noncomputable section
namespace Tammes.Gate
open Tammes.Gen (force marks goodR)
open Tammes.Star4 (pick)
set_option linter.unusedVariables false

/-- the entry of the pair `a b`; `s`: bits of one entry, `E = 2 ^ s - 1` -/
def pr (Z s E a b : Nat) : Nat := Nat.land (Nat.shiftRight Z (Nat.mul s (Nat.add (Nat.mul 4 a) b))) E
/-- after the last letter `a`; `f`: the first letter, `P`: number of the word, `K`: a bit for each word that may remain -/
def leaf (z : Nat → Nat → Nat) (H K f a X P : Nat) : Bool :=
  or (not (Nat.beq (Nat.land (Nat.add X (z a f)) H) H)) (Nat.beq (Nat.land (Nat.shiftRight K P) 1) 1)
/-- all words with `n` more letters -/
def walk (z : Nat → Nat → Nat) (H K f : Nat) (n : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (fun a X P _ _ _ _ => leaf z H K f a X P)
    (fun _ ih a X P => pick fun d n0 n1 n2 n3 => force (Nat.add X (z a d)) fun X => force (Nat.add (Nat.mul 4 P) d) fun P => ih d X P n0 n1 n2 n3) n
/-- no letters below `d` -/
def cut (d i n : Nat) : Nat := Bool.rec (motive := fun _ => Nat) n 0 (Nat.blt i d)
/-- the first letter is at least `lo` and is the least one -/
def first (z : Nat → Nat → Nat) (H K lo m X : Nat) : Nat → Nat → Nat → Nat → Bool :=
  pick fun f n0 n1 n2 n3 => or (Nat.blt f lo) (walk z H K f m f X f (cut f 0 n0) (cut f 1 n1) (cut f 2 n2) (cut f 3 n3))
/-- the constant of the numbers `n`; `D`: four entries with `s` bits -/
def start (C D s E n0 n1 n2 n3 : Nat) : Nat :=
  Nat.add C (Nat.add (Nat.add (Nat.mul n0 (pr D s E 0 0)) (Nat.mul n1 (pr D s E 0 1))) (Nat.add (Nat.mul n2 (pr D s E 0 2)) (Nat.mul n3 (pr D s E 0 3))))
/-- **the gate**: `m + 1` letters -/
def gate (C D Z H s lo m : Nat) (R : List (List Nat)) (n0 n1 n2 n3 : Nat) : Bool :=
  force (Nat.sub (Nat.pow 2 s) 1) fun E => and (goodR R (Nat.succ m)) (marks (Nat.succ m) (Nat.pow 4 m) R 0 fun K =>
    force (start C D s E n0 n1 n2 n3) fun X => first (pr Z s E) H K lo m X n0 n1 n2 n3)

/-! ### The numbers of one table -/
/-- `v`: lower bounds of the weights for the labels `4 .. 7`, `14 .. 17` and the marked vertex; `p`, `u`: payments of a corner at a vertex apart from, next to the marked one;
`z`: payment for two consecutive neighbours; `Q`: the prices of the tiles, 729 fields of 32 bits with `- M` -/
structure Tab where
  v : List Int
  p : List Int
  u : List Int
  z : List Int
  Q : Nat
/-- place of a label; the marked vertex has the label `k0` -/
def pl (k0 l : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.mod (Bool.rec (motive := fun _ => Nat) (Nat.sub l 4) (Nat.sub l 10) (Nat.ble 10 l)) 8) 8 (Nat.beq l k0)
def Tab.V (t : Tab) (k0 l : Nat) : Int := t.v.getD (pl k0 l) 0
def fq (Q i j k : Nat) : Nat := Nat.land (Nat.shiftRight Q (Nat.mul 32 (Nat.add (Nat.mul 81 i) (Nat.add (Nat.mul 9 j) k)))) 4294967295
def Tab.M (t : Tab) (k0 i j k : Nat) : Int := Int.neg (Int.ofNat (fq t.Q (pl k0 i) (pl k0 j) (pl k0 k)))
/-- the prices do not change if the corners are turned -/
def Tab.rot (t : Tab) : Bool := (List.range 9).all fun i => (List.range 9).all fun j => (List.range 9).all fun k => Nat.beq (fq t.Q j k i) (fq t.Q i j k)
/-- the payments of the three corners of a tile are at least its price -/
def Tab.ok (t : Tab) : Bool :=
  (List.range 4).all fun a => (List.range 4).all fun b => and (Nat.beq (fq t.Q 8 (4 + a) (4 + b)) (fq t.Q 8 (4 + b) (4 + a))) ((List.range 4).all fun c =>
    and (decide (-(Int.ofNat (fq t.Q a b c)) ≤ t.p.getD a 0 + t.p.getD b 0 + t.p.getD c 0))
      (and (decide (-(Int.ofNat (fq t.Q (4 + a) b c)) ≤ t.u.getD a 0 + t.p.getD b 0 + t.p.getD c 0))
        (decide (-(Int.ofNat (fq t.Q (4 + a) (4 + b) c)) - Int.ofNat (fq t.Q 8 (4 + a) (4 + b)) ≤ t.z.getD (4 * a + b) 0 + t.p.getD c 0))))
/-- the part of the pair `a b` in `S` -/
def Tab.zz (t : Tab) (a b : Nat) : Int := t.z.getD (4 * a + b) 0 + a * t.u.getD a 0 - t.v.getD (4 + a) 0 - (a + 4 : Nat) * t.p.getD a 0 + t.v.getD a 0
/-- the part of one vertex with the code `a` -/
def Tab.kk (t : Tab) (a : Nat) : Int := (a + 4 : Nat) * t.p.getD a 0 - t.v.getD a 0
/-- one number for all tables, 48 bits for each -/
def pack (f : Tab → Nat) : List Tab → Nat := List.foldr (fun t A => Nat.add (f t) (Nat.mul 281474976710656 A)) 0
/-- the numbers `C`, `D`, `Z`, `H` belong to the tables; `o1`, `o2`: offsets, `B1`, `B2`: bounds; `nv - 1 = N` other vertices, `m + 1` letters -/
def packOK (T : List Tab) (C D Z H s o1 o2 B1 B2 N m : Nat) : Bool :=
  let E := 2 ^ s - 1
  let c (t : Tab) : Int := 140737488355328 - t.v.getD 8 0 - N * o1 - (m + 1 : Nat) * o2
  and (T.all fun t => and (decide (0 ≤ c t ∧ c t + N * B1 + (m + 1 : Nat) * B2 < 281474976710656)) ((List.range 4).all fun a =>
      and (decide (0 ≤ t.kk a + o1 ∧ t.kk a + o1 ≤ B1)) ((List.range 4).all fun b => decide (0 ≤ t.zz a b + o2 ∧ t.zz a b + o2 ≤ B2))))
    (and (and (Nat.beq C (pack (fun t => (c t).toNat) T)) (Nat.beq H (pack (fun _ => 140737488355328) T))) ((List.range 4).all fun a =>
      and (Nat.beq (pr D s E 0 a) (pack (fun t => (t.kk a + o1).toNat) T)) ((List.range 4).all fun b => Nat.beq (pr Z s E a b) (pack (fun t => (t.zz a b + o2).toNat) T))))

end Tammes.Gate
