import Tammes.GenGate
import Tammes.GenFound

/-! # The words of the star of the marked vertex, from tables with their weights (worker B)

`GT`: the weights of one table (`Hub.of`, worker E) and its numbers (`Tab`). `prices_tabs`: tile bounds give `PricesHub` for every table. `coverG`: one kernel evaluation of the gate for
every class; `words_ok`: the word of the marked vertex is in the list of its class. -/

noncomputable section
namespace Tammes.Gate
open Finset Hull27 CertK Tammes.Gen

/-- `w`, `e`: weights and coefficients for `Hub.of`; `t`: the numbers -/
structure GT where
  w : List (ℕ × ℤ)
  e : List (ℕ × ℕ × ℕ × ℤ)
  t : Tab
namespace GT
def hub (x : GT) : Hub := .of x.w x.e
def chk (k0 : ℕ) (L : List ℕ) (x : GT) : Bool := x.hub.symOK (x.t.M k0) (x.t.V k0) k0 L && (x.t.ok && x.t.rot)
def rows (k0 : ℕ) (L : List ℕ) (x : GT) : List Row := x.hub.rows (x.t.M k0) k0 L
end GT

/-- the property of a table that the gate needs -/
def Good {nv : ℕ} (T : Atlas nv) (h : Fin nv) (k0 : ℕ) (L : List ℕ) (t : Tab) : Prop := (t.ok = true ∧ t.rot = true) ∧ PricesHub T h k0 L (t.V k0) (t.M k0)

section tabs
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {Y : Fin nv → V} {R g : Fin nv → Fin nv → ℝ} {h : Fin nv} {k0 : ℕ} {L : List ℕ} {A : List GT}

theorem prices_tabs (r : T.Regular) (H : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (k10 : k0 < 10)
    (rim : ∀ x u, T.edge h x → T.edge h u → T.edge x u → T.turn x u = h ∨ T.turn u x = h) (three : ∀ x u y, T.Tri x u y → ¬(T.edge h x ∧ T.edge h u ∧ T.edge h y))
    (ok : A.all (GT.chk k0 L) = true) (rows : ∀ w ∈ A.flatMap (GT.rows k0 L), Holds c0 w) : ∀ t ∈ A.map GT.t, Good T h k0 L t := by
  intro t ht
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
  have o := List.all_eq_true.mp ok x hx
  unfold GT.chk at o
  rw [Bool.and_eq_true, Bool.and_eq_true] at o
  exact ⟨o.2, Hub.prices rfl (Hub.of_sym ..) r H s h1 k10 rim three o.1 fun w hw => rows w (List.mem_flatMap.mpr ⟨x, hx, hw⟩)⟩
end tabs

/-- if every 3-cycle is a tile, an edge between two neighbours of `h` lies in a tile of `h` -/
theorem rim_clique {nv : ℕ} {T : Atlas nv} (r : T.Regular) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) {h : Fin nv} (x u : Fin nv)
    (a : T.edge h x) (b : T.edge h u) (e : T.edge x u) : T.turn x u = h ∨ T.turn u x = h := by
  rcases cl h x u a e (r.rev b) with t | t
  · exact Or.inl t.b.next
  · exact Or.inr t.a.next
theorem three_clique {nv : ℕ} {T : Atlas nv} (r : T.Regular) (d4 : ∀ v, 4 ≤ (T.nbr v).card)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) {h : Fin nv} (x u y : Fin nv) (t : T.Tri x u y) :
    ¬(T.edge h x ∧ T.edge h u ∧ T.edge h y) := fun e => by
  have a := (rim_clique r cl x u e.1 e.2.1 t.xu).resolve_left (by rw [t.a.next]; exact (r.ne e.2.2).symm)
  have b := (rim_clique r cl u y e.2.1 e.2.2 t.uy).resolve_left (by rw [t.b.next]; exact (r.ne e.1).symm)
  have := r.two_rims t a b
  have := d4 u
  omega

theorem labs8 {nv : ℕ} {T : Atlas nv} {h : Fin nv} {k0 : ℕ} (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (v : Fin nv) (hv : v ≠ h) :
    lb T h k0 v ∈ [4, 5, 6, 7, 14, 15, 16, 17] := by
  have := reg v hv
  unfold lb hubLab
  rw [if_neg hv]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> omega

theorem labs5 {nv : ℕ} {T : Atlas nv} {h : Fin nv} {k0 : ℕ} (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (h5 : ∀ v, T.edge h v → 5 ≤ (T.nbr v).card)
    (v : Fin nv) (hv : v ≠ h) : lb T h k0 v ∈ [4, 5, 6, 7, 15, 16, 17] := by
  have := reg v hv
  unfold lb hubLab
  rw [if_neg hv]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split_ifs with e
  · have := h5 v e; omega
  · omega

/-- the list of the class `n` -/
def fnd : List (List ℕ × List (List ℕ)) → List ℕ → List (List ℕ)
  | [], _ => []
  | (a, R) :: K, n => if a = n then R else fnd K n
theorem fnd_mem {K : List (List ℕ × List (List ℕ))} {n x : List ℕ} (h : x ∈ fnd K n) : (n, fnd K n) ∈ K := by
  induction K with
  | nil => simp [fnd] at h
  | cons a K ih =>
    obtain ⟨a, R⟩ := a
    unfold fnd at h ⊢
    split_ifs at h ⊢ with e
    · subst e; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- the gate for the classes with `n3` vertices of degree 7; `N`: number of the vertices without the marked one, `S`: the sum of `degree - 4` over them -/
def coverG (C D Z H s lo m N S : ℕ) (K : List (List ℕ × List (List ℕ))) (n3 : ℕ) : Bool :=
  (List.range (S / 2 + 1)).all fun n2 => let n1 := S - 3 * n3 - 2 * n2
    !(Nat.ble (3 * n3 + 2 * n2) S && Nat.ble (n1 + n2 + n3) N) || gate C D Z H s lo m (fnd K [N - (n1 + n2 + n3), n1, n2, n3]) (N - (n1 + n2 + n3)) n1 n2 n3

theorem words_ok {nv : ℕ} {T : Atlas nv} {h : Fin nv} {A : List Tab} {C D Z H s lo o1 o2 B1 B2 m N S : ℕ} {K : List (List ℕ × List (List ℕ))} (r : T.Regular)
    (hN : nv = N + 1) (hS : 6 * N = 6 + (m + 1) + 4 * N + S) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv)
    (hk : (T.nbr h).card = m + 1) (o : Own (m + 1))
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (low : ∀ x, T.edge h x → 4 + lo ≤ (T.nbr x).card)
    (rim : ∀ x u, T.edge h x → T.edge h u → T.edge x u → T.turn x u = h ∨ T.turn u x = h) (three : ∀ x u y, T.Tri x u y → ¬(T.edge h x ∧ T.edge h u ∧ T.edge h y))
    (pk : packOK A C D Z H s o1 o2 B1 B2 N m = true) {L : List ℕ} (hL : ∀ v, v ≠ h → lb T h (m + 1) v ∈ L) (P : ∀ t ∈ A, Good T h (m + 1) L t)
    (g : ∀ n3, n3 ≤ S / 3 → coverG C D Z H s lo m N S K n3 = true) :
    ∃ n R, (n, R) ∈ K ∧ Counts T n ∧ ∃ u, T.edge h u ∧ ∃ x ∈ R, T.word h u ∈ imgs x := by
  classical
  set f : ℕ → ℕ := fun k => (univ.filter fun v => (T.nbr v).card = k).card with hf
  have cnt : Counts T [f 4, f 5, f 6, f 7] := fun k h4 h7 => by
    obtain rfl | rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals rfl
  have hh : ∀ d, 4 ≤ d → d ≤ 7 → (T.nbr h).card ≠ d := fun d h4 h7 e => by unfold Own at o; omega
  have s1 := sum_others cnt hh reg (fun _ => 1)
  have s2 := sum_others cnt hh reg (fun d => (d : ℤ))
  rw [sum_const, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hN, Nat.add_sub_cancel] at s1
  have s3 := add_sum_erase univ (fun v => ((T.nbr v).card : ℤ)) (mem_univ h)
  have d' : (∑ v, ((T.nbr v).card : ℤ)) + 12 = 6 * nv := by exact_mod_cast deg
  rw [s2, hk] at s3
  have e1 : f 4 + f 5 + f 6 + f 7 = N := by omega
  have e2 : f 5 + 2 * f 6 + 3 * f 7 = S := by omega
  have G := g (f 7) (by omega)
  unfold coverG at G
  have G := List.all_eq_true.mp G (f 6) (List.mem_range.mpr (by omega))
  simp only at G
  rw [show S - 3 * f 7 - 2 * f 6 = f 5 by omega, show N - (f 5 + f 6 + f 7) = f 4 by omega, show Nat.ble (3 * f 7 + 2 * f 6) S = true from Nat.ble_eq.mpr (by omega),
    show Nat.ble (f 5 + f 6 + f 7) N = true from Nat.ble_eq.mpr (by omega)] at G
  have G : gate C D Z H s lo m (fnd K [f 4, f 5, f 6, f 7]) (f 4) (f 5) (f 6) (f 7) = true := G
  obtain ⟨u, hu, x, hx, w⟩ := gate_ok r hk o reg cnt low rim three (e1 ▸ pk) (fun t ht => (P t ht).1) hL (fun t ht => (P t ht).2) G
  exact ⟨_, _, fnd_mem hx, cnt, u, hu, x, hx, w⟩

end Tammes.Gate
