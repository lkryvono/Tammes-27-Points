import N27.GenF00
import N27.GenF01
import N27.GenF02
import N27.GenF03
import N27.GenF04
import N27.GenF08
import N27.GenF09
import N27.GenF10
import N27.GenF11
import N27.GenF12
import N27.GenF17
import N27.GenF18
import N27.GenF19
import N27.GenF20
import N27.GenF21
import N27.GenF26
import N27.GenF27
import N27.GenF28
import N27.GenF29
import N27.GenF30
import N27.GenF37
import N27.GenF38
import N27.GenF39
import N27.GenMaps
import Tammes.WideBridge

/-! # The search for 27 points, all classes together (written by work/C/genw/mkall27.py)

`P` is the hypothesis on the triangulation from which the prices of the stars and the prices of the colours follow. 23 of the 105 classes are searched, the prices of the stars exclude the
other 82. -/

noncomputable section
namespace N27
open Tammes Tammes.Wide Tammes.CertK Hull27

/-- the prices of the stars for the searched classes -/
structure Stars (P : Atlas 27 → Prop) : Prop where
  s00 : StarsP P C00.X0 [0, 12, 15, 0]
  s01 : StarsP P C01.X0 [0, 13, 13, 1]
  s02 : StarsP P C02.X0 [0, 14, 11, 2]
  s03 : StarsP P C03.X0 [0, 15, 9, 3]
  s04 : StarsP P C04.X0 [0, 16, 7, 4]
  s08 : StarsP P C08.X0 [1, 10, 16, 0]
  s09 : StarsP P C09.X0 [1, 11, 14, 1]
  s10 : StarsP P C10.X0 [1, 12, 12, 2]
  s11 : StarsP P C11.X0 [1, 13, 10, 3]
  s12 : StarsP P C12.X0 [1, 14, 8, 4]
  s17 : StarsP P C17.X0 [2, 8, 17, 0]
  s18 : StarsP P C18.X0 [2, 9, 15, 1]
  s19 : StarsP P C19.X0 [2, 10, 13, 2]
  s20 : StarsP P C20.X0 [2, 11, 11, 3]
  s21 : StarsP P C21.X0 [2, 12, 9, 4]
  s26 : StarsP P C26.X0 [3, 6, 18, 0]
  s27 : StarsP P C27.X0 [3, 7, 16, 1]
  s28 : StarsP P C28.X0 [3, 8, 14, 2]
  s29 : StarsP P C29.X0 [3, 9, 12, 3]
  s30 : StarsP P C30.X0 [3, 10, 10, 4]
  s37 : StarsP P C37.X0 [4, 5, 17, 1]
  s38 : StarsP P C38.X0 [4, 6, 15, 2]
  s39 : StarsP P C39.X0 [4, 7, 13, 3]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[0, 17, 5, 5], [0, 18, 3, 6], [0, 19, 1, 7], [1, 15, 6, 5], [1, 16, 4, 6], [1, 17, 2, 7], [1, 18, 0, 8], [2, 13, 7, 5], [2, 14, 5, 6], [2, 15, 3, 7], [2, 16, 1, 8], [3, 11, 8, 5], [3, 12, 6, 6], [3, 13, 4, 7], [3, 14, 2, 8], [3, 15, 0, 9], [4, 4, 19, 0], [4, 8, 11, 4], [4, 9, 9, 5], [4, 10, 7, 6], [4, 11, 5, 7], [4, 12, 3, 8], [4, 13, 1, 9], [5, 2, 20, 0], [5, 3, 18, 1], [5, 4, 16, 2], [5, 5, 14, 3], [5, 6, 12, 4], [5, 7, 10, 5], [5, 8, 8, 6], [5, 9, 6, 7], [5, 10, 4, 8], [5, 11, 2, 9], [5, 12, 0, 10], [6, 0, 21, 0], [6, 1, 19, 1], [6, 2, 17, 2], [6, 3, 15, 3], [6, 4, 13, 4], [6, 5, 11, 5], [6, 6, 9, 6], [6, 7, 7, 7], [6, 8, 5, 8], [6, 9, 3, 9], [6, 10, 1, 10], [7, 0, 18, 2], [7, 1, 16, 3], [7, 2, 14, 4], [7, 3, 12, 5], [7, 4, 10, 6], [7, 5, 8, 7], [7, 6, 6, 8], [7, 7, 4, 9], [7, 8, 2, 10], [7, 9, 0, 11], [8, 0, 15, 4], [8, 1, 13, 5], [8, 2, 11, 6], [8, 3, 9, 7], [8, 4, 7, 8], [8, 5, 5, 9], [8, 6, 3, 10], [8, 7, 1, 11], [9, 0, 12, 6], [9, 1, 10, 7], [9, 2, 8, 8], [9, 3, 6, 9], [9, 4, 4, 10], [9, 5, 2, 11], [9, 6, 0, 12], [10, 0, 9, 8], [10, 1, 7, 9], [10, 2, 5, 10], [10, 3, 3, 11], [10, 4, 1, 12], [11, 0, 6, 10], [11, 1, 4, 11], [11, 2, 2, 12], [11, 3, 0, 13], [12, 0, 3, 12], [12, 1, 1, 13], [13, 0, 0, 14]]
/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 15, 0], [0, 13, 13, 1], [0, 14, 11, 2], [0, 15, 9, 3], [0, 16, 7, 4], [1, 10, 16, 0], [1, 11, 14, 1], [1, 12, 12, 2], [1, 13, 10, 3], [1, 14, 8, 4], [2, 8, 17, 0], [2, 9, 15, 1], [2, 10, 13, 2], [2, 11, 11, 3], [2, 12, 9, 4], [3, 6, 18, 0], [3, 7, 16, 1], [3, 8, 14, 2], [3, 9, 12, 3], [3, 10, 10, 4], [4, 5, 17, 1], [4, 6, 15, 2], [4, 7, 13, 3]]

theorem classes_all : ∀ a b c d, a + b + c + d = 27 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 13 := by omega
  have hd : d ≤ 14 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 27 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide

section
variable {P : Atlas 27 → Prop} (hP : ∀ T, P T → Prices4 T gV (gM4 Q)) (st : Stars P)
include hP st
theorem searched_found : ∀ N ∈ searched, FoundP 27 HH nH P N := by
  intro N hN
  simp only [searched, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C00.search st.s00
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C01.search st.s01
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C02.search st.s02
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C03.search st.s03
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C04.search st.s04
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C08.search st.s08
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C09.search st.s09
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C10.search st.s10
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C11.search st.s11
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C12.search st.s12
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C17.search st.s17
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C18.search st.s18
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C19.search st.s19
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C20.search st.s20
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C21.search st.s21
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C26.search st.s26
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C27.search st.s27
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C28.search st.s28
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C29.search st.s29
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C30.search st.s30
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C37.search st.s37
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C38.search st.s38
  · exact foundP_of hP good sy hV rfl (by norm_num) (by norm_num) C39.search st.s39

/-- **The search**, from the prices of the stars (`st`, `no`) and of the colours (`hP`) -/
theorem search_of (no : ∀ N ∈ rest, ∀ T : Atlas 27, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → P T → False)
    (geo : ∀ (Y : Fin 27 → V) (T : Atlas 27) (R g : Fin 27 → Fin 27 → ℝ), Sep c0 Y → IsHull T c0 Y R g → Clique T → P T) : SSearchD c0 4 7 (faces :: left) := by
  intro Y T R g s H deg cl
  rw [← all_maps, maps_eq]
  refine foundP_all (L := searched ++ rest) (fun N hN => ?_) classes_all T H.sphere H.linked cl H.degsum deg (geo Y T R g s H cl)
  rcases List.mem_append.mp hN with h | h
  · exact searched_found hP st N h
  · exact foundP_empty (no N h)
end

end N27
end
