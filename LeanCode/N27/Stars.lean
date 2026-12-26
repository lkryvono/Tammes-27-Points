import N27.Star.Rows
import N27.Star.C00
import N27.Star.C01
import N27.Star.C02
import N27.Star.C03
import N27.Star.C04
import N27.Star.C05
import N27.Star.C06
import N27.Star.C07
import N27.Star.C08
import N27.Star.C09
import N27.Star.C10
import N27.Star.C11
import N27.Star.C12
import N27.Star.C13
import N27.Star.C14
import N27.Star.C17
import N27.Star.C18
import N27.Star.C19
import N27.Star.C20
import N27.Star.C21
import N27.Star.C22
import N27.Star.C26
import N27.Star.C27
import N27.Star.C28
import N27.Star.C29
import N27.Star.C30
import N27.Star.C31
import N27.Star.C36
import N27.Star.C37
import N27.Star.C38
import N27.Star.C39
import N27.Star.C40
import N27.Star.C46
import N27.Star.C47
import N27.Star.C48
import N27.Star.C49
import N27.Star.C57
import N27.Star.C58
import N27.Star.C59
import N27.Star.C68
import N27.GenAll

/-! # The prices of the stars for 27 points

`stars`: the classes that are searched; `none`: the prices exclude the other classes (written by work/e/star/genglue.py, data of X4). -/

set_option maxRecDepth 100000
noncomputable section
namespace N27
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas

theorem geo (Y : Fin 27 → V) (T : Atlas 27) (R g : Fin 27 → Fin 27 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

/-- the prices of the stars for the searched classes -/
theorem stars : Stars (Tammes.Star.Geo c0) where
  s00 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C00.fin Star.C00.words
  s01 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C01.fin Star.C01.words
  s02 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C02.fin Star.C02.words
  s03 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C03.fin Star.C03.words
  s04 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C04.fin Star.C04.words
  s08 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C08.fin Star.C08.words
  s09 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C09.fin Star.C09.words
  s10 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C10.fin Star.C10.words
  s11 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C11.fin Star.C11.words
  s12 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C12.fin Star.C12.words
  s17 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C17.fin Star.C17.words
  s18 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C18.fin Star.C18.words
  s19 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C19.fin Star.C19.words
  s20 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C20.fin Star.C20.words
  s21 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C21.fin Star.C21.words
  s26 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C26.fin Star.C26.words
  s27 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C27.fin Star.C27.words
  s28 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C28.fin Star.C28.words
  s29 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C29.fin Star.C29.words
  s30 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C30.fin Star.C30.words
  s37 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C37.fin Star.C37.words
  s38 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C38.fin Star.C38.words
  s39 := Tammes.Star.slack c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C39.fin Star.C39.words

/-- the prices of the stars exclude the other classes -/
theorem none : ∀ N ∈ rest, ∀ T : Atlas 27, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C05.fin rfl Star.C05.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C06.fin rfl Star.C06.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C07.fin rfl Star.C07.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C13.fin rfl Star.C13.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C14.fin rfl Star.C14.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 173749531) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C22.fin rfl Star.C22.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 260704422) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C31.fin rfl Star.C31.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 50849960) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C36.fin rfl Star.C36.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C40.fin rfl Star.C40.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 137804851) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C46.fin rfl Star.C46.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C47.fin rfl Star.C47.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C48.fin rfl Star.C48.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C49.fin rfl Star.C49.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 224759741) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C57.fin rfl Star.C57.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C58.fin rfl Star.C58.words r reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C59.fin rfl Star.C59.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 311714632) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 14905280) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one Star.rowsF Star.rowsG (by norm_num) Star.C68.fin rfl Star.C68.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 101860170) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one Star.rowsG (B := 0) (by decide +kernel) reg n G

end N27
end
