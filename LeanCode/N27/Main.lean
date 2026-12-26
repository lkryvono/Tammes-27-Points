import Tammes.MainCases
import Tammes.GeoMain
import N27.Ref
import N27.Base

/-! # 27 points: the main theorem from the open statements

`Rest27`: what has to be proved. The existence of the reference is in N27/Ref.lean. -/

namespace N27
open Tammes Hull27
open scoped RealInnerProductSpace

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest27 (left : List (List (Triple 27))) (del : ℝ) : Prop where
  /-- no 28 points -/
  none : SNone 28 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 758389210776678 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness -/
  unique : ∀ (c : ℝ) (X : Fin 27 → V), IsX c X → SUnique c X edges faces prod del

/-- **The main theorem from the open statements.** -/
theorem Rest27.tammes27 {left : List (List (Triple 27))} {del : ℝ} (H : Rest27 left del) : Tammes27 := by
  refine tammes27_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 758389210776678 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := fun Y => Congruent Y X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        exact H.unique c X h Y s n) fun _ _ h => h.of_comp
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N27
#print axioms N27.Rest27.tammes27
