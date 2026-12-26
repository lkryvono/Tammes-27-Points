import N27.GenAll8
import N27.GenMaps8
import N27.GenPrices
import N27.Gate8
import Tammes.MainDeg
import N27.Opp
import Tammes.WideBridge
import Tammes.WideColF

/-! # The search for 27 points: a hull with one vertex of degree 8 is one of the maps `left8`, or its mirror image is (written by work/C/genw/mkw8f.py) -/

set_option maxRecDepth 20000
noncomputable section
namespace N27
open Tammes Tammes.Wide Tammes.CertK Hull27 Hull27.Atlas

theorem roots8_eq : roots8 = [([0, 14, 12, 0], E00.R), ([1, 12, 13, 0], E01.R), ([2, 10, 14, 0], E02.R), ([3, 8, 15, 0], E03.R)] := by decide +kernel
theorem shuts8 : ∀ p ∈ roots8, WideW.Shuts8 27 J8 [p.1.getD 0 0, p.1.getD 1 0, p.1.getD 2 0, p.1.getD 3 0 + 1] p.2 := by
  rw [roots8_eq]; intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  exacts [E00.shuts, E01.shuts, E02.shuts, E03.shuts]
/-- every map has 150 different darts with labels in `1 .. 27` -/
theorem good8W : goodHulls 27 HH8 nH8 0 = true := by decide +kernel
theorem len8 : ∀ p ∈ roots8, p.1.length = 4 := by rw [roots8_eq]; decide +kernel

/-- **The search from a vertex of degree 8** -/
theorem search8h {Y : Fin 27 → V} {T : Atlas 27} {R g : Fin 27 → Fin 27 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) (cl : Clique T) {h : Fin 27} (h8 : (T.nbr h).card = 8)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) : ∃ l ∈ left8, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨n, W, hW, cn, u, e, x, hx, hu⟩ := words8 H s cl h8 reg
  have sh := shuts8 _ hW
  have ln := len8 _ hW
  obtain ⟨n0, n1, n2, n3, rfl⟩ : ∃ a b c d, n = [a, b, c, d] := by
    match n, ln with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have r := H.sphere.toRegular
  have pr : Prices4 T gV (gM4 Q) := by
    have e1 : Opp.V = gV := rfl
    have e2 : Opp.Q = Q := by decide +kernel
    have := Opp.prices H s; rwa [e1, e2] at this
  show ∃ l ∈ Gen.mapsFrom _ HH8 0 nH8, _
  rw [maps_eq]
  exact found8 good8W (by norm_num) (by norm_num) sh H.sphere H.linked cl H.degsum h8 reg cn (colG_ok (by norm_num) r sy hV pr)
    (colG_ok (by norm_num) (flip_regular r r.pure) sy hV (prices_flip r sy pr)) ⟨u, e, x, hx, hu⟩

/-- the same as a statement for the assembly (Tammes/MainDeg.lean) -/
theorem search8 : SSearch8 c0 left8 := fun _ _ _ _ s H cl _ h8 d => search8h H s cl h8 d

end N27
