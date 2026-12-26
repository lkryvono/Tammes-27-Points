import N27.GenAll
import N27.Opp

/-! # The search for 27 points

`search_geo`: every hull whose degrees are 4 to 7 is one of the triangulations of the list, or its mirror image is. What is still a hypothesis are the prices of the stars, for an arbitrary property `G` of
the triangulation that every hull without separating triangles has. -/

set_option maxRecDepth 20000
noncomputable section
namespace N27
open Tammes Tammes.Wide Tammes.CertK Hull27

theorem gV_eq : Opp.V = gV := rfl
theorem Q_eq : Opp.Q = Q := by decide +kernel
/-- the prices of the colours -/
theorem colours {Y : Fin 27 → V} {T : Atlas 27} {R g : Fin 27 → Fin 27 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) : Prices4 T gV (gM4 Q) := by
  have := Opp.prices H s; rwa [gV_eq, Q_eq] at this

theorem _root_.Tammes.Wide.StarsP.mono {nv : ℕ} {P P' : Atlas nv → Prop} {C : Cls} {N : List ℕ} (h : StarsP P C N) (i : ∀ T, P' T → P T) : StarsP P' C N :=
  fun T r reg n p => h T r reg n (i T p)
theorem Stars.mono {P P' : Atlas 27 → Prop} (h : Stars P) (i : ∀ T, P' T → P T) : Stars P' where
  s00 := h.s00.mono i
  s01 := h.s01.mono i
  s02 := h.s02.mono i
  s03 := h.s03.mono i
  s04 := h.s04.mono i
  s08 := h.s08.mono i
  s09 := h.s09.mono i
  s10 := h.s10.mono i
  s11 := h.s11.mono i
  s12 := h.s12.mono i
  s17 := h.s17.mono i
  s18 := h.s18.mono i
  s19 := h.s19.mono i
  s20 := h.s20.mono i
  s21 := h.s21.mono i
  s26 := h.s26.mono i
  s27 := h.s27.mono i
  s28 := h.s28.mono i
  s29 := h.s29.mono i
  s30 := h.s30.mono i
  s37 := h.s37.mono i
  s38 := h.s38.mono i
  s39 := h.s39.mono i

/-- **The search**, from the prices of the stars -/
theorem search_geo {G : Atlas 27 → Prop} (st : Stars G)
    (no : ∀ N ∈ rest, ∀ T : Atlas 27, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → G T → False)
    (geo : ∀ (Y : Fin 27 → V) (T : Atlas 27) (R g : Fin 27 → Fin 27 → ℝ), Sep c0 Y → IsHull T c0 Y R g → Clique T → G T) : SSearchD c0 4 7 (faces :: left) :=
  search_of (P := fun T => G T ∧ Prices4 T gV (gM4 Q)) (fun _ h => h.2) (st.mono fun _ h => h.1) (fun N hN T r reg n h => no N hN T r reg n h.1)
    fun Y T R g s H cl => ⟨geo Y T R g s H cl, colours H s⟩

end N27
end
