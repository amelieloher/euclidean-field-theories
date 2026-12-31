module

public import SigmaModel.Defs.Screen.Profiles
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Nested cells for ScreenAmplitude

The amplitudes in e.scr.amplitude (L6003–L6009) use the lower corners of
successive cells in the forward chart.
-/

public section

namespace SigmaModel.ScreenAmplitude

private def chart {t w : ℕ} (a : Site t w) (i j : ℕ) : Site t w :=
  a + ((i : ZMod t), (j : ZMod w))

private theorem mem_chart {t w S : ℕ} {a x : Site t w} :
    x ∈ square a S ↔ ∃ i < S, ∃ j < S, x = chart a i j := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

private theorem chart_val {p S i : ℕ} (hp : p = 0 ∨ max 3 (S + 2) ≤ p) (hi : i < S) :
    ((i : ZMod p)).val = i := by
  rcases hp with rfl | hp
  · exact Int.natAbs_natCast i
  · exact ZMod.val_natCast_of_lt (by omega)

private def corner {t w : ℕ} (a : Site t w) (s : ℕ) (x : Site t w) : Site t w :=
  chart a ((x.1 - a.1).val / s * s) ((x.2 - a.2).val / s * s)

private theorem corner_chart {t w S s i j : ℕ} (hb : IsScreenBox t w S)
    (a : Site t w) (hi : i < S) (hj : j < S) :
    corner a s (chart a i j) = chart a (i / s * s) (j / s * s) := by
  simp only [corner, chart, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
    chart_val hb.2.1 hi, chart_val hb.2.2 hj]

private theorem offset_lt {S s i r : ℕ} (hd : s ∣ S) (hi : i < S) (hr : r < s) :
    i / s * s + r < S := by
  obtain ⟨m, rfl⟩ := hd
  calc
    _ < i / s * s + s := Nat.add_lt_add_left hr _
    _ = s * (i / s + 1) := by rw [Nat.mul_succ, Nat.mul_comm s (i / s)]
    _ ≤ s * m := Nat.mul_le_mul_left s (Nat.div_lt_of_lt_mul hi)

private theorem chart_add {t w : ℕ} (a : Site t w) (i j r u : ℕ) :
    chart (chart a i j) r u = chart a (i + r) (j + u) := by
  simp only [chart, Nat.cast_add, add_assoc, Prod.mk_add_mk]

private theorem cell_coordinates {t w S s : ℕ} (hb : IsScreenBox t w S)
    {a x y : Site t w} (hs : 0 < s) (hd : s ∣ S) (hx : x ∈ square a S) :
    y ∈ costCell a s x ↔
      ∃ r < S, ∃ u < S, y = chart a r u ∧
        r / s = (x.1 - a.1).val / s ∧ u / s = (x.2 - a.2).val / s := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  change y ∈ square (corner a s (chart a i j)) s ↔ _
  rw [corner_chart hb a hi hj, mem_chart]
  simp only [chart, Prod.fst_add, Prod.snd_add, add_sub_cancel_left,
    chart_val hb.2.1 hi, chart_val hb.2.2 hj]
  change (∃ p < s, ∃ q < s, y = chart (chart a (i / s * s) (j / s * s)) p q) ↔
    ∃ r < S, ∃ u < S, y = chart a r u ∧ r / s = i / s ∧ u / s = j / s
  simp only [chart_add]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    refine ⟨_, offset_lt hd hi hp, _, offset_lt hd hj hq, rfl, ?_, ?_⟩
    · rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hp, add_zero]
    · rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hq, add_zero]
  · rintro ⟨r, _, u, _, rfl, er, eu⟩
    exact ⟨r % s, Nat.mod_lt _ hs, u % s, Nat.mod_lt _ hs, by
      rw [← er, ← eu, Nat.div_add_mod', Nat.div_add_mod']⟩

private theorem cell_facts {t w S s : ℕ} (hb : IsScreenBox t w S)
    {a x : Site t w} (hs : 0 < s) (hd : s ∣ S) (hx : x ∈ square a S) :
    x ∈ costCell a s x ∧ costCell a s x ⊆ square a S ∧
      ∀ y ∈ costCell a s x, ∀ c, corner a (s * c) y = corner a (s * c) x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  have he₁ : ((chart a i j).1 - a.1).val = i := by
    simp [chart, chart_val hb.2.1 hi]
  have he₂ : ((chart a i j).2 - a.2).val = j := by
    simp [chart, chart_val hb.2.2 hj]
  have hc (y : Site t w) := cell_coordinates hb hs hd hx (y := y)
  simp only [he₁, he₂] at hc
  refine ⟨(hc _).2 ⟨i, hi, j, hj, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨r, hr, u, hu, rfl, _, _⟩ := (hc y).1 hy
    exact mem_chart.mpr ⟨r, hr, u, hu, rfl⟩
  · intro y hy c
    obtain ⟨r, hr, u, hu, rfl, er, eu⟩ := (hc y).1 hy
    rw [corner_chart hb a hr hu, corner_chart hb a hi hj]
    simp only [← Nat.div_div_eq_div_mul, er, eu]

private theorem corner_mem {t w s : ℕ} (a : Site t w) (x : Site t w) (hs : 0 < s) :
    corner a s x ∈ costCell a s x :=
  mem_chart.mpr ⟨0, hs, 0, hs, by
    have hz : chart (corner a s x) 0 0 = corner a s x := by simp [chart]
    exact hz.symm⟩

private theorem chart_inj {t w S i j r u : ℕ} (hb : IsScreenBox t w S) (a : Site t w)
    (hi : i < S) (hj : j < S) (hr : r < S) (hu : u < S)
    (h : chart a i j = chart a r u) : i = r ∧ j = u := by
  have e₁ := congrArg (fun x : Site t w => (x.1 - a.1).val) h
  have e₂ := congrArg (fun x : Site t w => (x.2 - a.2).val) h
  exact ⟨by simpa [chart, chart_val hb.2.1 hi, chart_val hb.2.1 hr] using e₁,
    by simpa [chart, chart_val hb.2.2 hj, chart_val hb.2.2 hu] using e₂⟩

private theorem square_box_of_le {t w S s : ℕ} (hb : IsScreenBox t w S)
    (hs : 0 < s) (h : s ≤ S) : IsScreenBox t w s := by
  refine ⟨hs, hb.2.1.imp_right ?_, hb.2.2.imp_right ?_⟩ <;> omega

private theorem edge_distance {t w : ℕ} (x y : Site t w) (i : Fin 2)
    (h : y = x + step t w i) (hne : x ≠ y) : siteDist x y = 1 := by
  have he : siteDist x y ≤ 1 := h ▸ Bg.PathGeometry.dist_step_le (x, i)
  exact (Nat.le_antisymm he) (Nat.one_le_iff_ne_zero.mpr
    (fun hz => hne ((Bg.PathGeometry.dist_zero_iff _ _).mp hz)))

private theorem along_path {t w : ℕ} (g : Site t w → ℝ) (p : ℕ → Site t w)
    (D : ℝ) (m : ℕ) (h : ∀ i < m, |g (p (i + 1)) - g (p i)| ≤ D) :
    |g (p m) - g (p 0)| ≤ (m : ℝ) * D := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = |(g (p (m + 1)) - g (p m)) + (g (p m) - g (p 0))| := by ring_nf
      _ ≤ |g (p (m + 1)) - g (p m)| + |g (p m) - g (p 0)| := abs_add_le ..
      _ ≤ D + (m : ℝ) * D := add_le_add (h m (by omega)) (ih fun i hi => h i (by omega))
      _ = _ := by push_cast; ring

private theorem square_corner_bound {t w s : ℕ} (hb : IsScreenBox t w s)
    (b : Site t w) (g : Site t w → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x ∈ square b s, ∀ y ∈ square b s, siteDist x y = 1 → |g x - g y| ≤ D)
    {x : Site t w} (hx : x ∈ square b s) : |g x - g b| ≤ 2 * (s : ℝ) * D := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  have hmem (r u : ℕ) (hr : r < s) (hu : u < s) :
      chart b r u ∈ square b s := mem_chart.mpr ⟨r, hr, u, hu, rfl⟩
  have h0 := hb.1
  have hrow := along_path g (fun r => chart b r 0) D i (fun r hr => by
    have he : chart b (r + 1) 0 = chart b r 0 + step t w 0 := by
      simpa [step, chart] using (chart_add b r 0 1 0).symm
    have hn : chart b r 0 ≠ chart b (r + 1) 0 :=
      fun e => by have := (chart_inj hb b (by omega) h0 (by omega) h0 e).1; omega
    rw [abs_sub_comm]
    exact h _ (hmem _ _ (by omega) h0) _ (hmem _ _ (by omega) h0) (edge_distance _ _ 0 he hn))
  have hcol := along_path g (fun u => chart b i u) D j (fun u hu => by
    have he : chart b i (u + 1) = chart b i u + step t w 1 := by
      simpa [step, chart] using (chart_add b i u 0 1).symm
    have hn : chart b i u ≠ chart b i (u + 1) :=
      fun e => by have := (chart_inj hb b hi (by omega) hi (by omega) e).2; omega
    rw [abs_sub_comm]
    exact h _ (hmem _ _ hi (by omega)) _ (hmem _ _ hi (by omega)) (edge_distance _ _ 1 he hn))
  have hb0 : chart b 0 0 = b := by simp [chart]
  calc
    _ = |(g (chart b i j) - g (chart b i 0)) + (g (chart b i 0) - g (chart b 0 0))| := by
      rw [hb0]
      ring_nf
    _ ≤ |g (chart b i j) - g (chart b i 0)| + |g (chart b i 0) - g (chart b 0 0)| :=
      abs_add_le ..
    _ ≤ (j : ℝ) * D + (i : ℝ) * D := add_le_add hcol hrow
    _ ≤ _ := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + i ≤ 2 * s by omega)) hD

private theorem cell_eq_of_mem {t w S s : ℕ} (hb : IsScreenBox t w S)
    {a x y : Site t w} (hs : 0 < s) (hd : s ∣ S) (hx : x ∈ square a S)
    (hy : y ∈ costCell a s x) : costCell a s y = costCell a s x := by
  have h := (cell_facts hb hs hd hx).2.2 y hy 1
  change square (corner a s y) s = square (corner a s x) s
  simpa only [mul_one] using congrArg (fun b => square b s) h

private theorem cell_nested {t w S s m : ℕ} (hb : IsScreenBox t w S)
    {a x : Site t w} (hs : 0 < s) (hm : 0 < m) (hd : m ∣ S) (hd' : s ∣ m)
    (hx : x ∈ square a S) : costCell a s x ⊆ costCell a m x := by
  intro y hy
  have he := (cell_facts hb hs (hd'.trans hd) hx).2.2 y hy
  have hds := hd'.trans hd
  obtain ⟨c, hc⟩ := hd'
  have hsame : costCell a m y = costCell a m x := by
    exact congrArg (fun b => square b m) (hc ▸ he c)
  have hyX := (cell_facts hb hs hds hx).2.1 hy
  exact hsame ▸ (cell_facts hb hm hd hyX).1

theorem selected_union {t w S r : ℕ} (hb : IsScreenBox t w S)
    {a : Site t w} {T : Finset (Finset (Site t w))} (hr : 0 < r) (hrS : r ∣ S)
    (hT : T ⊆ screenTiles (square a S) a r) :
    let U := T.biUnion id
    U ⊆ square a S ∧ ∀ x ∈ U, costCell a r x ⊆ U := by
  classical
  have h (x : Site t w) (hx : x ∈ T.biUnion id) :
      ∃ E ∈ T, x ∈ E ∧ E ⊆ square a S ∧ costCell a r x = E := by
    obtain ⟨E, hE, hxE⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hT hE)
    exact ⟨_, hE, hxE, (cell_facts hb hr hrS hz).2.1, cell_eq_of_mem hb hr hrS hz hxE⟩
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨E, _, hxE, hEX, _⟩ := h x hx
    exact hEX hxE
  · obtain ⟨E, hET, _, _, he⟩ := h x hx
    exact Finset.mem_biUnion.mpr ⟨E, hET, he ▸ hy⟩

noncomputable def selected_cells {t w : ℕ} (X : Finset (Site t w)) (a : Site t w) (s : ℕ)
    (U : Finset (Site t w)) : Finset (Finset (Site t w)) :=
  (screenTiles X a s).filter fun E => E ⊆ U

theorem selected_cell_properties {t w S r s : ℕ} (hb : IsScreenBox t w S)
    {a : Site t w} {U : Finset (Site t w)} (hs : 0 < s) (hr : 0 < r) (hrS : r ∣ S) (hsr : s ∣ r)
    (hUX : U ⊆ square a S) (hU : ∀ x ∈ U, costCell a r x ⊆ U) :
    let F := selected_cells (square a S) a s U
    (∀ E ∈ F, ∃ b ∈ square a S, E = square b s ∧ b ∈ E ∧ E ⊆ U) ∧
      (↑F : Set (Finset (Site t w))).PairwiseDisjoint id ∧ F.biUnion id = U := by
  classical
  dsimp only
  have hd := hsr.trans hrS
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨hz, hsub⟩ := Finset.mem_filter.mp hE
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hcorner := corner_mem a x hs
    exact ⟨_, (cell_facts hb hs hd hx).2.1 hcorner, rfl, hcorner, hsub⟩
  · intro E hE E' hE' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hE).1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hE').1
    exact Finset.disjoint_left.mpr fun z hz hzy => hne
      ((cell_eq_of_mem hb hs hd hx hz).symm.trans (cell_eq_of_mem hb hs hd hy hzy))
  · ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨E, hE, hx⟩
      exact (Finset.mem_filter.mp hE).2 hx
    · intro hx
      exact ⟨costCell a s x, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hUX hx, rfl⟩,
          (cell_nested hb hs hr hrS hsr (hUX hx)).trans (hU x hx)⟩,
        (cell_facts hb hs hd (hUX hx)).1⟩

private noncomputable def sample {t w : ℕ} (a : Site t w) (L j : ℕ)
    (U : Finset (Site t w)) (g : Site t w → ℝ) (x : Site t w) : ℝ :=
  if x ∈ U then g (corner a (L ^ j) x) else 0

/-- The top sample followed by the differences between successive samples. -/
noncomputable def amplitude_increment {t w : ℕ} (a : Site t w) (L J : ℕ)
    (U : Finset (Site t w)) (g : Site t w → ℝ) (d : ℕ) (x : Site t w) : ℝ :=
  match d with
  | 0 => sample a L J U g x
  | e + 1 => sample a L (J - (e + 1)) U g x - sample a L (J - e) U g x

theorem amplitude_increment_zero {t w : ℕ} (a : Site t w) (L J : ℕ)
    (U : Finset (Site t w)) (g : Site t w → ℝ) (d : ℕ) {x : Site t w} (hx : x ∉ U) :
    amplitude_increment a L J U g d x = 0 := by
  cases d <;> simp [amplitude_increment, sample, hx]

theorem amplitude_increment_constant {t w S L J d : ℕ} (hb : IsScreenBox t w S)
    {a : Site t w} {U : Finset (Site t w)} (hL : 0 < L) (hdiv : L ^ J ∣ S)
    (g : Site t w → ℝ) {E : Finset (Site t w)}
    (hE : E ∈ selected_cells (square a S) a (L ^ (J - d)) U) :
    ∀ x ∈ E, ∀ y ∈ E, amplitude_increment a L J U g d x =
      amplitude_increment a L J U g d y := by
  obtain ⟨hES, hEU⟩ := Finset.mem_filter.mp hE
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hES
  intro x hx y hy
  have hc (m : ℕ) (hm : J - d ≤ m) :
      corner a (L ^ m) x = corner a (L ^ m) y := by
    obtain ⟨c, hc⟩ := pow_dvd_pow L hm
    rw [hc]
    have facts := cell_facts hb (pow_pos hL (J - d))
      ((pow_dvd_pow L (Nat.sub_le J d)).trans hdiv) hz
    exact (facts.2.2 x hx c).trans (facts.2.2 y hy c).symm
  cases d with
  | zero => simpa [amplitude_increment, sample, hEU hx, hEU hy] using congrArg g (hc J (by omega))
  | succ e =>
    simp only [amplitude_increment, sample, ite_eq_left (hEU hx), ite_eq_left (hEU hy),
      hc (J - (e + 1)) (by omega), hc (J - e) (by omega)]

theorem amplitude_increments_sum {t w S : ℕ} (hb : IsScreenBox t w S)
    (a : Site t w) (L J : ℕ) (U : Finset (Site t w)) (g : Site t w → ℝ)
    (hUX : U ⊆ square a S) (hg : ∀ x ∈ square a S, x ∉ U → g x = 0) (x : Site t w) :
    (∑ d ∈ Finset.range (J + 1), amplitude_increment a L J U g d x) =
      if x ∈ square a S then g x else 0 := by
  classical
  have hsum (m : ℕ) :
      (∑ d ∈ Finset.range (m + 1), amplitude_increment a L J U g d x) =
        sample a L (J - m) U g x := by
    induction m with
    | zero => simp [amplitude_increment]
    | succ m ih => rw [Finset.sum_range_succ, ih, amplitude_increment]; ring
  rw [hsum, Nat.sub_self]
  by_cases hx : x ∈ U
  · have hxX := hUX hx
    simp only [sample, ite_eq_left hx, ite_eq_left hxX, pow_zero]
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hxX
    rw [corner_chart hb a hi hj, Nat.div_one, Nat.div_one, mul_one, mul_one]
  · by_cases hxX : x ∈ square a S
    · simp [sample, hx, hxX, hg x hxX hx]
    · simp [sample, hx, hxX]

theorem amplitude_increment_bound {t w S L J d : ℕ} (hb : IsScreenBox t w S)
    {a : Site t w} {U : Finset (Site t w)} (hL : 2 ≤ L) (hdiv : L ^ J ∣ S)
    (hd : d ≤ J) (g : Site t w → ℝ) {G : ℝ} (hG : 0 ≤ G)
    (habs : ∀ x ∈ square a S, |g x| ≤ 1)
    (hedge : ∀ x ∈ square a S, ∀ y ∈ square a S, siteDist x y = 1 →
      |g x - g y| ≤ G / (L ^ J : ℕ)) {x : Site t w} (hx : x ∈ square a S) :
    |amplitude_increment a L J U g d x| ≤ (1 + 4 * G) * (1 / 2 : ℝ) ^ d := by
  have hLnat : 0 < L := by omega
  have hLreal : (2 : ℝ) ≤ L := by exact_mod_cast hL
  by_cases hxU : x ∈ U
  swap
  · rw [amplitude_increment_zero a L J U g d hxU, abs_zero]
    positivity
  cases d with
  | zero =>
    have hcorner := corner_mem a x (pow_pos hLnat J)
    have hsub := (cell_facts hb (pow_pos hLnat J) hdiv hx).2.1
    simpa [amplitude_increment, sample, hxU] using (habs _ (hsub hcorner)).trans
      (show 1 ≤ 1 + 4 * G by linarith)
  | succ e =>
    let m := J - e
    let j := J - (e + 1)
    have hm : m + e = J := by dsimp [m]; omega
    have hsub : L ^ m ∣ S := (pow_dvd_pow L (Nat.sub_le J e)).trans hdiv
    have hparent := cell_facts hb (pow_pos hLnat m) hsub hx
    have hc : corner a (L ^ j) x ∈ costCell a (L ^ m) x :=
      cell_nested hb (pow_pos hLnat j) (pow_pos hLnat m) hsub
        (pow_dvd_pow L (by dsimp [m, j]; omega)) hx (corner_mem a x (pow_pos hLnat j))
    have hbox := square_box_of_le hb (pow_pos hLnat m)
      (Nat.le_of_dvd hb.1 hsub)
    have h := square_corner_bound hbox (corner a (L ^ m) x) g
      (show 0 ≤ G / (L ^ J : ℕ) by positivity)
      (fun y hy z hz => hedge y (hparent.2.1 hy) z (hparent.2.1 hz)) hc
    have hscale : (L : ℝ) ^ m * (G / (L : ℝ) ^ J) = G * ((L : ℝ)⁻¹) ^ e := by
      rw [← hm, pow_add, inv_pow]
      have hpos : (L : ℝ) ^ m ≠ 0 := by positivity
      field_simp
    have hq : ((L : ℝ)⁻¹) ^ e ≤ (1 / 2 : ℝ) ^ e :=
      pow_le_pow_left₀ (by positivity) (by simpa [one_div] using inv_anti₀ (by norm_num) hLreal) _
    simp only [amplitude_increment, sample, ite_eq_left hxU]
    refine h.trans ?_
    push_cast
    rw [mul_assoc, hscale, pow_succ]
    calc
      _ ≤ 2 * G * (1 / 2 : ℝ) ^ e := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hq (by positivity)
      _ ≤ _ := by
        have hq0 : 0 ≤ (1 / 2 : ℝ) ^ e := by positivity
        nlinarith

end SigmaModel.ScreenAmplitude
