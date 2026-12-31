module

public import Phi44Eps.Proofs.S7.Start.Parameters
import Phi44Eps.Proofs.S5.FiniteSet.Decay
import Phi44Eps.Proofs.S5.Interaction.Decay
import Phi44Eps.Proofs.S6.Bubble.Proof
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape

/-!
# The bounds at a fixed length, uniformly in the parameters

Paper `paper/phi44eps.tex`, lines 1920–1995. For small `g` the bounds are those of `Lattice.lean`; for `g` bounded below, `g = ∞` included, they follow from the decay of the cumulants (Lemma 5.7(ii)), since the powers of
`min(g,1)` are then bounded below. The bounds of `g_R` come from the bubble inequality (Proposition 6.1).
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedLength

/-- The bounds of Lemma 7.5 for the cumulants, with `γ = min(g,1)`, one rate `c` and one constant `C`. -/
structure UniformBounds (n : ℕ) (c C ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  chi_ge : C⁻¹ ≤ cutChi ε g lam R
  chi_le : cutChi ε g lam R ≤ C
  coupling_ge : C⁻¹ * (min g 1).toReal ≤ runningCoupling ε g lam R
  coupling_le : runningCoupling ε g lam R ≤ C * (min g 1).toReal
  size : SumBound c (fun x : Fin (2 * n) → Site => signedCumulant (cutLaw ε g lam R 0) x) (C * (min g 1).toReal ^ (n - 1))
  quartic : SumBound c (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x - 6 * (min g 1).toReal * starInf (twoPoint (cutLaw ε g lam R 0)) x)
    (C * (min g 1).toReal ^ 2)
  sextic : SumBound c (fun x : Fin 6 → Site => signedCumulant (cutLaw ε g lam R 0) x -
    18 * (min g 1).toReal ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), pairInf (twoPoint (cutLaw ε g lam R 0)) B x) (C * (min g 1).toReal ^ 3)
  star : SumBound c (starInf (twoPoint (cutLaw ε g lam R 0)) : (Fin 4 → Site) → ℝ) C
  pair (B : Finset (Fin 6)) : SumBound c (pairInf (twoPoint (cutLaw ε g lam R 0)) B : (Fin 6 → Site) → ℝ) C

private theorem SumBound.of_large {m : ℕ} {F : (Fin m → Site) → ℝ} {c D g₀ γ : ℝ} (h : SumBound c F D) (hD : 0 ≤ D) (h0 : 0 < g₀) (hγ : g₀ ≤ γ) (k : ℕ) :
    SumBound c F (D / g₀ ^ k * γ ^ k) := by
  refine h.mono le_rfl ?_
  calc D = D / g₀ ^ k * g₀ ^ k := by field_simp
    _ ≤ _ := by gcongr

/-! ### The coupling -/

variable {ε : ℝ} {g : ℝ≥0∞} {lam R L : ℝ}

private theorem rpow_bounds (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) : 1 ≤ R ^ ε ∧ R ^ ε ≤ R :=
  ⟨Real.one_le_rpow hR hp.1, (Real.rpow_le_rpow_of_exponent_le hR (by linarith [hp.2.1])).trans_eq (Real.rpow_one R)⟩

private theorem bubbleSum_bounds (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (h2 : cutChi ε g lam R ≤ L) :
    0 ≤ bubbleSum ε g lam R ∧ bubbleSum ε g lam R ≤ L ^ 2 := by
  obtain ⟨hG0, hG⟩ := twoPoint_cut hp hR hχ
  have hG1 (z : Site) : twoPoint (cutLaw ε g lam R 0) z ≤ cutChi ε g lam R := le_hasSum hG z fun z _ => hG0 z
  have hle (z : Site) : twoPoint (cutLaw ε g lam R 0) z ^ 2 ≤ cutChi ε g lam R * twoPoint (cutLaw ε g lam R 0) z := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hG1 z) (hG0 z)
  have h0 : 0 ≤ cutChi ε g lam R := (hG0 0).trans (hG1 0)
  refine ⟨tsum_nonneg fun z => sq_nonneg _, ?_⟩
  have hs := hG.mul_left (cutChi ε g lam R)
  refine ((Summable.of_nonneg_of_le (fun z => sq_nonneg _) hle hs.summable).tsum_le_tsum hle hs.summable).trans ?_
  rw [hs.tsum_eq, sq]
  exact mul_le_mul h2 h2 h0 (h0.trans h2)

/-- `c min(g,1) ≤ g_R` (line 1949). -/
private theorem coupling_ge (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (h2 : cutChi ε g lam R ≤ L) :
    (24 * (1 + L ^ 2))⁻¹ * (min g 1).toReal ≤ runningCoupling ε g lam R := by
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨-, -, -, hb, -⟩ := couplingBubble ε hp.1 (by linarith [hp.2.1]) g hp.2.2.1 lam (fun h => by linarith [hp.2.2.2 h]) R hR0 hχ
  obtain ⟨hB0, hB1⟩ := bubbleSum_bounds hp hR0 hχ h2
  obtain ⟨hr1, -⟩ := rpow_bounds hp hR
  have hg0 := (shapeSeries ε g lam R hp hR0 hχ).coupling_pos
  have hm : min g 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set γ := (min g 1).toReal
  have hγ : 0 < γ := ENNReal.toReal_pos (lt_min hp.2.2.1 one_pos).ne' hm
  have hγ1 : γ ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right g 1)
  have h3 : ((3 * g)⁻¹).toReal ≤ γ⁻¹ := by
    rw [← ENNReal.toReal_inv]
    refine ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (lt_min hp.2.2.1 one_pos).ne') (ENNReal.inv_le_inv.2 ((min_le_left _ _).trans ?_))
    exact le_mul_of_one_le_left' (by norm_num)
  have h4 : γ * bubble ε g lam R ≤ 1 + L ^ 2 := by
    rw [bubble, mul_add]
    refine add_le_add ?_ ?_
    · calc _ ≤ γ * γ⁻¹ := mul_le_mul_of_nonneg_left h3 hγ.le
        _ = 1 := mul_inv_cancel₀ hγ.ne'
    · calc _ ≤ 1 * L ^ 2 := mul_le_mul hγ1 hB1 hB0 zero_le_one
        _ = _ := one_mul _
  have hB : 0 ≤ bubble ε g lam R := add_nonneg ENNReal.toReal_nonneg hB0
  have h5 : 1 / 24 ≤ runningCoupling ε g lam R * bubble ε g lam R := by
    refine hb.trans ?_
    rw [Real.rpow_neg hR0.le, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hg0.le hB) (inv_le_one_of_one_le₀ hr1)
  rw [inv_mul_le_iff₀ (by positivity)]
  have h6 : γ * (1 / 24) ≤ runningCoupling ε g lam R * (1 + L ^ 2) := by
    calc _ ≤ γ * (runningCoupling ε g lam R * bubble ε g lam R) := mul_le_mul_of_nonneg_left h5 hγ.le
      _ = runningCoupling ε g lam R * (γ * bubble ε g lam R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hg0.le
  linarith

/-- `6 g_R` is the total mass of `μ_{2,R}`. -/
theorem shapeMass_four (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    6 * runningCoupling ε g lam R = R ^ ε / cutChi ε g lam R ^ 4 * shapeMass (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x) := by
  obtain ⟨-, -, -, -, h⟩ := loopMasses ε g lam R hp hR hχ
  have hα : ((2 : ℕ) : ℝ) * alphaExp ε - 3 * (((2 : ℕ) : ℝ) - 1) = ε := by unfold alphaExp; push_cast; ring
  rw [← h, shapeMass, shapeMass, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [shapeWeight_fin (ε := ε) (g := g) (lam := lam) (R := R) 2, hα]

/-- `g_R ≤ C min(g,1)` (line 1949). -/
private theorem coupling_le (hp : IsFlowParam ε g lam) (hR : 1 ≤ R) (hχ : cutSusceptibility ε g lam R < ⊤) (hL : 1 ≤ L) (h1 : L⁻¹ ≤ cutChi ε g lam R)
    (h2 : cutChi ε g lam R ≤ L) {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D) (hV : SumBound c (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x) D) :
    runningCoupling ε g lam R ≤ (6 * R + R * L ^ 4 * D) * (min g 1).toReal := by
  have hR0 : 0 < R := one_pos.trans_le hR
  have hL0 : 0 < L := one_pos.trans_le hL
  obtain ⟨hr1, hr2⟩ := rpow_bounds hp hR
  have hr0 := one_pos.trans_le hr1
  rcases le_total g 1 with hg | hg
  · have hgt : g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hg
    rw [min_eq_left hg]
    have hg0 : 0 < g.toReal := ENNReal.toReal_pos hp.2.2.1.ne' hgt
    obtain ⟨-, -, -, -, hb⟩ := couplingBubble ε hp.1 (by linarith [hp.2.1]) g hp.2.2.1 lam (fun h => by linarith [hp.2.2.2 h]) R hR0 hχ
    have hc0 := (shapeSeries ε g lam R hp hR0 hχ).coupling_pos
    have h3 : 1 / (3 * g.toReal) ≤ bubble ε g lam R := by
      have h := bubble_ofReal hg0 ε lam R
      rw [ENNReal.ofReal_toReal hgt] at h
      rw [h]
      exact le_add_of_nonneg_right (bubbleSum_bounds hp hR0 hχ h2).1
    have h4 : R ^ (-ε) * runningCoupling ε g lam R * (1 / (3 * g.toReal)) ≤ 2 :=
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.rpow_nonneg hR0.le _) hc0.le)).trans hb
    rw [Real.rpow_neg hR0.le, mul_one_div, div_le_iff₀ (by positivity), inv_mul_le_iff₀ hr0] at h4
    calc _ ≤ R ^ ε * (2 * (3 * g.toReal)) := h4
      _ ≤ R * (2 * (3 * g.toReal)) := mul_le_mul_of_nonneg_right hr2 (by positivity)
      _ = 6 * R * g.toReal := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hg0.le
  · rw [min_eq_right hg, ENNReal.toReal_one, mul_one]
    have hχ0 : 0 < cutChi ε g lam R := (inv_pos.2 hL0).trans_le h1
    have h3 := (le_abs_self _).trans (hV.mass hc hD).2
    have h4 := shapeMass_four hp hR0 hχ
    have h5 : R ^ ε / cutChi ε g lam R ^ 4 ≤ R * L ^ 4 := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul hr2 (pow_le_pow_left₀ (inv_pos.2 hχ0).le (inv_le_of_inv_le₀ hL0 h1) 4) (by positivity) hR0.le
    have h6 : 6 * runningCoupling ε g lam R ≤ R * L ^ 4 * D := by
      rw [h4]
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (mul_le_mul_of_nonneg_right h5 hD)
    have hc0 := (shapeSeries ε g lam R hp hR0 hχ).coupling_pos
    linarith

/-! ### The cumulants -/

/-- **The bounds at a fixed length**, with constants that depend only on `R₀` and `n`. -/
theorem exists_uniform {R : ℝ} (hR : 1 ≤ R) (n : ℕ) (hn : 1 ≤ n) : ∃ c > (0 : ℝ), ∃ C : ℝ, 1 ≤ C ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ), IsFlowParam ε g lam →
    cutSusceptibility ε g lam R < ⊤ → |runningMass ε g lam R - 1| ≤ 1 / 10 → UniformBounds n c C ε g lam R := by
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨L, hL, hχL⟩ := exists_chi_bounds hR0
  have hL0 : 0 < L := one_pos.trans_le hL
  obtain ⟨c₁, hc₁, D₁, H₁⟩ := finiteSetTestDecay R L 1 le_rfl
  obtain ⟨c₂, hc₂, D₂, H₂⟩ := finiteSetTestDecay R L 2 (by norm_num)
  obtain ⟨c₃, hc₃, D₃, H₃⟩ := finiteSetTestDecay R L 3 (by norm_num)
  obtain ⟨c₄, hc₄, D₄, H₄⟩ := finiteSetTestDecay R L n hn
  let c := min (min c₁ c₂) (min c₃ c₄)
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)
  have hcc₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hcc₂ : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hcc₃ : c ≤ c₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hcc₄ : c ≤ c₄ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨KB, HK⟩ := interactionDecay c R
  let C₁ := max D₁ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hKB : 0 ≤ max KB 0 := le_max_right _ _
  have ha : 0 < (2 * L)⁻¹ := by positivity
  obtain ⟨S, hS, HS⟩ := exists_lattice_size (A := L + max KB 0) ha hKB hC₁ n hn
  obtain ⟨S₄, hS₄, HS₄⟩ := exists_lattice_quartic (A := L + max KB 0) ha hKB hC₁
  obtain ⟨S₆, hS₆, HS₆⟩ := exists_lattice_sextic (A := L + max KB 0) ha hKB hC₁
  let g₀ := (6 * L ^ 2)⁻¹
  have hg₀ : 0 < g₀ := by positivity
  have hg₀1 : g₀ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  let E₄ := max D₂ 0 + 6 * C₁ ^ 4
  let E₆ := max D₃ 0 + 18 * (20 * (C₁ * C₁ ^ 6))
  have hE₄ : 0 ≤ E₄ := by positivity
  have hE₆ : 0 ≤ E₆ := by positivity
  let T₁ := L
  let T₂ := 24 * (1 + L ^ 2)
  let T₃ := 6 * R + R * L ^ 4 * max D₂ 0
  let T₄ := S + max D₄ 0 / g₀ ^ (n - 1)
  let T₅ := S₄ + E₄ / g₀ ^ 2
  let T₆ := S₆ + E₆ / g₀ ^ 3
  let T₇ := C₁ ^ 4 + C₁ * C₁ ^ 6
  have h2 : 0 ≤ T₂ := by positivity
  have h3 : 0 ≤ T₃ := by positivity
  have h4 : 0 ≤ T₄ := by positivity
  have h5 : 0 ≤ T₅ := by positivity
  have h6 : 0 ≤ T₆ := by positivity
  have h7 : 0 ≤ T₇ := by positivity
  let C := T₁ + T₂ + T₃ + T₄ + T₅ + T₆ + T₇
  have hC1 : T₁ ≤ C := by simp only [C]; linarith
  have hT₁ : 0 < T₁ := hL0
  have hC2 : T₂ ≤ C := by simp only [C]; linarith
  have hC3 : T₃ ≤ C := by simp only [C]; linarith
  have hC4 : T₄ ≤ C := by simp only [C]; linarith
  have hC5 : T₅ ≤ C := by simp only [C]; linarith
  have hC6 : T₆ ≤ C := by simp only [C]; linarith
  have hC7 : T₇ ≤ C := by simp only [C]; linarith
  refine ⟨c, hc, C, le_trans hL hC1, fun ε g lam hp hχ hy => ?_⟩
  obtain ⟨hχ1, hχ2⟩ := hχL ε g lam hp hy
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, by linarith [hp.2.1]⟩
  have hgb := hp.2.2
  have hK := FlowSeries.isInteractionKernel_cutKernel hε lam hR0
  have hχ' : cutSusceptibility ε g lam R ≤ ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_toReal hχ.ne]
    exact ENNReal.ofReal_le_ofReal hχ2
  -- the decay of the cumulants
  have hV {k : ℕ} (hk : 1 ≤ k) {c' D : ℝ} (hc' : c ≤ c') (h : cumulantDecaySum (cutLaw ε g lam R 0) k c' ≤ ENNReal.ofReal D) :
      SumBound c (fun x : Fin (2 * k) → Site => signedCumulant (cutLaw ε g lam R 0) x) (max D 0) :=
    (sumBound_of_decay hgb hK hk h).mono hc' (le_max_left _ _)
  have hG : ∑' z, ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) z * Real.exp (c * siteNorm z)) ≤ ENNReal.ofReal C₁ :=
    twoPoint_of_decay hgb hK (((FlowSeries.cumulantDecaySum_mono hcc₁).trans (H₁ ε hε g lam R hgb hR0 le_rfl hχ').2.1).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hV₂ : SumBound c (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x) (max D₂ 0) :=
    hV (k := 2) (by norm_num) hcc₂ (H₂ ε hε g lam R hgb hR0 le_rfl hχ').2.1
  have hV₃ : SumBound c (fun x : Fin 6 → Site => signedCumulant (cutLaw ε g lam R 0) x) (max D₃ 0) :=
    hV (k := 3) (by norm_num) hcc₃ (H₃ ε hε g lam R hgb hR0 le_rfl hχ').2.1
  have hVn := hV hn hcc₄ (H₄ ε hε g lam R hgb hR0 le_rfl hχ').2.1
  have hstar : SumBound c (starInf (twoPoint (cutLaw ε g lam R 0)) : (Fin 4 → Site) → ℝ) (C₁ ^ 4) := starInf_bound hgb hK hc.le hG hC₁ (by norm_num)
  have hpair (B : Finset (Fin 6)) : SumBound c (pairInf (twoPoint (cutLaw ε g lam R 0)) B : (Fin 6 → Site) → ℝ) (C₁ * C₁ ^ 6) :=
    pairInf_bound hgb hK hc.le hG hC₁ (by norm_num) B
  have hm : min g 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  set γ := (min g 1).toReal with hγdef
  have hγ : 0 < γ := ENNReal.toReal_pos (lt_min hgb.1 one_pos).ne' hm
  have hγ1 : γ ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right g 1)
  -- the three bounds that need small coupling
  have key : SumBound c (fun x : Fin (2 * n) → Site => signedCumulant (cutLaw ε g lam R 0) x) (T₄ * γ ^ (n - 1)) ∧
      SumBound c (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x - 6 * γ * starInf (twoPoint (cutLaw ε g lam R 0)) x) (T₅ * γ ^ 2) ∧
      SumBound c (fun x : Fin 6 → Site => signedCumulant (cutLaw ε g lam R 0) x -
        18 * γ ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), pairInf (twoPoint (cutLaw ε g lam R 0)) B x) (T₆ * γ ^ 3) := by
    rcases le_total g (ENNReal.ofReal g₀) with hg | hg
    · have hgt : g < ⊤ := hg.trans_lt ENNReal.ofReal_lt_top
      have e : min g 1 = g := min_eq_left (hg.trans (by simpa using ENNReal.ofReal_le_ofReal hg₀1))
      have hγg : γ = g.toReal := by rw [hγdef, e]
      have hgγ : ENNReal.ofReal γ = g := by rw [hγg, ENNReal.ofReal_toReal hgt.ne]
      have hgg : g.toReal ≤ g₀ := ENNReal.toReal_le_of_le_ofReal hg₀.le hg
      obtain ⟨hs1, hs2⟩ := HK ε hε lam c R le_rfl hR0 le_rfl
      have hd := latticeData hp hR0 hχ hgt hL hχ1 hχ2 hgg hc.le hs1 (hs2.trans (le_max_left _ 0)) hG
      rw [← hγg] at hd
      have a1 := HS _ _ _ _ hd
      have a2 := HS₄ _ _ _ _ hd
      have a3 := HS₆ _ _ _ _ hd
      rw [hgγ] at a1 a2 a3
      have a2' : SumBound c (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x - 6 * γ * starInf (twoPoint (cutLaw ε g lam R 0)) x)
        (S₄ * γ ^ 2) := a2
      have a3' : SumBound c (fun x : Fin 6 → Site => signedCumulant (cutLaw ε g lam R 0) x -
        18 * γ ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), pairInf (twoPoint (cutLaw ε g lam R 0)) B x) (S₆ * γ ^ 3) := a3
      exact ⟨SumBound.mono a1 le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)),
        a2'.mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)),
        a3'.mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))⟩
    · have hgγ : g₀ ≤ γ := by
        rw [hγdef, ← ENNReal.toReal_ofReal hg₀.le]
        exact ENNReal.toReal_mono hm (le_min hg (by simpa using ENNReal.ofReal_le_ofReal hg₀1))
      have b2 : SumBound c (fun x : Fin 4 → Site => signedCumulant (cutLaw ε g lam R 0) x - 6 * γ * starInf (twoPoint (cutLaw ε g lam R 0)) x) E₄ := by
        refine ((hV₂.add (hstar.const_mul (-(6 * γ))) (le_max_right _ _) (by positivity)).mono le_rfl ?_).congr fun x => by ring
        rw [abs_neg, abs_of_pos (by positivity)]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
      have b3 : SumBound c (fun x : Fin 6 → Site => signedCumulant (cutLaw ε g lam R 0) x -
          18 * γ ^ 2 * ∑ B ∈ powersetCard 3 (univ : Finset (Fin 6)), pairInf (twoPoint (cutLaw ε g lam R 0)) B x) E₆ := by
        have h := SumBound.sum (powersetCard 3 (univ : Finset (Fin 6))) (fun B _ => hpair B) fun _ _ => by positivity
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, show Nat.choose 6 3 = 20 by decide, nsmul_eq_mul] at h
        refine ((hV₃.add (h.const_mul (-(18 * γ ^ 2))) (le_max_right _ _) (by positivity)).mono le_rfl ?_).congr fun x => by ring
        rw [abs_neg, abs_of_pos (by positivity)]
        push_cast
        have h8 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
        exact add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _
      exact ⟨(hVn.of_large (le_max_right _ _) hg₀ hgγ (n - 1)).mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS) (by positivity)),
        (b2.of_large hE₄ hg₀ hgγ 2).mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS₄) (by positivity)),
        (b3.of_large hE₆ hg₀ hgγ 3).mono le_rfl (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hS₆) (by positivity))⟩
  obtain ⟨k1, k2, k3⟩ := key
  exact ⟨(inv_anti₀ hL0 hC1).trans hχ1, hχ2.trans hC1,
    (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hC2) hγ.le).trans (coupling_ge hp hR hχ hχ2),
    (coupling_le hp hR hχ hL hχ1 hχ2 hc.le (le_max_right _ _) hV₂).trans (mul_le_mul_of_nonneg_right hC3 hγ.le),
    k1.mono le_rfl (mul_le_mul_of_nonneg_right hC4 (by positivity)), k2.mono le_rfl (mul_le_mul_of_nonneg_right hC5 (by positivity)),
    k3.mono le_rfl (mul_le_mul_of_nonneg_right hC6 (by positivity)),
    hstar.mono le_rfl ((le_add_of_nonneg_right (by positivity)).trans hC7), fun B => (hpair B).mono le_rfl ((le_add_of_nonneg_left (by positivity)).trans hC7)⟩

end Phi44Eps.Proofs.FixedLength
