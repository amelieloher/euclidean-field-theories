module

public import KPZ.Statements.Weak.Lemmas.Coefficients
import KPZ.Proofs.Weak.Lemmas.Coefficients.Tools
import KPZ.Proofs.Weak.Lemmas.Coefficients.Steps
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
public import KPZ.Proofs.Sec06.Expansion.FiniteTails
import KPZ.Proofs.Sec06.Expansion.Variation

/-! Steps 1–4 of the proof of paper 1, Lemma 6.5, each as a separate statement with explicit
constants: the limits of the approximants, their bounds, the comparison of the coefficients with
their planar limits, the remainder, and the Gaussian moments. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Weak.Coefficients

open Expansion

/-- Rates: `C_s e^{-c' N} ≤ K₁ r^N` when `θ₁ ≤ c'` and `r^N = e^{-θ₁ N}`. -/
public theorem rate_torus {Cs K₁ c' θ₁ r : ℝ} (hCs : 0 ≤ Cs) (hK : Cs ≤ K₁) (hθ : θ₁ ≤ c')
    (hrN : ∀ N : ℕ, r ^ N = Real.exp (-θ₁ * N)) (N : ℕ) :
    Cs * Real.exp (-c' * N) ≤ K₁ * r ^ N := by
  rw [hrN]
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have he : Real.exp (-c' * N) ≤ Real.exp (-θ₁ * N) := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hK he (Real.exp_pos _).le (hCs.trans hK)

/-- Rates on the plane: `C_s e^{-c' N} + 2 C₀ e^{-N} ≤ (C_s + 2C₀) r^N`. -/
public theorem rate_plane {Cs C₀ c' θ₁ r : ℝ} (hCs : 0 ≤ Cs) (hC₀ : 0 ≤ C₀) (hθ : θ₁ ≤ c')
    (hθ1 : θ₁ ≤ 1) (hrN : ∀ N : ℕ, r ^ N = Real.exp (-θ₁ * N)) (N : ℕ) :
    Cs * Real.exp (-c' * N) + 2 * C₀ * Real.exp (-(N : ℝ)) ≤ (Cs + 2 * C₀) * r ^ N := by
  rw [hrN]
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : Real.exp (-c' * N) ≤ Real.exp (-θ₁ * N) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(N : ℝ)) ≤ Real.exp (-θ₁ * N) := Real.exp_le_exp.mpr (by nlinarith)
  have h1' := mul_le_mul_of_nonneg_left h1 hCs
  have h2' := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * C₀)
  linarith

/-- A geometric Cauchy bound gives a limit with the rate `G r^N`, `G = K₁/(1-r)`. -/
public theorem geometric_limit {n N₀ : ℕ} {K₁ G r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hK₁ : 0 ≤ K₁) (hGdef : G = K₁ / (1 - r)) (P : ℕ → PositionMeasures n)
    (hP : ∀ N : ℕ, N₀ ≤ N → weightedVariation 1 (P (N + 1) - P N) ≤
      ENNReal.ofReal (K₁ * r ^ N)) :
    ∃ B' : PositionMeasures n,
      (∀ N : ℕ, N₀ ≤ N → weightedVariation 1 (P N - B') ≤ ENNReal.ofReal (G * r ^ N)) ∧
      Tendsto (fun N => weightedVariation 1 (P N - B')) atTop (𝓝 0) := by
  obtain ⟨B', h1, h2⟩ := coefficientLimit_geometric P hr.le hr₁ hK₁ N₀ hP
  refine ⟨B', fun N hN => (h1 N hN).trans_eq ?_, h2⟩
  rw [hGdef]
  ring_nf

/-- **Step 1**: the limits of the approximants exist, on the torus for each `d, l`, and on the
plane, with the rate `G r^N`. -/
public theorem exists_limits {n k N₀ : ℕ} {K₁ G r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hK₁ : 0 ≤ K₁) (hGdef : G = K₁ / (1 - r))
    (Xf : ℕ → ℝ → ℝ≥0∞ → ℕ → PositionMeasures n) (Xinf : ℕ → ℕ → PositionMeasures n)
    (hcauT : ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ N : ℕ, N₀ ≤ N →
      ∀ a ≤ k + 1, weightedVariation 1 (Xf (N + 1) d l a - Xf N d l a) ≤
        ENNReal.ofReal (K₁ * r ^ N))
    (hcauP : ∀ N : ℕ, N₀ ≤ N → ∀ a ≤ k + 1,
      weightedVariation 1 (Xinf (N + 1) a - Xinf N a) ≤ ENNReal.ofReal (K₁ * r ^ N)) :
    ∃ (A : ℝ → ℝ≥0∞ → ℕ → PositionMeasures n) (B : ℕ → PositionMeasures n),
      (∀ d : ℝ, 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ → ∀ a ≤ k + 1,
        (∀ N : ℕ, N₀ ≤ N → weightedVariation 1 (Xf N d l a - A d l a) ≤
          ENNReal.ofReal (G * r ^ N)) ∧
        Tendsto (fun N => weightedVariation 1 (Xf N d l a - A d l a)) atTop (𝓝 0)) ∧
      (∀ a ≤ k + 1,
        (∀ N : ℕ, N₀ ≤ N → weightedVariation 1 (Xinf N a - B a) ≤ ENNReal.ofReal (G * r ^ N)) ∧
        Tendsto (fun N => weightedVariation 1 (Xinf N a - B a)) atTop (𝓝 0)) := by
  have hexA : ∀ (d : ℝ) (l : ℝ≥0∞), ∃ A' : ℕ → PositionMeasures n,
      (0 < d ∧ d ≤ 1 ∧ 1 ≤ l ∧ l < ⊤) → ∀ a ≤ k + 1,
        (∀ N : ℕ, N₀ ≤ N → weightedVariation 1 (Xf N d l a - A' a) ≤
          ENNReal.ofReal (G * r ^ N)) ∧
        Tendsto (fun N => weightedVariation 1 (Xf N d l a - A' a)) atTop (𝓝 0) := by
    intro d l
    by_cases h : 0 < d ∧ d ≤ 1 ∧ 1 ≤ l ∧ l < ⊤
    · have hex : ∀ a : ℕ, ∃ B' : PositionMeasures n, a ≤ k + 1 →
          (∀ N : ℕ, N₀ ≤ N → weightedVariation 1 (Xf N d l a - B') ≤
            ENNReal.ofReal (G * r ^ N)) ∧
          Tendsto (fun N => weightedVariation 1 (Xf N d l a - B')) atTop (𝓝 0) := by
        intro a
        by_cases ha : a ≤ k + 1
        · obtain ⟨B', hB'⟩ := geometric_limit hr hr₁ hK₁ hGdef (fun N => Xf N d l a)
            (fun N hN => hcauT d h.1 h.2.1 l h.2.2.1 h.2.2.2 N hN a ha)
          exact ⟨B', fun _ => hB'⟩
        · exact ⟨0, fun h' => absurd h' ha⟩
      choose B' hB' using hex
      exact ⟨B', fun _ a ha => hB' a ha⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose A hA using hexA
  have hexB : ∀ a : ℕ, ∃ B' : PositionMeasures n, a ≤ k + 1 →
      (∀ N : ℕ, N₀ ≤ N → weightedVariation 1 (Xinf N a - B') ≤ ENNReal.ofReal (G * r ^ N)) ∧
      Tendsto (fun N => weightedVariation 1 (Xinf N a - B')) atTop (𝓝 0) := by
    intro a
    by_cases ha : a ≤ k + 1
    · obtain ⟨B', hB'⟩ := geometric_limit hr hr₁ hK₁ hGdef (fun N => Xinf N a)
        (fun N hN => hcauP N hN a ha)
      exact ⟨B', fun _ => hB'⟩
    · exact ⟨0, fun h' => absurd h' ha⟩
  choose B hB using hexB
  exact ⟨A, B, fun d hd hd₁ l hl hlt a ha => hA d l ⟨hd, hd₁, hl, hlt⟩ a ha,
    fun a ha => hB a ha⟩

/-- The bound `‖𝒳_a‖ ≤ C_b`, `C_b = G + C₀ e^{C₀ N₀}`, on a limit (end of Step 1). -/
public theorem limit_bound {n N₀ : ℕ} {G r C₀ Cb : ℝ} (hG : 0 ≤ G) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hC₀ : 0 ≤ C₀) (hCbdef : Cb = G + C₀ * Real.exp (C₀ * N₀)) (P Q : PositionMeasures n)
    (hPQ : weightedVariation 1 (P - Q) ≤ ENNReal.ofReal (G * r ^ N₀))
    (hP : weightedVariation 1 P ≤ ENNReal.ofReal (C₀ * Real.exp (C₀ * N₀))) :
    weightedVariation 1 Q ≤ ENNReal.ofReal Cb := by
  rw [variation_sub_comm] at hPQ
  refine (variation_le_of_sub Q P).trans ((add_le_add hPQ hP).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hG (pow_nonneg hr _))
    (mul_nonneg hC₀ (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  rw [hCbdef]
  have := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr₁ (n := N₀)) hG
  linarith

/-- **Step 3**: the comparison of a coefficient with its projected planar limit, at the last
admissible length (or by the bounds when there is none). -/
public theorem comparison_step {n N : ℕ} {G r C₀ Cb M C θ d : ℝ} {l : ℝ≥0∞}
    (hG : 0 ≤ G) (hC₀ : 0 ≤ C₀) (hCb : 0 ≤ Cb) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hE : 0 ≤ d ^ θ + l.toReal ^ (-θ))
    (P : PositionMeasures n) (Q : PositionMeasures n) (A' B' : PositionMeasures n)
    (hA' : weightedVariation 1 A' ≤ ENNReal.ofReal Cb)
    (hB' : weightedVariation 1 B' ≤ ENNReal.ofReal Cb)
    (hcmp : (2 * G + C₀) * M ≤ C) (hcmp' : 2 * Cb * M ≤ C)
    (hcase : (weightedVariation 1 (P - A') ≤ ENNReal.ofReal (G * r ^ N) ∧
        weightedVariation 1 (P - Q.map (projectPositions l)) ≤
          ENNReal.ofReal (C₀ * Real.exp (-(N : ℝ))) ∧
        weightedVariation 1 (Q - B') ≤ ENNReal.ofReal (G * r ^ N) ∧
        Real.exp (-(N : ℝ)) ≤ r ^ N ∧ 0 ≤ r ^ N ∧ r ^ N ≤ M * (d ^ θ + l.toReal ^ (-θ))) ∨
      1 ≤ M * (d ^ θ + l.toReal ^ (-θ))) :
    weightedVariation 1 (A' - B'.map (projectPositions l)) ≤
      ENNReal.ofReal (C * (d ^ θ + l.toReal ^ (-θ))) := by
  rcases hcase with ⟨h1, h2, h3, he, hr0, hrθ⟩ | hone
  · rw [variation_sub_comm] at h1
    have h3' : weightedVariation 1 (Q.map (projectPositions l) - B'.map (projectPositions l)) ≤
        ENNReal.ofReal (G * r ^ N) := by
      rw [← map_sub_projection]
      exact (variation_map_le hl hlt _).trans h3
    refine (variation_triangle _ P (Q.map (projectPositions l)) _).trans
      ((add_le_add (add_le_add h1 h2) h3').trans ?_)
    have hGr : 0 ≤ G * r ^ N := mul_nonneg hG hr0
    have hCe : 0 ≤ C₀ * Real.exp (-(N : ℝ)) := mul_nonneg hC₀ (Real.exp_pos _).le
    rw [← ENNReal.ofReal_add hGr hCe, ← ENNReal.ofReal_add (add_nonneg hGr hCe) hGr]
    apply ENNReal.ofReal_le_ofReal
    have hsum : G * r ^ N + C₀ * Real.exp (-(N : ℝ)) + G * r ^ N ≤ (2 * G + C₀) * r ^ N := by
      have := mul_le_mul_of_nonneg_left he hC₀
      linarith
    calc G * r ^ N + C₀ * Real.exp (-(N : ℝ)) + G * r ^ N ≤ (2 * G + C₀) * r ^ N := hsum
      _ ≤ (2 * G + C₀) * (M * (d ^ θ + l.toReal ^ (-θ))) :=
          mul_le_mul_of_nonneg_left hrθ (by linarith)
      _ = ((2 * G + C₀) * M) * (d ^ θ + l.toReal ^ (-θ)) := by ring
      _ ≤ C * (d ^ θ + l.toReal ^ (-θ)) := mul_le_mul_of_nonneg_right hcmp hE
  · have hBm := (variation_map_le hl hlt B').trans hB'
    refine (weightedVariation_sub 1 _ _).trans ((add_le_add hA' hBm).trans ?_)
    rw [← ENNReal.ofReal_add hCb hCb]
    apply ENNReal.ofReal_le_ofReal
    calc Cb + Cb = 2 * Cb * 1 := by ring
      _ ≤ 2 * Cb * (M * (d ^ θ + l.toReal ^ (-θ))) :=
          mul_le_mul_of_nonneg_left hone (by linarith)
      _ = (2 * Cb * M) * (d ^ θ + l.toReal ^ (-θ)) := by ring
      _ ≤ C * (d ^ θ + l.toReal ^ (-θ)) := mul_le_mul_of_nonneg_right hcmp' hE

public theorem farTuples_eq (l : ℝ≥0∞) (n : ℕ) (r : ℝ) : farTuples l n r = torusExit l n r := by
  ext X
  simp only [farTuples, torusExit, Set.mem_iUnion]
  rfl

public theorem moment_mono {n : ℕ} {l : ℝ≥0∞} {C C' : ℝ} (hC : 0 < C) (hCC : C ≤ C')
    (A : PositionMeasures n)
    (h : ∫⁻ Y, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm l (Y i)) ^ 2 / C)) ∂A.totalVariation ≤
      ENNReal.ofReal C) :
    ∫⁻ Y, ENNReal.ofReal (Real.exp ((⨆ i, torusNorm l (Y i)) ^ 2 / C')) ∂A.totalVariation ≤
      ENNReal.ofReal C' := by
  refine le_trans ?_ (h.trans (ENNReal.ofReal_le_ofReal hCC))
  apply lintegral_mono
  intro Y
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_left (sq_nonneg _) hC hCC

/-- Gaussian tails of an approximant at every radius `R ≥ 0`: for `R > 0` the tail hypothesis,
for `R = 0` the bound (b) on the total variation. -/
public theorem tail_all {n : ℕ} {C₀ D₁ : ℝ} {N : ℕ} (hD : C₀ ≤ D₁) (l : ℝ≥0∞)
    (P : PositionMeasures n)
    (hb : weightedVariation 1 P ≤ ENNReal.ofReal (C₀ * Real.exp (C₀ * N)))
    (ht : ∀ r : ℝ, 0 < r → P.totalVariation (farTuples l n r) ≤
      ENNReal.ofReal (C₀ * Real.exp (C₀ * N - r ^ 2 / C₀))) :
    ∀ R : ℝ, 0 ≤ R → P.totalVariation (torusExit l n R) ≤
      ENNReal.ofReal (D₁ * Real.exp (C₀ * N - 1 / C₀ * R ^ 2)) := by
  intro R hR
  have hmono : ENNReal.ofReal (C₀ * Real.exp (C₀ * N - R ^ 2 / C₀)) ≤
      ENNReal.ofReal (D₁ * Real.exp (C₀ * N - 1 / C₀ * R ^ 2)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [show 1 / C₀ * R ^ 2 = R ^ 2 / C₀ by ring]
    exact mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le
  rcases hR.lt_or_eq with hR | rfl
  · rw [← farTuples_eq]
    exact (ht R hR).trans hmono
  · refine (measure_mono (Set.subset_univ _)).trans ?_
    rw [← ordinaryVariation_mass]
    refine hb.trans (le_trans (le_of_eq ?_) hmono)
    norm_num

end KPZ.Weak.Coefficients
