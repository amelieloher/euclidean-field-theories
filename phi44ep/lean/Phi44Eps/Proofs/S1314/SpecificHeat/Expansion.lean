module

public import Phi44Eps.Proofs.S9.LinearLoss.Truncate
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S1314.SpecificHeat.SecondOrder
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S9.Transfer.ValueBound
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The first derivative of a function of the source, and its expansion at zero

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5388–5395). For `u ∈ C²(ℝ³)` with derivatives at most `B e^{-|z|}` and a source `f^R` the series `∂T(f^R)[u^R]` converges and is at most `C B [T]_{1,R} (1+[f]_0)^{40}`
(`exists_first_order`). If `∂T(0) = 0`, then `|∂T(f^R)[u^R] - ∂²T(0)[u^R,f^R]| ≤ C B [T]_{3,R} (1+[f]_0)^{122}` (`exists_second_order`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open LinearLoss KernelNorm BackPath

variable {ε R : ℝ} {T : SourceJet} {χ f u : Space → ℝ} {B : ℝ}

private theorem weight_nonneg (x : Site) : 1 ≤ PathPosed.siteWeight x := Transfer.one_le_weight x

private theorem norm_scaled_le (hR : 1 ≤ R) (x : Site) : 1 + ‖scaledSite R x‖ ≤ PathPosed.siteWeight x := by
  have h1 : ‖scaledSite R x‖ ≤ siteNorm x := by
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)
  unfold PathPosed.siteWeight
  linarith

/-- The decay of `u^R`. -/
private theorem exists_decay (hR : 1 ≤ R) (hB : 0 ≤ B) (hu : ∀ z, HasJet (B * Real.exp (-‖z‖)) u z) (M : ℕ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ x, |unitSource ε R u x| ≤ a * (PathPosed.siteWeight x ^ M)⁻¹ := by
  have hR0 : 0 < R := by linarith
  refine ⟨R ^ (-((3 + alphaExp ε) / 2)) * B * (M.factorial * ((R⁻¹)⁻¹) ^ M * Real.exp R⁻¹), by positivity, fun x => ?_⟩
  have h1 := (hu (scaledSite R x)).abs_le
  have h2 := Transfer.exp_le_pow (inv_pos.2 hR0) (show 0 ≤ siteNorm x from norm_nonneg _) M
  have h3 : ‖scaledSite R x‖ = R⁻¹ * siteNorm x := by rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]; rfl
  rw [h3] at h1
  rw [unitSource, abs_mul, abs_of_nonneg (Real.rpow_nonneg hR0.le _), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.rpow_nonneg hR0.le _)
  exact (mul_le_mul_of_nonneg_left h2 hB).trans (le_of_eq (by rw [PathPosed.siteWeight, mul_assoc _ (Real.exp _)]))

/-- The growth of `f^R`. -/
private theorem growth (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 1 ≤ R) (hf : IsC2Source f) (x : Site) : |unitSource ε R f x| ≤ 9 * c2Amplitude f 0 * PathPosed.siteWeight x := by
  have h1 : HasJet (9 * (c2Amplitude f 0 * (1 + ‖scaledSite R x - 0‖))) f (scaledSite R x) := fun k hk => jet_le_c2Amplitude hf 0 hk _
  have h2 := h1.abs_le
  rw [sub_zero] at h2
  have hR0 : 0 < R := by linarith
  have hα : 0 ≤ alphaExp ε := by rw [alphaExp]; linarith [hε.1]
  have h3 : R ^ (-((3 + alphaExp ε) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hf0 := c2Amplitude_nonneg f 0
  rw [unitSource, abs_mul, abs_of_nonneg (Real.rpow_nonneg hR0.le _)]
  calc _ ≤ 1 * (9 * (c2Amplitude f 0 * (1 + ‖scaledSite R x‖))) := mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
    _ ≤ 1 * (9 * (c2Amplitude f 0 * PathPosed.siteWeight x)) := by have := norm_scaled_le hR x; gcongr
    _ = _ := by ring

private theorem abs_cut_le (hχ : IsCutoffProfile χ) (L : ℝ) (φ : Space → ℝ) (x : Site) : |unitSource ε R (cutSource χ 1 L φ) x| ≤ |unitSource ε R φ x| := by
  have h := hχ.mem_Icc (L⁻¹ • scaledSite R x)
  simp only [unitSource, cutSource, one_mul, abs_mul]
  rw [abs_of_nonneg h.1]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h.2) (abs_nonneg _)

private theorem tendsto_cut (hχ : IsCutoffProfile χ) (φ : Space → ℝ) (x : Site) : Tendsto (fun L : ℝ => unitSource ε R (cutSource χ 1 L φ) x) atTop (𝓝 (unitSource ε R φ x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 ‖scaledSite R x‖)] with L hL
  have hL0 : 0 < L := by linarith [(le_max_left _ _).trans hL]
  have h : χ (L⁻¹ • scaledSite R x) = 1 := hχ.eq_one _ (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_le_iff₀ hL0, mul_one]
    exact (le_max_right _ _).trans hL)
  simp only [unitSource, cutSource, h, one_mul]

private theorem tendsto_value (H : IsGoodJet ε R T) (hχ : IsCutoffProfile χ) (hf : IsC2Source f) {l : ℕ} (hl : 1 ≤ l) (x : Fin l → Site) :
    Tendsto (fun L : ℝ => T l (unitSource ε R (cutSource χ 1 L f)) (Transfer.deltas x)) atTop (𝓝 (T l (unitSource ε R f) (Transfer.deltas x))) := by
  have hR : 0 < R := one_pos.trans_le H.one_le
  have h1 := H.isLocal _ hχ l hl _ (Transfer.isSource_unitSource (ε := ε) H.one_le hf) (Transfer.deltas x) fun j => Transfer.finite_support_single _
  refine (h1.comp (tendsto_id.const_mul_atTop hR)).congr' ?_
  filter_upwards with L
  simp only [Function.comp_apply, id_eq]
  congr 1
  funext y
  simp only [truncatedSource, unitSource, cutSource, scaledSite, one_mul, smul_smul, mul_inv]
  rw [mul_comm L⁻¹]
  ring

private theorem jetBound (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : IsGoodJet ε R T) {l : ℕ} (hl : 1 ≤ l) (hl' : 10 + 40 * l ≤ 400) : ∃ C, Transfer.JetBound T l 10 (40 * l) C := by
  obtain ⟨C, hC⟩ := Transfer.exists_jetBound hε H.one_le hl hl' (jetNorm ε R T l).toReal
  exact ⟨C, hC R ⟨H.one_le, le_rfl⟩ T (fun h hh => H.jet.linear l hl h hh) (by rw [ENNReal.ofReal_toReal (H.norm l hl).ne])⟩

/-- The limit of the first derivative. -/
private theorem limit_first (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : IsGoodJet ε R T) (hχ : IsCutoffProfile χ) {P : ℝ} (hP0 : ∀ z, P < ‖z‖ → χ z = 0) (hf : IsC2Source f) (hB : 0 ≤ B)
    (hu : ∀ z, HasJet (B * Real.exp (-‖z‖)) u z) : Summable (jetTerm T (unitSource ε R f) ![unitSource ε R u]) ∧
      Tendsto (fun L : ℝ => jetForm ε R T 1 (cutSource χ 1 L f) fun _ => cutSource χ 1 L u) atTop (𝓝 (jetSeries T (unitSource ε R f) ![unitSource ε R u])) := by
  obtain ⟨C, hC⟩ := jetBound hε H le_rfl (by norm_num)
  obtain ⟨a, ha, hdec⟩ := exists_decay (ε := ε) H.one_le hB hu 45
  have he : Transfer.Exponents 1 10 (40 * 1) 1 45 := ⟨by norm_num, by norm_num⟩
  have hW (x : Site) := weight_nonneg x
  have hslot {v : Field} (hv : ∀ x, |v x| ≤ |unitSource ε R u x|) : Transfer.Slots (n := 1) ![v] ![a] 1 45 0 := by
    refine ⟨fun x => ?_, fun j x => ?_⟩
    · simpa using (hv x).trans (hdec x)
    · have h1 := (hv x).trans (hdec x)
      have h2 : (PathPosed.siteWeight x ^ 45)⁻¹ ≤ PathPosed.siteWeight x ^ 1 := (inv_le_one_of_one_le₀ (one_le_pow₀ (hW x))).trans (one_le_pow₀ (hW x))
      have h3 : j = 0 := Subsingleton.elim _ _
      subst h3
      simpa using h1.trans (mul_le_mul_of_nonneg_left h2 ha)
  set A := max 1 (9 * c2Amplitude f 0) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hgr : Transfer.GrowsBy A (unitSource ε R f) := fun x => (growth hε H.one_le hf x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [hW x]))
  refine ⟨Transfer.summable_jetTerm hC he hA1 hgr (hslot fun _ => le_rfl), ?_⟩
  have h1 := Transfer.tendsto_jetSeries (F := atTop) (hs := fun L : ℝ => unitSource ε R (cutSource χ 1 L f)) (vs := fun L : ℝ => ![unitSource ε R (cutSource χ 1 L u)]) (v := ![unitSource ε R u]) hC he hA1
    (fun L x => (abs_cut_le hχ L f x).trans (hgr x)) (fun L => hslot fun x => abs_cut_le hχ L u x) (fun x => tendsto_value H hχ hf le_rfl x) fun j x => by
      have h3 : j = 0 := Subsingleton.elim _ _
      subst h3
      simpa using tendsto_cut hχ u x
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  obtain ⟨P', -, -, hP'⟩ := exists_profile_bound hχ
  have hL0 : 0 < L := by linarith
  have hs := (cutSource_source hχ hP' ⟨zero_le_one, le_rfl⟩ hL hf).1
  have h2 := (Transfer.jetSeries_eq_of_linear (H.jet.linear 1 le_rfl _ (Transfer.isSource_unitSource (ε := ε) H.one_le hs)) (q := ![unitSource ε R (cutSource χ 1 L u)]) fun i => by
    have h3 : i = 0 := Subsingleton.elim _ _
    subst h3
    exact Transfer.finite_unitSource (one_pos.trans_le H.one_le) (cutSource_compact hP0 1 hL0 u)).2
  rw [h2, jetForm]
  congr 1
  funext i
  have h3 : i = 0 := Subsingleton.elim _ _
  subst h3
  rfl

/-- The limit of the second derivative at zero. -/
private theorem limit_second (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (H : IsGoodJet ε R T) (hχ : IsCutoffProfile χ) {P : ℝ} (hP0 : ∀ z, P < ‖z‖ → χ z = 0) (hf : IsC2Source f) (hB : 0 ≤ B)
    (hu : ∀ z, HasJet (B * Real.exp (-‖z‖)) u z) : Summable (jetTerm T 0 ![unitSource ε R u, unitSource ε R f]) ∧
      Tendsto (fun L : ℝ => jetForm ε R T 2 0 ![cutSource χ 1 L u, cutSource χ 1 L f]) atTop (𝓝 (jetSeries T 0 ![unitSource ε R u, unitSource ε R f])) := by
  obtain ⟨C, hC⟩ := jetBound hε H one_le_two (by norm_num)
  obtain ⟨a, ha, hdec⟩ := exists_decay (ε := ε) H.one_le hB hu 90
  have he : Transfer.Exponents 2 10 (40 * 2) 1 90 := ⟨by norm_num, by norm_num⟩
  have hW (x : Site) := weight_nonneg x
  have hslot {v h : Field} (hv : ∀ x, |v x| ≤ |unitSource ε R u x|) (hh : ∀ x, |h x| ≤ |unitSource ε R f x|) : Transfer.Slots (n := 2) ![v, h] ![a, 9 * c2Amplitude f 0] 1 90 0 := by
    refine ⟨fun x => ?_, fun j x => ?_⟩
    · exact (hv x).trans (hdec x)
    · have h2 : (PathPosed.siteWeight x ^ 90)⁻¹ ≤ PathPosed.siteWeight x ^ 1 := (inv_le_one_of_one_le₀ (one_le_pow₀ (hW x))).trans (one_le_pow₀ (hW x))
      fin_cases j
      · exact ((hv x).trans (hdec x)).trans (mul_le_mul_of_nonneg_left h2 ha)
      · exact (hh x).trans ((growth hε H.one_le hf x).trans (le_of_eq (by rw [pow_one]; rfl)))
  have hgr : Transfer.GrowsBy 1 0 := fun x => by simpa using zero_le_one.trans (hW x)
  refine ⟨Transfer.summable_jetTerm hC he le_rfl hgr (hslot (fun _ => le_rfl) fun _ => le_rfl), ?_⟩
  have h1 := Transfer.tendsto_jetSeries (F := atTop) (hs := fun _ : ℝ => (0 : Field)) (vs := fun L : ℝ => ![unitSource ε R (cutSource χ 1 L u), unitSource ε R (cutSource χ 1 L f)]) (v := ![unitSource ε R u, unitSource ε R f]) hC he le_rfl
    (fun _ => hgr) (fun L => hslot (fun x => abs_cut_le hχ L u x) fun x => abs_cut_le hχ L f x) (fun x => tendsto_const_nhds) fun j x => by
      fin_cases j
      · simpa using tendsto_cut hχ u x
      · simpa using tendsto_cut hχ f x
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hL0 : 0 < L := by linarith
  have h0 : IsSource (0 : Field) := ⟨0, fun x => by simp⟩
  have hR0 := one_pos.trans_le H.one_le
  have h2 := (Transfer.jetSeries_eq_of_linear (H.jet.linear 2 one_le_two _ h0) (q := ![unitSource ε R (cutSource χ 1 L u), unitSource ε R (cutSource χ 1 L f)]) fun i => by
    fin_cases i
    · exact Transfer.finite_unitSource hR0 (cutSource_compact hP0 1 hL0 u)
    · exact Transfer.finite_unitSource hR0 (cutSource_compact hP0 1 hL0 f)).2
  have h3 : unitSource ε R (0 : Space → ℝ) = 0 := by funext x; simp [unitSource]
  rw [h2, jetForm, h3]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **The bound of the first derivative**, line 5390. -/
theorem exists_first_order : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε R : ℝ} {T : SourceJet}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodJet ε R T → ∀ {f u : Space → ℝ} {B G : ℝ}, IsC2Source f → ContDiff ℝ 2 u → 0 ≤ B → 0 ≤ G →
    (∀ z, HasJet (B * Real.exp (-‖z‖)) u z) → jetNorm ε R T 1 ≤ ENNReal.ofReal G →
      Summable (jetTerm T (unitSource ε R f) ![unitSource ε R u]) ∧ |jetSeries T (unitSource ε R f) ![unitSource ε R u]| ≤ K * B * G * (1 + c2Amplitude f 0) ^ 40 := by
  obtain ⟨χ, hχ⟩ := Transfer.exists_cutoffProfile
  obtain ⟨P, -, hP0, -⟩ := exists_profile_bound hχ
  obtain ⟨K, hK, key⟩ := exists_cut_value 0 40 (by norm_num) (by norm_num) hχ
  refine ⟨K, hK, ?_⟩
  intro ε R T hε H f u B G hf hu hB hG huj hT
  obtain ⟨h1, h2⟩ := limit_first hε H hχ hP0 hf hB huj
  refine ⟨h1, le_of_tendsto h2.abs ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have h3 := (key hε H hf hu hB huj ⟨zero_le_one, le_rfl⟩ hL (fun _ => cutSource χ 1 L u) rfl fun i => i.elim0).trans (mul_le_mul_right hT _)
  have hf0 := c2Amplitude_nonneg f 0
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3.trans (le_of_eq (by ring))

/-- The bound of the second derivative at zero, in one direction that decays and one that grows. -/
theorem exists_pair_order : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε R : ℝ} {T : SourceJet}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodJet ε R T → ∀ {f u : Space → ℝ} {B G : ℝ}, IsC2Source f → ContDiff ℝ 2 u → 0 ≤ B → 0 ≤ G →
    (∀ z, HasJet (B * Real.exp (-‖z‖)) u z) → jetNorm ε R T 2 ≤ ENNReal.ofReal G →
      Summable (jetTerm T 0 ![unitSource ε R u, unitSource ε R f]) ∧ |jetSeries T 0 ![unitSource ε R u, unitSource ε R f]| ≤ K * B * G * (1 + c2Amplitude f 0) ^ 81 := by
  obtain ⟨χ, hχ⟩ := Transfer.exists_cutoffProfile
  obtain ⟨P, -, hP0, -⟩ := exists_profile_bound hχ
  obtain ⟨K, hK, key⟩ := exists_cut_value 1 80 (by norm_num) (by norm_num) hχ
  refine ⟨K, hK, ?_⟩
  intro ε R T hε H f u B G hf hu hB hG huj hT
  obtain ⟨h1, h2⟩ := limit_second hε H hχ hP0 hf hB huj
  refine ⟨h1, le_of_tendsto h2.abs ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have h3 := (key hε H hf hu hB huj ⟨le_rfl, zero_le_one⟩ hL ![cutSource χ 1 L u, cutSource χ 1 L f] rfl fun i => by fin_cases i; rfl).trans (mul_le_mul_right hT _)
  have z0 : cutSource χ 0 L f = 0 := by funext z; simp [cutSource]
  have hf0 := c2Amplitude_nonneg f 0
  rw [z0, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3.trans (le_of_eq (by ring))

/-- Taylor's formula along the cut sources. -/
private theorem taylor_cut (H : IsGoodJet ε R T) (h0 : ∀ q : Fin 1 → Field, (∀ i, (q i).support.Finite) → T 1 0 q = 0) (hχ : IsCutoffProfile χ) {L : ℝ} (hL : 1 ≤ L) (hf : IsC2Source f) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |jetForm ε R T 3 (cutSource χ s L f) ![cutSource χ 1 L u, cutSource χ 1 L f, cutSource χ 1 L f]| ≤ M) :
    |jetForm ε R T 1 (cutSource χ 1 L f) (fun _ => cutSource χ 1 L u) - jetForm ε R T 2 0 ![cutSource χ 1 L u, cutSource χ 1 L f]| ≤ M := by
  obtain ⟨P, -, hP0, hP⟩ := exists_profile_bound hχ
  have hL0 : 0 < L := by linarith
  have hcu := cutSource_compact hP0 1 hL0 u
  have hcf := cutSource_compact hP0 1 hL0 f
  have hsrc := fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) => (cutSource_source hχ hP hs hL hf).1
  have e2 : (Fin.snoc (α := fun _ => Space → ℝ) (fun _ : Fin 1 => cutSource χ 1 L u) (cutSource χ 1 L f) : Fin 2 → Space → ℝ) = ![cutSource χ 1 L u, cutSource χ 1 L f] := by funext i; fin_cases i <;> rfl
  have e3 : (Fin.snoc (α := fun _ => Space → ℝ) ![cutSource χ 1 L u, cutSource χ 1 L f] (cutSource χ 1 L f) : Fin 3 → Space → ℝ) = ![cutSource χ 1 L u, cutSource χ 1 L f, cutSource χ 1 L f] := by funext i; fin_cases i <;> rfl
  have d1 (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) := hasDerivAt_cutSource H le_rfl hcf hsrc (t := fun _ : Fin 1 => cutSource χ 1 L u) (fun _ => hcu) hs
  have d2 (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) := hasDerivAt_cutSource H one_le_two hcf hsrc (t := ![cutSource χ 1 L u, cutSource χ 1 L f]) (fun i => by fin_cases i <;> assumption) hs
  simp only [e2] at d1
  simp only [e3] at d2
  have z0 : cutSource χ 0 L f = 0 := by funext z; simp [cutSource]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  set D := jetForm ε R T 2 0 ![cutSource χ 1 L u, cutSource χ 1 L f] with hD
  have b2 (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖jetForm ε R T 2 (cutSource χ s L f) ![cutSource χ 1 L u, cutSource χ 1 L f] - D‖ ≤ M := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx => (d2 x hx).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hM x ⟨hx.1, hx.2.le⟩) s hs
    rw [z0] at h
    exact h.trans (by nlinarith [hs.1, hs.2])
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => jetForm ε R T 1 (cutSource χ s L f) (fun _ => cutSource χ 1 L u) - s * D)
    (f' := fun s => jetForm ε R T 2 (cutSource χ s L f) ![cutSource χ 1 L u, cutSource χ 1 L f] - D) (C := M)
    (fun s hs => ((d1 s hs).sub (by simpa using (hasDerivAt_id s).mul_const D)).hasDerivWithinAt) fun s hs => b2 s ⟨hs.1, hs.2.le⟩
  have hz : jetForm ε R T 1 (cutSource χ 0 L f) (fun _ => cutSource χ 1 L u) = 0 := by
    have h3 : unitSource ε R (0 : Space → ℝ) = 0 := by funext x; simp [unitSource]
    rw [z0, jetForm, h3]
    exact h0 _ fun _ => Transfer.finite_unitSource (one_pos.trans_le H.one_le) hcu
  simpa [hz] using h

/-- **The expansion at the source zero**, line 5393. -/
theorem exists_second_order : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε R : ℝ} {T : SourceJet}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodJet ε R T → (∀ q : Fin 1 → Field, (∀ i, (q i).support.Finite) → T 1 0 q = 0) →
    ∀ {f u : Space → ℝ} {B G : ℝ}, IsC2Source f → ContDiff ℝ 2 u → 0 ≤ B → 0 ≤ G → (∀ z, HasJet (B * Real.exp (-‖z‖)) u z) → jetNorm ε R T 3 ≤ ENNReal.ofReal G →
      Summable (jetTerm T 0 ![unitSource ε R u, unitSource ε R f]) ∧
      |jetSeries T (unitSource ε R f) ![unitSource ε R u] - jetSeries T 0 ![unitSource ε R u, unitSource ε R f]| ≤ K * B * G * (1 + c2Amplitude f 0) ^ 122 := by
  obtain ⟨χ, hχ⟩ := Transfer.exists_cutoffProfile
  obtain ⟨P, -, hP0, -⟩ := exists_profile_bound hχ
  obtain ⟨K, hK, key⟩ := exists_cut_value 2 120 (by norm_num) (by norm_num) hχ
  refine ⟨K, hK, ?_⟩
  intro ε R T hε H h0 f u B G hf hu hB hG huj hT
  obtain ⟨-, h2⟩ := limit_first hε H hχ hP0 hf hB huj
  obtain ⟨h1, h3⟩ := limit_second hε H hχ hP0 hf hB huj
  refine ⟨h1, le_of_tendsto (h2.sub h3).abs ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hf0 := c2Amplitude_nonneg f 0
  refine taylor_cut H h0 hχ hL hf fun s hs => ?_
  have h4 := (key hε H hf hu hB huj hs hL ![cutSource χ 1 L u, cutSource χ 1 L f, cutSource χ 1 L f] rfl fun i => by fin_cases i <;> rfl).trans (mul_le_mul_right hT _)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  exact h4.trans (le_of_eq (by ring))

end Phi44Eps.Proofs.SpecificHeat
