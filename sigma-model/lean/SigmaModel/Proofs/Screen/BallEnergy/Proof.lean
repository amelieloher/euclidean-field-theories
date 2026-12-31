module

public import SigmaModel.Statements.Screen.Local
public import SigmaModel.Statements.Bg.Forms.Fibred
public import SigmaModel.Statements.FormCalc.Score
import SigmaModel.Proofs.Screen.BallEnergy.FibreEnergy
import SigmaModel.Proofs.Screen.BallEnergy.Geometry
import SigmaModel.Proofs.Screen.BallEnergy.Rotation
import SigmaModel.Proofs.Screen.BallEnergy.Summation
import SigmaModel.Proofs.Screen.BallEnergy.WeightedLaw

/-!
# ScreenBallEnergy

The ball energy estimate from L5802–L5808, also used at L6308–L6311.
We apply the tail estimate from L5773–L5776 to bands of tile anchors
of width `⌈r⌉` and sum their square-root energies.
-/

public section

namespace SigmaModel.ScreenBallEnergy

open MeasureTheory FormCalc Bg
open scoped ENat

variable {n t w : ℕ}

private noncomputable def tileAmplitude {X : Finset (Site t w)} (β : ℝ) (s : X → ℝ)
    (Q : Finset (Site t w)) (h : ℕ) (x : X) : ℝ :=
  if (x : Site t w) ∈ tileSites Q h then √β / s x else 0

private theorem tileRotation_eq {X : Finset (Site t w)} (ν : Measure (Config X n))
    (β : ℝ) (s : X → ℝ) (Q : Finset (Site t w)) (h : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    screenRotation ν β s
      (Finset.univ.filter fun x : X => (x : Site t w) ∈ Q.biUnion (fun a => square a h)) A =
      cls ν (rotArr (tileAmplitude β s Q h) (fun _ => A)) := by
  have h_amp :
      (fun x : X => if x ∈ Finset.univ.filter
          (fun y : X => (y : Site t w) ∈ Q.biUnion (fun a => square a h))
        then √β / s x else 0) = tileAmplitude β s Q h := by
    funext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tileAmplitude, tileSites]
    split_ifs with hx <;> simp [hx]
  unfold screenRotation
  rw [h_amp]

private theorem tileRotation_sum {X Q : Finset (Site t w)} {ν : Measure (Config X n)}
    [IsFiniteMeasure ν] {y : Site t w} {h m : ℕ} (β : ℝ) (s : X → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (square a h) (square b h)) :
    cls ν (rotArr (tileAmplitude β s Q h) (fun _ => A)) =
      ∑ k ∈ Q.image (bandIndex y m),
        cls ν (rotArr (tileAmplitude β s (Q.filter (bandIndex y m · = k)) h) (fun _ => A)) := by
  classical
  let W (k : ℕ) := rotArr (tileAmplitude β s (Q.filter (bandIndex y m · = k)) h) (fun _ => A)
  rw [← continuous_cls_sum _ W (fun _ => continuous_rotation A _)]
  congr 1
  funext q I
  rw [Finset.sum_apply, Finset.sum_apply]
  let x := (I 0).1
  by_cases hx : (x : Site t w) ∈ tileSites Q h
  · obtain ⟨k, hk, hxk⟩ := exists_mem_band (m := m) (y := y) hx
    rw [Finset.sum_eq_single_of_mem k hk]
    · simp [W, rotArr, oneArr, tileAmplitude, ← show x = (I 0).1 from rfl, hx, hxk]
    · intro j _ hj
      have hxj : (x : Site t w) ∉ tileSites (Q.filter (bandIndex y m · = j)) h :=
        fun hz => hj (band_unique hQ hz hxk)
      simp [W, rotArr, oneArr, tileAmplitude, ← show x = (I 0).1 from rfl, hxj]
  · have hzero (k : ℕ) :
        (x : Site t w) ∉ tileSites (Q.filter (bandIndex y m · = k)) h := by
      intro hk
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hk
      exact hx (Finset.mem_biUnion.mpr ⟨a, (Finset.mem_filter.mp ha).1, hxa⟩)
    simp [W, rotArr, oneArr, tileAmplitude, ← show x = (I 0).1 from rfl, hx, hzero]

private theorem smooth_tile_source {X Q : Finset (Site t w)}
    (β : ℝ) (s : X → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (h : ℕ) :
    ∃ W : Smooth ℝ X n 1, W.val = rotArr (tileAmplitude β s Q h) (fun _ => A) ∧
      (∀ q (x : X) (i : Fin n), (x : Site t w) ∉ tileSites Q h →
        W.val q (fun _ => (x, i)) = 0) ∧
      ∀ q q', (∀ x : X, (x : Site t w) ∈ tileSites Q h → q x = q' x) → W.val q = W.val q' := by
  obtain ⟨W, hW⟩ := exists_smooth_rotation A hA (tileAmplitude β s Q h)
  refine ⟨W, hW, ?_, ?_⟩
  · intro q x i hx
    simp [hW, rotArr, oneArr, tileAmplitude, hx]
  · intro q q' hqq'
    rw [hW]
    funext I
    by_cases hx : ((I 0).1 : Site t w) ∈ tileSites Q h
    · simp [rotArr, oneArr, hqq' (I 0).1 hx]
    · simp [rotArr, oneArr, tileAmplitude, hx]

private theorem band_cost_bound (H : SitePairBounds.Stmt) {X P Q : Finset (Site t w)}
    {y : Site t w} {β c C r : ℝ} {h m k : ℕ} {ν : Measure (Config X n)}
    (s : X → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hh : h ≤ m) (hr : r ≤ m) (hP : P ⊆ screenBall X y r)
    (h_tail : ∀ j : ℕ,
      let U := cls ν (rotArr (tileAmplitude β s (Q.filter (bandIndex y m · = k)) h)
        (fun _ => A))
      (∑ x : X, if (j : ℕ∞) ≤ screenDistSet P
        (tileSites (Q.filter (bandIndex y m · = k)) h) x then
          labelCost (fun x => s x / √β) U x else 0) ≤
        C * Real.exp (-c * j / h) * minCost (fun x => s x / √β) U)
    (hh₀ : 0 < h) :
    let U := cls ν (rotArr (tileAmplitude β s (Q.filter (bandIndex y m · = k)) h)
      (fun _ => A))
    restrictedCost (fun x => s x / √β)
      (Finset.univ.filter fun x : X => x.val ∈ screenBall X y r) U ≤
      max 1 C * Real.exp (-c * k) * minCost (fun x => s x / √β) U := by
  intro U
  let v := fun x => s x / √β
  let S := Finset.univ.filter fun x : X => x.val ∈ screenBall X y r
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
    exact (restrictedCost_le_minCost H v S U).trans
      (le_mul_of_one_le_left (sq_nonneg _) (le_max_left ..))
  · let D := tileSites (Q.filter (bandIndex y m · = k)) h
    let T := Finset.univ.filter fun x : X => ((k * h : ℕ) : ℕ∞) ≤ screenDistSet P D x
    have hST : S ⊆ T := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, band_tail hh hr hk hP
        (Finset.mem_filter.mp hx).2⟩
    have hsum : restrictedCost v S U ≤ restrictedCost v T U :=
      Finset.sum_le_sum_of_subset_of_nonneg hST fun x _ _ => labelCost_nonneg H v U x
    have hT := h_tail (k * h)
    dsimp only at hT
    have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh₀.ne'
    have hexp : -c * ((k * h : ℕ) : ℝ) / (h : ℝ) = -c * k := by
      rw [Nat.cast_mul, ← mul_assoc, mul_div_cancel_right₀ _ hh']
    rw [hexp, ← Finset.sum_filter] at hT
    exact hsum.trans (hT.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le) (sq_nonneg _)))

private theorem integrate_bands {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Finset ℕ) (E M : ℕ → Ω → ℝ) (G : Ω → ℝ) {c C K T h r m : ℝ}
    (hC : 0 < C) (hK : 0 ≤ K) (hT : 0 < T) (hh : 0 ≤ h) (hm : 0 ≤ m) (hmr : m ≤ 2 * r)
    (hE : ∀ k, Integrable (E k) μ) (hM : ∀ k, Integrable (M k) μ) (hG : Integrable G μ)
    (hE₀ : ∀ k η, 0 ≤ E k η) (hG₀ : ∀ η, 0 ≤ G η)
    (h_pointwise : ∀ k η, E k η ≤ C * Real.exp (-c * k) * M k η)
    (h_minkowski : ∀ η, √(G η) ≤ ∑ k ∈ B, √(E k η))
    (h_total : ∀ k : ℕ, h ^ 2 * (∫ η, M k η ∂μ) ≤ K * (((k : ℝ) + 4) * m) ^ 2)
    (h_sum : (∑ k ∈ B, ((k : ℝ) + 4) * Real.exp (-c / 2) ^ k) ≤ T) :
    h ^ 2 * (∫ η, G η ∂μ) ≤ 4 * C * T ^ 2 * K * r ^ 2 := by
  have h_band (k : ℕ) :
      h * √(∫ η, E k η ∂μ) ≤ √C * √K * m * (((k : ℝ) + 4) * Real.exp (-c / 2) ^ k) := by
    have h_local : (∫ η, E k η ∂μ) ≤ C * Real.exp (-c * k) * (∫ η, M k η ∂μ) := by
      rw [← integral_const_mul]
      exact integral_mono (hE k) ((hM k).const_mul _) (h_pointwise k)
    rw [exp_band_sq] at h_local
    have hb := scaled_sqrt_bound (integral_nonneg (hE₀ k)) hC.le
      (pow_nonneg (Real.exp_pos _).le _) hK (mul_nonneg (by positivity) hm) h_local (h_total k)
    convert hb using 1
    ring
  have hMink := integral_sqrt_le_sum B E G (fun k _ => hE k) (fun k _ => hE₀ k)
    hG hG₀ h_minkowski
  have hroot : h * √(∫ η, G η ∂μ) ≤ √C * √K * (2 * r) * T := calc
    _ ≤ ∑ k ∈ B, h * √(∫ η, E k η ∂μ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hMink hh
    _ ≤ ∑ k ∈ B, √C * √K * m * (((k : ℝ) + 4) * Real.exp (-c / 2) ^ k) :=
      Finset.sum_le_sum fun k _ => h_band k
    _ = (√C * √K * m) * ∑ k ∈ B, ((k : ℝ) + 4) * Real.exp (-c / 2) ^ k :=
      by rw [Finset.mul_sum]
    _ ≤ (√C * √K * m) * T := mul_le_mul_of_nonneg_left h_sum (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmr (by positivity)) hT.le
  calc
    _ = (h * √(∫ η, G η ∂μ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg hG₀)]
    _ ≤ (√C * √K * (2 * r) * T) ^ 2 := by gcongr
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hK]
      ring

end SigmaModel.ScreenBallEnergy

namespace SigmaModel

open MeasureTheory FormCalc Bg ScreenBallEnergy
open scoped ENat

/-- The ball energy estimate, with the local tail and fibre energy inputs. -/
theorem ScreenBallEnergy.proof_of (tail : ScreenLocalTail.Stmt)
    (labels : Bg.FibreLabelsMeasurable.Stmt) (site : FormCalc.SitePairBounds.Stmt) :
    ScreenBallEnergy.Stmt := by
  intro n hn
  obtain ⟨c, C, hc, _, h_tail⟩ := tail n hn
  obtain ⟨T, hT, h_sum⟩ := band_sum_bound hc
  let C₁ : ℝ := max 1 C
  have hC₁ : 0 < C₁ := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨4 * C₁ * T ^ 2, by positivity, ?_⟩
  classical
  intro t w ht hw β h r K hβ hh hr hK X P y hP Q s A hA hTile hDis hs
    J _ hJ _ hLog μ _ V v hBound
  let m := ⌈r⌉₊
  have hh₀ : 0 < h := hh
  have hr₀ : 1 ≤ r := (show (1 : ℝ) ≤ h by exact_mod_cast hh).trans hr
  have hmR : r ≤ (m : ℝ) := Nat.le_ceil _
  have hhm : h ≤ m := Nat.cast_le.mp (hr.trans hmR)
  have hm₀ : 0 < m := hh₀.trans_le hhm
  have hm2 : (m : ℝ) ≤ 2 * r := (Nat.ceil_lt_add_one (zero_le_one.trans hr₀)).le.trans
    (by linarith)
  have hQ (Q' : Finset (Site t w)) (hQ' : Q' ⊆ Q) : tileSites Q' h ⊆ X \ P := by
    intro z hz
    obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.mp hz
    exact hTile a (hQ' ha) hza
  have hPX : P ⊆ X := fun x hx => (Finset.mem_filter.mp (hP hx)).1
  let band (k : ℕ) := Q.filter (bandIndex y m · = k)
  let B := Q.image (bandIndex y m)
  let S := Finset.univ.filter fun x : X => x.val ∈ screenBall X y r
  let E (Q' : Finset (Site t w)) η := restrictedCost v S (V Q' η)
  let M (Q' : Finset (Site t w)) η := minCost v (V Q' η)
  let ν (η : Config (Site t w) n) := screenWeightedLaw β X η J
  have hV (Q' : Finset (Site t w)) (η : Config (Site t w) n) :
      V Q' η = cls (ν η) (rotArr (tileAmplitude β s Q' h) (fun _ => A)) :=
    tileRotation_eq (ν η) β s Q' h A
  have hn₀ : 0 < n := by omega
  obtain ⟨κ, hκ, hκ_eq⟩ := weightedLaw_kernel hn₀ β X J hJ
  obtain ⟨L, hL, hMass⟩ := weightedLaw_mass_bound hn₀ β X J hJ
  have hFin (η) : IsFiniteMeasure (ν η) := by
    rw [show ν η = κ η from (hκ_eq η).symm]
    infer_instance
  have hIntegrable (Q') : Integrable (M Q') μ ∧ Integrable (E Q') μ := by
    let W := rotArr (tileAmplitude β s Q' h) (fun _ => A)
    have h := integrable_fibre_costs site labels μ κ hL
      (fun η => by rw [hκ_eq]; exact hMass η) v W (continuous_rotation A _)
    have hm_eq : (fun η => minCost v (cls (κ η) W)) = M Q' := by
      funext η
      exact (congrArg (fun ρ => minCost v (cls ρ W)) (hκ_eq η)).trans
        (congrArg (minCost v) (hV Q' η).symm)
    have he_eq : (fun η => restrictedCost v S (cls (κ η) W)) = E Q' := by
      funext η
      exact (congrArg (fun ρ => restrictedCost v S (cls ρ W)) (hκ_eq η)).trans
        (congrArg (restrictedCost v S) (hV Q' η).symm)
    exact ⟨hm_eq ▸ h.1, he_eq ▸ (h.2 S)⟩
  have hE₀ (Q') (η) : 0 ≤ E Q' η := restrictedCost_nonneg site v S (V Q' η)
  have h_pointwise (k : ℕ) (η : Config (Site t w) n) :
      E (band k) η ≤ C₁ * Real.exp (-c * k) * M (band k) η := by
    obtain ⟨f, hf, hfL, hfR, hfJ⟩ := hLog η
    obtain ⟨F, hF, hν⟩ := weightedLaw_score hn₀ hβ η J s (fun x => (hs x).1) f hf hfL hfR hfJ
    obtain ⟨W, hW, h_support, h_dep⟩ := smooth_tile_source β s A hA h (Q := band k)
    have hD := hQ (band k) (Finset.filter_subset _ _)
    have hDX : tileSites (band k) h ⊆ X := fun z hz => (Finset.mem_sdiff.mp (hD hz)).1
    have hDP : Disjoint P (tileSites (band k) h) :=
      Finset.disjoint_left.mpr fun z hzP hzD => (Finset.mem_sdiff.mp (hD hzD)).2 hzP
    have htail := h_tail t w ht hw β h X P (tileSites (band k) h) hβ
      (by exact_mod_cast hh) hPX hDX hDP η F s hF (fun x => (hs x).2) W h_support h_dep
    rw [← hν, hW] at htail
    simp only [E, M, hV]
    exact band_cost_bound site s A hhm hmR hP htail hh₀
  have h_total (k : ℕ) :
      (h : ℝ) ^ 2 * (∫ η, M (band k) η ∂μ) ≤ K * (((k : ℝ) + 4) * (m : ℝ)) ^ 2 := by
    let R : ℝ := (((k + 4) * m : ℕ) : ℝ)
    have hR₀ : r ≤ R := hmR.trans (by
      change (m : ℝ) ≤ (((k + 4) * m : ℕ) : ℝ)
      exact_mod_cast (Nat.le_mul_of_pos_left m (by omega : 0 < k + 4)))
    have h_cover := band_subset_ball (Q := Q) (y := y) (k := k) hm₀ hhm
      (fun z hz => (Finset.mem_sdiff.mp (hQ Q Finset.Subset.rfl hz)).1)
    simpa only [R, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      hBound R hR₀ (band k) (Finset.filter_subset _ _) h_cover
  have h_minkowski (η : Config (Site t w) n) :
      √(E Q η) ≤ ∑ k ∈ B, √(E (band k) η) := by
    have := hFin η
    have h_add : V Q η = ∑ k ∈ B, V (band k) η := by
      simp only [hV]
      exact tileRotation_sum β s A hDis
    simp only [E, h_add]
    exact restrictedCost_sum_sqrt site v S B (fun k => V (band k) η)
  have hfinal := integrate_bands B (fun k => E (band k)) (fun k => M (band k)) (E Q)
    hC₁ hK hT (Nat.cast_nonneg h) (Nat.cast_nonneg m) hm2
    (fun k => (hIntegrable (band k)).2) (fun k => (hIntegrable (band k)).1) (hIntegrable Q).2
    (fun k => hE₀ (band k)) (hE₀ Q) h_pointwise h_minkowski h_total (h_sum B)
  simpa only [C₁, E, S, restrictedCost, Finset.sum_filter] using hfinal

end SigmaModel
