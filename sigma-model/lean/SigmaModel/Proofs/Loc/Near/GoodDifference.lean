module

public import SigmaModel.Proofs.Loc.Near.CoverChanges
public import SigmaModel.Proofs.Loc.Near.CutoffScales
import SigmaModel.Proofs.Loc.Far.ActionOscillation
import SigmaModel.Proofs.Loc.Far.Scales
public import SigmaModel.Proofs.Loc.Near.DensityComparison
public import SigmaModel.Proofs.Loc.Near.GoodProbability
import SigmaModel.Proofs.Obs.Loads.Distance
import Mathlib.Tactic.Linarith

/-! The good-set finite differences for `LocDerivativeNear` (L2878, L2975–L3006). -/

public section

open Filter MeasureTheory

namespace SigmaModel.LocNear

private theorem filling_scale {b ε u m w : ℝ} (hb : 1 ≤ b) (hε : 0 < ε)
    (h4 : 4 / ε ≤ b) (hu : b⁻¹ ≤ u) (hm : b ^ 2 ≤ m) (hw : b ^ 2 ≤ w) :
    4 ≤ ε * u * m ∧ 1 ≤ w * ε * u := by
  have hb0 := zero_lt_one.trans_le hb
  have h4' := (div_le_iff₀ hε).mp h4
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg _
  have hU : 0 ≤ u := (inv_nonneg.mpr hb0.le).trans hu
  have hmin : b ^ 2 * (ε * b⁻¹) = b * ε := by field_simp
  have hh (y : ℝ) (hy : b ^ 2 ≤ y) : 4 ≤ y * (ε * u) := by
    calc
      _ ≤ b * ε := h4'
      _ = b ^ 2 * (ε * b⁻¹) := hmin.symm
      _ ≤ y * (ε * u) := mul_le_mul hy (mul_le_mul_of_nonneg_left hu hε.le)
        (by positivity) (hb2.trans hy)
  exact ⟨by linarith [hh m hm, mul_comm m (ε * u)], by linarith [hh w hw]⟩

/-- Uniform signed-cover oscillation on the good event of a given set of sites. -/
theorem good_difference (hTail : LocBondTail.Stmt) (hSparse : LocSparseProbability.Stmt)
    (hFill : LocRegionFilling.Stmt) (hDiff : LocCoverDifference.Stmt)
    (hOsc : LocExponentOscillation.Stmt) (hMarg : LocHistoryMarginals.Stmt) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
      ∀ (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ),
      LocRegularRules K φ L A C_L σ →
      ∀ P Dlog : ℝ, 1000 ≤ P → ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧
      ∀ Ksites : ℝ, ∃ b₀ : ℝ, 1 < b₀ ∧
      ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (i t w : ℕ) [NeZero t] [NeZero w], 0 < i → b 0 = β → (∀ k < i, 1 ≤ b k) →
      LocScaleRange n L P Dlog s i (b i) → (∀ k ≤ i, s.InRange k (b k)) → b₀ ≤ b i →
      LocDerivativeSides D t w (b i) →
      let X := rectChain (towerSide L t i) (towerSide L w i)
      let T := X.per i
      let μ := X.locMarginal (n := n) K.grid b β i
      let U := X.locAction (n := n) K.grid b β i
      let u := s.u i
      let z := Real.log (b i)
      K.IsAvailable s β b Y i X →
      ∀ S : Finset (X.Grp i), (S.card : ℝ) ≤ b i ^ Ksites →
      ∃ F : TermFamily ℝ n (X.Grp i), ∃ V : WeightFamily ℝ n (X.Grp i),
        F.IsRegular T 8 (s.M i) u 64 (s.δ i) ∧
        V.IsRegular T (s.M i) u 64 (s.ω i) ∧
        (Y i).Agrees T (min t w : ℝ) F V ∧
        (∀ q, X.observed K.grid b (X.gibbs β) i q =
          T.densityForm K.geom i K.sym (b i) u (K.poly i) (Y i).vol F V q) ∧
        ∃ good : Set (Config (X.Grp i) n), MeasurableSet good ∧
        μ goodᶜ ≤ ENNReal.ofReal (3 * Real.exp (-c * z ^ 12)) ∧
        ∀ base ∈ good,
          (∀ e : EdgeOf (X.Grp i),
            (∃ x ∈ S, (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤ z ^ 20) →
              ‖T.diff base e‖ ≤ (Real.sqrt (b i))⁻¹ * z ^ 8) ∧
          ∀ q, LocRegionNear base q ε u → (∀ x ∉ S, q x = base x) →
            |(U q + locExponent T K i (b i) u F false 0 base q) -
              (U base + locExponent T K i (b i) u F false 0 base base)| ≤ Real.exp (-b i) := by
  classical
  obtain ⟨E, hE, hOsc⟩ := hOsc
  let D := E + 13
  let p := (E : ℝ) + 11
  have hp : 1 ≤ p := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) E]
  have hEp : (E : ℝ) + 10 < p := by dsimp [p]; linarith
  refine ⟨D, by omega, ?_⟩
  intro n L _ hn hL K φ A C_L σ hK P Dlog hP
  obtain ⟨hGrid, hgrid, hSym, hv, hc₀, hPoly⟩ := hK
  obtain ⟨C₁, b₁, hC₁, hb₁, hX⟩ := hOsc n L hn hL K φ C_L σ hv hc₀ hPoly P Dlog hP
  let Q := 4 + 2 * stiffGamma n L
  have hγ : 0 ≤ stiffGamma n L := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  let C := max C₁ (2 * Q)
  have hC : 0 ≤ C := hC₁.le.trans (le_max_left _ _)
  have hEn : (1 : ℝ) ≤ E := by exact_mod_cast hE
  obtain ⟨ε, a₁, C', b₂, hε, hε1, ha₁, hC', hb₂, hΔ⟩ :=
    cover_changes hFill hDiff n hn C E 5 p hC hEn (by norm_num) hEp
  obtain ⟨a, ha, hTail⟩ := hTail n L hn hL φ A K C_L σ hGrid hgrid hv hc₀ hPoly P Dlog hP
  obtain ⟨a', b₃, ha', hb₃, hTail⟩ := hTail (ε / 2) (by positivity)
  obtain ⟨a'', C'', b₄, ha'', hC'', hb₄, hSparse⟩ := hSparse n hn p P a' hp hP ha'
  obtain ⟨c, hc, hgood⟩ := near_good_probability ha ha' ha'' hC'' P p hP hp
  refine ⟨ε, c, hε, hε1, hc, fun Ksites => ?_⟩
  have hlim := (near_cutoff_scales hε hP).and ((hgood Ksites).and
    (cover_error ha₁ hC' p Ksites hp))
  obtain ⟨bt, hbt⟩ := eventually_atTop.mp hlim
  let b₀ := max (max b₁ b₂) (max (max b₃ b₄) (max bt (max 2 (4 / ε))))
  refine ⟨b₀, hb₁.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro s β b Y i t w _ _ hi hβ hprev hrange hAll hb hside X T μ U u z hav S hS
  have hb₁' : b₁ ≤ b i := (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hb₂' : b₂ ≤ b i := (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hb₃' : b₃ ≤ b i := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hb))
  have hb₄' : b₄ ≤ b i := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hb))
  have hbig : max bt (max 2 (4 / ε)) ≤ b i :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  have hb1 : 1 ≤ b i := le_trans (by norm_num) ((le_max_left _ _).trans
    ((le_max_right _ _).trans hbig))
  obtain ⟨hs, hprob, hsmall⟩ := hbt _ ((le_max_left _ _).trans hbig)
  obtain ⟨hM, hMu, hu', _, hu, hω, hchord⟩ := hs s i hrange.2.1 hrange.2.2.2.2.2
  have hcompat : X.IsCompatible K.grid i := by
    rw [hgrid]
    exact rectChain_isCompatible φ L _ _ i (fun _ hk => towerSide_eq_mul L t hk)
      (fun _ hk => towerSide_eq_mul L w hk)
  have hreg (j : ℕ) (hj : j < i) : (K.grid j).IsRegular A ∧ 0 < b j := by
    rw [hgrid]
    exact ⟨hGrid, zero_lt_one.trans_le (hprev j hj)⟩
  set t' := towerSide L t i i with ht'
  set w' := towerSide L w i i with hw'
  have ht : t' = t := by simp [ht', towerSide]
  have hw : w' = w := by simp [hw', towerSide]
  let _ : NeZero t' := towerSide_neZero L t i i
  let _ : NeZero w' := towerSide_neZero L w i i
  change Periods (Site t' w') at T
  have hT : T = Periods.square t' w' := rfl
  obtain ⟨ht4, hw4, hs₁, hs₂⟩ := hside
  have hside' : b i ^ (p + 4) ≤ (min t' w' : ℝ) := by
    rw [ht, hw, le_min_iff]
    have he : p + 4 = (D + 2 : ℕ) := by dsimp [p, D]; push_cast; ring
    exact ⟨by rwa [he, Real.rpow_natCast], by rwa [he, Real.rpow_natCast]⟩
  have hlong : T.Long (min t w : ℝ) := by
    rw [hT, ← ht, ← hw]
    exact Periods.long_square _ _ _ (by exact_mod_cast min_le_left _ _)
      (by exact_mod_cast min_le_right _ _)
  obtain ⟨F, V, hF, hV, hAgrees, _, hdensity⟩ := hav i le_rfl (min t w) hlong
  have hρ := (hMarg n hn K.grid A b β i X hcompat hreg).2 ⟨i, Nat.lt_succ_self i⟩
  have hZ := LocDerivative.partition_pos X (n := n) (by omega : 0 < n) β
  have hcover := cover_eq_exp X K β u (Y i).vol b F V hZ hρ.2.1 hdensity
  let _ : IsProbabilityMeasure μ := hρ.2.2.1
  let l := ⌈b i ^ (p + 3)⌉₊
  have hl : b i ^ (p + 3) ≤ (l : ℝ) := Nat.le_ceil _
  have tail := hTail s β b Y i t w hβ (fun j hj => (hreg j hj).2)
    hrange hb₃' ht4 hw4 (Or.inr hav)
  have hmarks (I : Finset (EdgeOf (X.Grp i))) :
      μ {q | ∀ e ∈ I, ε * u / 2 < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-a' * I.card * z ^ (2 * P))) := by
    rw [show ε * u / 2 = ε / 2 * u by ring]
    exact (tail I).2
  have hsparse := hSparse (b i) u ε hb₄' hu hε t' w' l (ht.symm ▸ ht4) (hw.symm ▸ hw4)
    hside' hl μ hmarks
  obtain ⟨good, hgood, hμ, hG⟩ := hprob T μ S ε u hS
    (fun e => by simpa using (tail {e}).1)
    (fun e => by simpa using hmarks {e}) (fun x _ => hsparse x)
  refine ⟨F, V, hF, hV, hAgrees, hdensity, good, hgood, hμ, ?_⟩
  intro base hbase
  obtain ⟨hB, hmark, hSp⟩ := hG base hbase
  refine ⟨hB, fun q hnear hfixed => ?_⟩
  have hshort (e : EdgeOf (X.Grp i)) (he : e.1 ∈ S ∨ T.tip e ∈ S) : ‖T.diff base e‖ ≤ u / 2 := by
    have hz : 0 ≤ z ^ 20 := by positivity
    have hr : ∃ x ∈ S, (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤ z ^ 20 := by
      rcases he with h | h
      · exact ⟨_, h, by simpa [ObsLoads.graphDist_self] using hz⟩
      · exact ⟨_, h, by simpa [ObsLoads.graphDist_self] using hz⟩
    exact (hB e hr).trans <| hchord.trans (by nlinarith)
  have ht3 : 3 ≤ t' := by
    rw [ht]
    exact (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero NeZero.out) ht4)
  have hw3 : 3 ≤ w' := by
    rw [hw]
    exact (by decide : 3 ≤ 4).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero NeZero.out) hw4)
  have hm : 1 ≤ ⌈b i ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hw2 : b i ^ 2 ≤ (min t' w' : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hb1 (by push_cast; linarith)).trans hside'
  obtain ⟨hfill, htu⟩ := filling_scale hb1 hε ((le_max_right _ _).trans
    ((le_max_right _ _).trans hbig)) (reciprocal_sqrt_le_cutoff hb1 hu') (Nat.le_ceil _) hw2
  have hosc : LocSiteOscillation C E (b i) U
      (fun q => locExponent T K i (b i) u F false 0 q q) := by
    intro x q q' hqq
    refine ⟨?_, ?_⟩
    · cases i with
      | zero => omega
      | succ j =>
        have h := LocFar.actionOscillation hn X K.grid b β A j
          (fun k hk => hreg k (Nat.lt_succ_iff.mpr hk)) x q q' hqq
        have hh := (LocFar.strengthRatio hn hL hrange.1 hrange.2.2.2.1
          hrange.2.2.2.2.1 hAll).2 j (Nat.lt_succ_self j)
        exact h.trans (by
          have hcQ := le_max_right C₁ (2 * Q)
          nlinarith [mul_le_mul_of_nonneg_right hcQ (show 0 ≤ b (j + 1) by linarith)])
    · rw [Real.rpow_natCast]
      exact (hX s i (b i) hrange.1 hrange.2.1 hrange.2.2.1 hrange.2.2.2.1 hrange.2.2.2.2.1
        hrange.2.2.2.2.2 hb₁' T F hF x q q' hqq).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hQ := hΔ (b i) u (s.ω i) t' w' (s.M i) l hb₂' hu hu' hM hMu hside' hl hω
    ht3 hw3 hm hfill htu K i V F U hV hosc hcover hv.pos.2.2 base S hshort hmark hSp q hnear hfixed
  have herr : 0 ≤ C' * Real.exp (-a₁ * l / (s.M i : ℝ) ^ 2) := by positivity
  exact hQ.trans ((mul_le_mul_of_nonneg_right hS herr).trans
    (hsmall (s.M i) l hM hMu hl))

end SigmaModel.LocNear
