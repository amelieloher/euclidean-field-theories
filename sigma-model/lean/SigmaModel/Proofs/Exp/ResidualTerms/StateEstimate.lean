module

public import SigmaModel.Proofs.Exp.ResidualTerms.StateWindows
public import SigmaModel.Proofs.Exp.ResidualTerms.StateAnalytic
public import SigmaModel.Proofs.Exp.ResidualTerms.ResidualReadout
public import SigmaModel.Proofs.Exp.ResidualTerms.ChordBudget
public import SigmaModel.Proofs.Exp.ResidualTerms.RotationTest

/-!
# The residual coefficient budget for a regular state (L1598–L1628)

The ordinary insertions use the small parent chord, whereas the residual
insertions use the exponentially small window defect. The endpoint estimate
uses either the tangent coordinate or the Gaussian mean.
-/

@[expose] public section

namespace SigmaModel.ResidualWalks

open Classical MeasureTheory Filter
open scoped Matrix Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {X : StepOn 𝕜 n G G'} (s : StepState n G G') (m : ℕ) (K : ℝ)
  (h : Inputs X m K) (hc : X.T.IsCoarse X.g X.T') (P : Finset G')

/-- The coefficient budget per fine starting site, prior to the geometry count. -/
noncomputable def stateBudget (n : ℕ) (b B e : ℝ) : ℝ :=
  let ε := e * B / (1 - e)
  |((n : ℝ) - 1) / 2| * ((1 + B * (Real.pi / 2)) * e / (1 - e)) +
    8 * (B * (ε * 16)) +
    2 * (|b / 2| * (ε * 50 +
      2 * (4 * (ε * 50) * (2 * (2 * B * 50)) ^ 2 +
        8 * (B * (ε * 16)) * (2 * (2 * B * 50)) ^ 3)))

/-- Summability of the scalar and insertion series at the output under consideration. -/
structure StateSeries (T : X.freeIn s P → Sph n) (ξ μ : X.freeIn s P → Amb n) : Prop where
  scalar0 : ∀ (R : Finset P) i j, Summable fun k : ℕ =>
    ResidualWalks.scalar0 (fun v => stateU X s h.grid hc P v R) k i j
  scalar1 : ∀ (R : Finset P) i j, Summable fun k : ℕ =>
    ∫ v in Set.Ioi (0 : ℝ),
      ResidualWalks.scalar1 (fun v => stateC X s h.grid hc P v R)
        (fun v => stateU X s h.grid hc P v R) v k i j
  integrable : ∀ (k : ℕ) (R : Finset P) i j, IntegrableOn
    (fun v => ResidualWalks.scalar1 (fun v => stateC X s h.grid hc P v R)
      (fun v => stateU X s h.grid hc P v R) v k i j) (Set.Ioi 0)
  trace : ∀ (R : Finset P) i j, Summable fun k : ℕ =>
    traceDifference (stateH X s h.grid hc P R) (stateA X s h.grid hc P R)
      (stateC X s h.grid hc P 0 R) T k i j
  tangentξ : ∀ (R : Finset P) i j, Summable fun k : ℕ =>
    tangentDifference (stateH X s h.grid hc P R) (stateA X s h.grid hc P R)
      (stateC X s h.grid hc P 0 R) T ξ k i j
  tangentμ : ∀ (R : Finset P) i j, Summable fun k : ℕ =>
    tangentDifference (stateH X s h.grid hc P R) (stateA X s h.grid hc P R)
      (stateC X s h.grid hc P 0 R) T μ k i j

/-- The common estimate for any parameter family whose endpoint jets have the needed bounds. -/
theorem state_estimate_factors (q : ℝ) (hq : 1 ≤ q) (hK : 1 ≤ K)
    (hbig : 1 ≤ X.big) (hu : 0 < X.u) (hsmallU : 162 * X.u ≤ 1)
    (hreg : wide X.g X.T' X.M 1 P ⊆ s.B) (hgood : X.IsGood s (wide X.g X.T' X.M 1 P))
    (r j : ℕ) (T : (Fin j → ℝ) → X.freeIn s P → Sph n)
    (ξ μ : (Fin j → ℝ) → X.freeIn s P → Amb n)
    (hT : ∀ x, ContDiffAt ℝ r (fun z => (T z x : Amb n)) 0)
    (hTd : ∀ x, Bg.jetNorm r (fun z => (T z x : Amb n) - X.walkT s P x) 0 ≤ 162 * X.u)
    (hTb : ∀ x, Bg.jetNorm r (fun z => (T z x : Amb n)) 0 ≤ 2)
    (hξ : ∀ x, ContDiffAt ℝ r (fun z => ξ z x) 0)
    (hξb : ∀ x, Bg.jetNorm r (fun z => ξ z x) 0 ≤ 5)
    (hμ : ∀ x, ContDiffAt ℝ r (fun z => μ z x) 0)
    (hμb : ∀ x, Bg.jetNorm r (fun z => μ z x) 0 ≤ 5)
    (he' : q ^ 2 * K * Real.exp (-(X.M : ℝ) / K) < 1)
    (hres : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      e * B / (1 - e) ≤ B)
    (hsmall : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      B * (650 * B * X.big ^ m * X.u + 16 * (e * B / (1 - e))) ≤ 1 / 8)
    (i : X.freeIn s P) :
    (∀ R, ContDiffAt ℝ r (fun z => residualAt X.b
      (fun v => stateC X s h.grid hc P v R) (fun v => stateU X s h.grid hc P v R)
      (stateH X s h.grid hc P R) (stateA X s h.grid hc P R) (T z) (ξ z) (μ z) i) 0) ∧
    jetMass q r 0 (fun z R => residualAt X.b
      (fun v => stateC X s h.grid hc P v R) (fun v => stateU X s h.grid hc P v R)
      (stateH X s h.grid hc P R) (stateA X s h.grid hc P R) (T z) (ξ z) (μ z) i) ≤
      stateBudget n X.b (q ^ 2 * K) (q ^ 2 * K * Real.exp (-(X.M : ℝ) / K)) ∧
    StateSeries s m K h hc P (T 0) (ξ 0) (μ 0) := by
  let B := q ^ 2 * K
  let e := B * Real.exp (-(X.M : ℝ) / K)
  let J := X.freeIn s P
  let w := 162 * X.u
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hK
  have he : 0 < e := by dsimp [e]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw' : w ≤ 162 * X.u := le_rfl
  have hw₁ : w ≤ 1 := hsmallU
  let chord (i k : J) (v : Fin j → ℝ) := -‖(T v i : Amb n) - T v k‖ ^ 2 / 2
  have hchord (i k : J) : ContDiffAt ℝ r (chord i k) 0 := by
    unfold chord
    have hh := (hT i).sub (hT k)
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (ContDiffAt.inner ℝ hh hh).neg.div_const 2
  have hcb (i k : J) : Bg.jetNorm r (chord i k) 0 ≤
      2 * ‖(X.walkT s P i : Amb n) - X.walkT s P k‖ + 4 * w := by
    have hh := square_chord_jet_le r 0 (fun v => (T v i : Amb n)) (fun v => (T v k : Amb n))
      (X.walkT s P i) (X.walkT s P k) w hw hw₁ (hT i) (hT k) (hTd i) (hTd k)
    have heq : chord i k = fun v => (-1 / 2 : ℝ) * ‖(T v i : Amb n) - T v k‖ ^ 2 := by
      funext v; ring
    rw [heq, jetNorm_const_mul_eq r 0 _ _ (by
      simp_rw [← real_inner_self_eq_norm_sq]
      exact ContDiffAt.inner ℝ ((hT i).sub (hT k)) ((hT i).sub (hT k)))]
    norm_num
    linarith
  have hcb₀ (i k : J) : Bg.jetNorm r (chord i k) 0 ≤ 16 := by
    have hd : ‖(X.walkT s P i : Amb n) - X.walkT s P k‖ ≤ 2 := (norm_sub_le _ _).trans
      (by simp; norm_num)
    linarith [hcb i k]
  let SA := stateA X s h.grid hc P
  let SC := stateC X s h.grid hc P
  let SU := stateU X s h.grid hc P
  let SH := stateH X s h.grid hc P
  have hN : JetRowBound q r 0 (entryFactor SA chord) (650 * B * X.big ^ m * X.u) := by
    have hh := jetRowBound_masked_factor q hq r 0 (blockIn X s h.grid hc P)
      (X.walkA s P) chord (650 * K * X.big ^ m * X.u) hchord ?_
    · have heq : q ^ 2 * (650 * K * X.big ^ m * X.u) =
          650 * B * X.big ^ m * X.u := by dsimp [B]; ring
      rw [heq] at hh
      exact hh
    intro i
    calc
      _ ≤ ∑ k, |X.walkA s P i k| *
          (2 * ‖(X.walkT s P i : Amb n) - X.walkT s P k‖ + 4 * w) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcb i k) (abs_nonneg _)
      _ = 2 * (∑ k, |X.walkA s P i k| * ‖(X.walkT s P i : Amb n) - X.walkT s P k‖) +
          4 * w * (∑ k, |X.walkA s P i k|) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ 2 * (K * X.big ^ m * X.u) + 4 * w * K :=
        add_le_add (mul_le_mul_of_nonneg_left (h.chords s P hreg hgood i) (by norm_num))
          (mul_le_mul_of_nonneg_left ((h.precision s P).1 i) (by positivity))
      _ ≤ _ := by
        have hwK := mul_le_mul_of_nonneg_right hw' (by linarith : 0 ≤ K)
        have hp : K * X.u ≤ K * X.big ^ m * X.u := by
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith : 0 ≤ K)
            (one_le_pow₀ hbig)) hu.le
        linarith
  have hunit (R : Finset P) := stateU_unit s m K h hc P R
  have hwinC (v : ℝ) (hv : 0 ≤ v) := stateC_rows s m K h hc P q hq v hv
  have hwinU (v : ℝ) (hv : 0 ≤ v) := stateU_rows s m K h hc P q hq v hv
  have hArow := stateA_rows s m K h hc P q hq
  have hAcol := stateA_columns s m K h hc P q hq
  have hC0 : RowBound q (SC 0) B := by simpa [SC, B] using hwinC 0 le_rfl
  have hU0 : RowBound q (SU 0) e := by simpa [SU, e, B] using hwinU 0 le_rfl
  have hU0' : RowBound q (fun R => (SU 0 R)ᵀ) e := by
    simpa [SU, e, B] using stateU_columns s m K h hc P q hq 0 le_rfl
  have hI := scalar1_integrable q e B hq he.le (by linarith : 0 ≤ B) SC SU
    hwinC hwinU (stateC_measurable s m K h hc P) (stateU_measurable s m K h hc P)
  obtain ⟨hs₀, hs₁, hScalar⟩ := scalar_residual_rows q e B hq he.le he' (by linarith) SC SU
    hwinC hwinU hI
  have heqChord (H : Finset P → Matrix J J ℝ) (v : Fin j → ℝ) (R : Finset P) :
      entryFactor H chord v R = chordMat (H R) (T v) := by
    ext i k
    unfold entryFactor chord chordMat
    ring
  have hbudget (Z : (Fin j → ℝ) → J → Amb n)
      (hZ : ∀ x, ContDiffAt ℝ r (fun v => Z v x) 0)
      (hZb : ∀ x, Bg.jetNorm r (fun v => Z v x) 0 ≤ 5) :
      let ε := e * B / (1 - e)
      JetRowBound q r 0
        (fun v R i k => ∑' l : ℕ, traceDifference (SH R) (SA R) (SC 0 R) (T v) l i k)
        (8 * (B * (ε * 16))) ∧
      (∀ᶠ v in 𝓝 0, ∀ R i k, Summable fun l : ℕ =>
        traceDifference (SH R) (SA R) (SC 0 R) (T v) l i k) ∧
      JetRowBound q r 0 (fun v R => directEntry (SH R - SA R) (Z v)) (ε * 50) ∧
      JetRowBound q r 0
        (fun v R i k => ∑' l : ℕ, tangentDifference (SH R) (SA R) (SC 0 R) (T v) (Z v) l i k)
        (2 * (4 * (ε * 50) * (2 * (2 * B * 50)) ^ 2 +
          8 * (B * (ε * 16)) * (2 * (2 * B * 50)) ^ 3)) ∧
      ∀ᶠ v in 𝓝 0, ∀ R i k, Summable fun l : ℕ =>
        tangentDifference (SH R) (SA R) (SC 0 R) (T v) (Z v) l i k := by
    intro ε
    let angle (i k : J) (v : Fin j → ℝ) := inner ℝ (tang (T v i : Amb n) (T v k)) (Z v i)
    let direct (i k : J) (v : Fin j → ℝ) := inner ℝ (Z v i) (Z v k)
    have ha (i k : J) : ContDiffAt ℝ r (angle i k) 0 := by
      unfold angle tang
      exact ContDiffAt.inner ℝ ((hT k).sub ((ContDiffAt.inner ℝ (hT i) (hT k)).smul (hT i))) (hZ i)
    have hab (i k : J) : Bg.jetNorm r (angle i k) 0 ≤ 50 :=
      (tangent_scalar_jet_le r 0 _ _ _ 5 (hT i) (hT k) (hZ i) (hTb i) (hTb k)
        (hZb i)).trans (by norm_num)
    have hd (i k : J) : ContDiffAt ℝ r (direct i k) 0 := ContDiffAt.inner ℝ (hZ i) (hZ k)
    have hdb (i k : J) : Bg.jetNorm r (direct i k) 0 ≤ 50 :=
      (jet_inner_le r _ _ 0 (hZ i) (hZ k)).trans
        ((mul_le_mul (hZb i) (hZb k) (Bg.JetNormNonneg.proof r _ 0) (by norm_num)).trans
          (by norm_num))
    obtain ⟨⟨htrace, hstrace⟩, hdir, htan, hsum⟩ :=
      residual_contraction_budgets q e B 50 (650 * B * X.big ^ m * X.u) r 0
      hq he he' hB (by norm_num) SA (SC 0) (SU 0) hArow hAcol hC0 hU0 hU0' hunit
      chord angle direct hchord hcb₀ ha hab hd hdb hN hres hsmall
    have heqAngle (H : Finset P → Matrix J J ℝ) (v : Fin j → ℝ) (R : Finset P) :
        entryFactor H angle v R = tangentEntry (H R) (T v) (Z v) := by
      ext i k
      simp [entryFactor, angle, tangentEntry, real_inner_smul_left]
    have heqDirect (H : Finset P → Matrix J J ℝ) (v : Fin j → ℝ) (R : Finset P) :
        entryFactor H direct v R = directEntry (H R) (Z v) := rfl
    simp only [heqChord, heqAngle, neg_neg, traceDifference, tangentDifference,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mul_assoc, SH, stateH]
      at htrace hstrace hdir htan hsum ⊢
    exact ⟨htrace, hstrace, hdir, htan, hsum⟩
  obtain ⟨htrace, hstrace, hDξ, hTξ, hsξ⟩ := hbudget ξ hξ hξb
  obtain ⟨_, _, hDμ, hTμ, hsμ⟩ := hbudget μ hμ hμb
  obtain ⟨hSmooth, hMass⟩ := residual_jet_mass q (zero_le_one.trans hq) r 0 X.b _ _ _ _
    SC SU SH SA T ξ μ hScalar htrace hDξ hDμ hTξ hTμ hsξ hsμ i
  exact ⟨hSmooth, hMass, ⟨hs₀, hs₁, hI, hstrace.self_of_nhds, hsξ.self_of_nhds, hsμ.self_of_nhds⟩⟩

theorem state_estimate (q : ℝ) (hq : 1 ≤ q) (hK : 1 ≤ K)
    (hbig : 1 ≤ X.big) (hu : 0 < X.u) (hu' : X.u ≤ X.u') (hu'' : X.u' ≤ 2 * X.u)
    (hsmallU : 162 * X.u ≤ 1) (hsmallμ : (9 : ℝ) ^ 9 * K * X.big ^ m * X.u ≤ 5)
    (hreg : wide X.g X.T' X.M 1 P ⊆ s.B) (hgood : X.IsGood s (wide X.g X.T' X.M 1 P))
    (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8) (A : Fin j → G' → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (he' : q ^ 2 * K * Real.exp (-(X.M : ℝ) / K) < 1)
    (hres : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      e * B / (1 - e) ≤ B)
    (hsmall : let B := q ^ 2 * K
      let e := B * Real.exp (-(X.M : ℝ) / K)
      B * (650 * B * X.big ^ m * X.u + 16 * (e * B / (1 - e))) ≤ 1 / 8)
    (i : X.freeIn s P) :
    (∀ R, ContDiffAt ℝ r (fun z => fullResidual X s h.grid hc P
      (rotateSpins A z s.V) R i) 0) ∧
    jetMass q r 0 (fun z R => fullResidual X s h.grid hc P (rotateSpins A z s.V) R i) ≤
      stateBudget n X.b (q ^ 2 * K) (q ^ 2 * K * Real.exp (-(X.M : ℝ) / K)) ∧
    StateSeries s m K h hc P (fun x => X.parent (rotateSpins A 0 s.V) x)
      (fun x => X.coord (rotateSpins A 0 s.V) s.q x)
      (fun x => X.mu {s with V := rotateSpins A 0 s.V} x) := by
  let B := q ^ 2 * K
  let e := B * Real.exp (-(X.M : ℝ) / K)
  let J := X.freeIn s P
  let w := (r + 1 : ℕ) * (X.u' * (j + 1))
  have hB : 1 ≤ B := by dsimp [B]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hK
  have he : 0 < e := by dsimp [e]; positivity
  have hu₀ : 0 < X.u' := hu.trans_le hu'
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw' : w ≤ 162 * X.u := by
    dsimp [w]
    have hr' : ((r + 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (by omega : r + 1 ≤ 9)
    have hj' : (j : ℝ) + 1 ≤ 9 := by exact_mod_cast (by omega : j + 1 ≤ 9)
    calc
      _ ≤ 9 * ((2 * X.u) * 9) := by gcongr
      _ = _ := by ring
  have hw₁ : w ≤ 1 := hw'.trans hsmallU
  have hw'' : X.u' * (j + 1 : ℝ) ≤ 1 := by
    refine le_trans ?_ hw₁
    dsimp [w]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
  let V z := rotateSpins A z s.V
  let T (z : Fin j → ℝ) (x : J) := X.parent (V z) x
  let ξ (z : Fin j → ℝ) (x : J) := X.coord (V z) s.q x
  let μ (z : Fin j → ℝ) (x : J) := X.mu {s with V := V z} x
  have hT (x : J) : ContDiffAt ℝ r (fun z => (T z x : Amb n)) 0 :=
    (spin_smooth A s.V (X.T.blockOf X.g X.T' x) r).contDiffAt
  have hTd (x : J) : Bg.jetNorm r (fun z => (T z x : Amb n) - X.walkT s P x) 0 ≤ w :=
    spin_displacement_jet A s.V (X.T.blockOf X.g X.T' x) X.u' hu₀ hw'' hA r
  have hTb (x : J) : Bg.jetNorm r (fun z => (T z x : Amb n)) 0 ≤ 2 :=
    (spin_jet A s.V (X.T.blockOf X.g X.T' x) X.u' hu₀ hw'' hA r).trans
      (by change 1 + w ≤ 2; linarith)
  have hξ (x : J) : ContDiffAt ℝ r (fun z => ξ z x) 0 := by
    unfold ξ StepOn.coord tang
    exact contDiffAt_const.sub ((ContDiffAt.inner ℝ (hT x) contDiffAt_const).smul (hT x))
  have hξb (x : J) : Bg.jetNorm r (fun z => ξ z x) 0 ≤ 5 := by
    have hh := jet_tang_le r (fun z => (T z x : Amb n)) (fun _ => (s.q x : Amb n))
      0 (hT x) contDiffAt_const
    refine hh.trans ?_
    rw [jet_const_vec]
    simp
    nlinarith [Bg.JetNormNonneg.proof r (fun z => (T z x : Amb n)) 0, hTb x]
  have hμtest (x : J) : JetAt r X.u' (fun V => X.mu {s with V := V} x) s.V
      (K * X.big ^ m * X.u) := by
    have hx := (mem_freeIn_iff X s h.grid hc P x).mp x.property
    have hsub : wide X.g X.T' X.M 1 {X.T.blockOf X.g X.T' x} ⊆ wide X.g X.T' X.M 1 P :=
      wide_mono le_rfl (Finset.singleton_subset_iff.mpr hx.2)
    have hh := h.mean s _ (hsub.trans hreg) (good_mono X hsub hgood) _ hx.1 rfl
    exact ⟨fun k B => (hh.1 k B).of_le (by exact_mod_cast hr),
      fun k hk => hh.2 k (hk.trans hr)⟩
  have hμ (x : J) : ContDiffAt ℝ r (fun z => μ z x) 0 := (hμtest x).1 j A
  have hμb (x : J) : Bg.jetNorm r (fun z => μ z x) 0 ≤ 5 := by
    refine (jet_test_bound (hμtest x) A hA).trans ?_
    refine le_trans ?_ hsmallμ
    have hr₁ : ((r + 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (by omega : r + 1 ≤ 9)
    have hj₁ : (j : ℝ) + 1 ≤ 9 := by exact_mod_cast (by omega : j + 1 ≤ 9)
    have hp : (j + 1 : ℝ) ^ r ≤ 9 ^ 8 :=
      (pow_le_pow_left₀ (by positivity) hj₁ r).trans (pow_le_pow_right₀ (by norm_num) hr)
    have hkn : 0 ≤ K * X.big ^ m * X.u := by positivity
    calc
      _ ≤ 9 * ((K * X.big ^ m * X.u) * 9 ^ 8) :=
        mul_le_mul hr₁ (mul_le_mul_of_nonneg_left hp hkn) (by positivity) (by norm_num)
      _ = _ := by ring
  exact state_estimate_factors s m K h hc P q hq hK hbig hu hsmallU hreg hgood r j T ξ μ hT
    (fun x => (hTd x).trans hw') hTb hξ hξb hμ hμb he' hres hsmall i

end SigmaModel.ResidualWalks


