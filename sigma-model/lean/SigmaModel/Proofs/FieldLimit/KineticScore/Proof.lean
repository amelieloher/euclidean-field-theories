module

public import SigmaModel.Proofs.FieldLimit.KineticScore.Level
public import SigmaModel.Proofs.Spin.Smoothing.Action
public import SigmaModel.Proofs.Spin.Prediction.ChordBounds
public import SigmaModel.Proofs.FieldLimit.KineticScore.PathMoments
public import SigmaModel.Statements.Lift.Assembly

/-! # FieldKineticScore (L8036–L8049)
The local score differs from the remaining stiffness times the kinetic form by a
uniform fixed-moment bound. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace SigmaModel

open FieldKinetic SpinPredictionBounds SpinSmoothing Bg
noncomputable section

private theorem score_thresholds {A C c K J : ℝ} (hA : 0 < A) (hC : 1 ≤ C)
    (hc : 0 < c) (hK : 0 < K) (hJ : 0 < J) (d q : ℕ) :
    ∃ b₀ : ℝ, 2 ≤ b₀ ∧ ∀ b ≥ b₀,
      let σ := 1 + Real.log b
      3 ≤ σ ∧ (q : ℝ) ≤ Real.log b ^ (3/2 : ℝ) ∧
      (2 * (⌈σ^6⌉₊ : ℝ) + 1)^2 * (120 * A *
        (1 + (2 * (⌈σ^6⌉₊ : ℝ) + 1)^2 * (2 * (⌈σ^6⌉₊ : ℝ) * C))^5 *
          spinNoise b) ≤ 1 ∧
      (2 * (⌈σ^6⌉₊ : ℝ) + 1)^2 * (J * spinNoise b ^ 5 * σ ^ d) ≤ 1 ∧
      b * (K * Real.exp (-c * σ^5)) ≤ 1 := by
  have hev : ∀ᶠ b : ℝ in atTop,
      2 ≤ b ∧ Real.log b ≥ (q : ℝ) + 4 ∧
      (let σ := 1 + Real.log b
       let r := ⌈σ^6⌉₊
       (2 * (r : ℝ) + 1)^2 * (120 * A *
        (1 + (2 * (r : ℝ) + 1)^2 * (2 * r * C))^5 * spinNoise b) ≤ 1) ∧
      (let σ := 1 + Real.log b
       (2 * (⌈σ^6⌉₊ : ℝ) + 1)^2 * (J * spinNoise b ^ 5 * σ ^ d) ≤ 1) ∧
      b * (K * Real.exp (-c * (1 + Real.log b)^5)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop ((q : ℝ) + 4),
      polynomial_cutoff_small hA hC, remainder_cutoff_small d hJ, kernel_cutoff_small hc hK]
      with b hb hl hP hR hK'
    exact ⟨hb,hl,hP,hR,hK'⟩
  obtain ⟨t, ht⟩ := eventually_atTop.mp hev
  refine ⟨max 2 t, le_max_left _ _, fun b hb => ?_⟩
  obtain ⟨_, hl, hP, hR, hK'⟩ := ht b ((le_max_right _ _).trans hb)
  have hlog : 1 ≤ Real.log b := by linarith [Nat.cast_nonneg (α := ℝ) q]
  have hq : (q : ℝ) ≤ Real.log b ^ (3/2 : ℝ) := by
    calc
      _ ≤ Real.log b := by linarith
      _ = Real.log b ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) q],hq,hP,hR,hK'⟩

theorem FieldKineticScore.proof : FieldKineticScore.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ls,hLs,hs⟩ := SpinActionSmoothing.proof n hn φ hφ Ag F
  obtain ⟨Lc,hLc,hc⟩ := spatial_chords n hn φ Ag F
  refine ⟨max 4 (max Ls Lc), le_max_left _ _, ?_⟩
  intro L _ hL hd K A τ hA hreg κ C O ε P D M₀ hP hM₀
  have hL₄ : 4 ≤ L := (le_max_left _ _).trans hL
  have hL₃ : 3 ≤ L := by omega
  have hLs' : Ls ≤ L := (le_max_left Ls Lc).trans ((le_max_right _ _).trans hL)
  have hLc' : Lc ≤ L := (le_max_right Ls Lc).trans ((le_max_right _ _).trans hL)
  refine ⟨2, le_rfl, ?_⟩
  intro H hH p hp
  let p' : ℝ≥0 := ⟨p, by linarith⟩
  have hp' : 1 ≤ p' := by exact_mod_cast (show 1 ≤ p by linarith)
  let q := 2 * ⌈5 * p⌉₊
  have hqeven : Even q := even_two_mul _
  have hq₂ : 2 ≤ q := by
    have h : 1 ≤ ⌈5 * p⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
    dsimp [q]; omega
  have hqp : (5 * p : ℝ) ≤ q := by
    have h := Nat.le_ceil (5*p)
    dsimp [q]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) ⌈5*p⌉₊]
  obtain ⟨d, hs⟩ := hs L hLs' hd K A τ hA hreg P D H M₀ hP hH hM₀
  obtain ⟨Cj, Cs, Ps, hCj, hCs, hPs, hs⟩ := hs 1 one_pos
  obtain ⟨Cc,c,Pc,hCc,hcpos,hPc,hc⟩ :=
    hc L hLc' hd K A τ hreg P D M₀ H hP hM₀ hH
  obtain ⟨ck,Ck,hck,hCk,hkernel⟩ := SpinActionKernelSpec.proof F
  let Q := 2 * (Cc * (Real.sqrt q + 1))
  have hQ : 1 ≤ Q := by
    dsimp only [Q]
    nlinarith [mul_nonneg (show 0 ≤ Cc by linarith) (Real.sqrt_nonneg q)]
  let E₀ := Cs p'
  let E₁ := Q^2 * max 0 F.upper / F.rate^2
  let E₂ := 1 + M₀ * max 0 F.upper
  have hE₀ : 0 < E₀ := hCs p' hp'
  have hE₁ : 0 ≤ E₁ := by positivity
  have hE₂ : 0 ≤ E₂ := by positivity
  let C₀ := (n : ℝ) + 2 * n^2 * (E₀ + 2) + E₁ + E₂
  let P₀ := max 2 (max Ps Pc)
  refine ⟨C₀, P₀, by dsimp [C₀]; positivity,
    zero_lt_two.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Bs,hBs,hs⟩ := hs Pper ((le_max_left _ _).trans ((le_max_right _ _).trans hPper))
  obtain ⟨Bc,hBc,hc⟩ := hc Pper ((le_max_right _ _).trans ((le_max_right _ _).trans hPper))
  obtain ⟨T₀,hT₀,hthreshold⟩ := score_thresholds hA hQ hck hCk (hCj 6) (d 6) q
  obtain ⟨Tp,_,hTp,_,hpatch⟩ := strength_patch_large P D hP
  let B₀ := max (max Bs Bc) (M₀ + max T₀ Tp + 2*M₀+4)
  refine ⟨B₀,hBs.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro β b B Y s setup k t _ hk hB T X had hm z
  let μ := X.locMarginal (n := n) K.grid b β k
  let x := (X.per k).proj z
  have hsc : LocChordScales s L P D H M₀ β b B :=
    ⟨rfl, setup.beta_ge, setup.strength_zero, setup.strength⟩
  have hinput := setup.liftSpinActionInput
  have hBbig := (le_max_right _ _).trans hB
  have hbB := (abs_le.mp (setup.strength k hk).2.2)
  have hb : max T₀ Tp ≤ b k := by linarith
  have hb₂ : 2 ≤ b k := (hT₀.trans (le_max_left _ _)).trans hb
  have hB₂ : 2 ≤ B k := by linarith [hT₀.trans (le_max_left T₀ Tp)]
  have hMle : M₀ ≤ B k := by linarith [hT₀.trans (le_max_left T₀ Tp)]
  have hbB₂ : b k ≤ B k ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hB₂ (show 0 ≤ B k by linarith)]
  let σ := 1 + Real.log (b k)
  obtain ⟨hσ,hqmax,hpoly,hremBound,hcut⟩ := hthreshold (b k) ((le_max_left _ _).trans hb)
  have hlog := Real.log_nonneg (show 1 ≤ b k by linarith)
  have hσ₁ : 1 + Real.log (b k) / 2 ≤ σ := by dsimp [σ]; linarith
  have hσ₂ : σ ≤ 2 * (1 + Real.log (b k)) := by dsimp [σ]; linarith
  obtain ⟨_,hsize,hnoise,_,_,_,_⟩ := hpatch s k (b k) σ rfl rfl
    ((le_max_right _ _).trans hb) (setup.strength k hk).1 hσ₁ hσ₂
  have hcompat : X.IsCompatible (fun _ => ordinaryGrid φ L) k := setup.grid ▸ had.compatible
  have hside := rectChain_sides φ L T T k hcompat
  obtain ⟨hside₁,hside₂⟩ := margin_patch_sides hL₃
    ((le_max_left _ _).trans hPper) hB₂ hbB₂ hside hm
  have hsize' : 4 * (⌈σ^6⌉₊ : ℝ) + 1 ≤ b k :=
    (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) (by decide : 2 ≠ 0)).trans hsize
  have hLong : (X.per k).Long (4 * (⌈σ^6⌉₊ : ℝ) + 1) :=
    Periods.long_square _ _ _ (hsize'.trans hside₁) (hsize'.trans hside₂)
  have hreg' (j : ℕ) (hj : j < k) : (K.grid j).IsRegular Ag ∧ 0 < b j := by
    exact ⟨by rw [hreg.2.1]; exact hreg.1, zero_lt_one.trans_le
      (Tools.one_le_strength (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L))
        hH (setup.strength j (by omega)).1)⟩
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β k X had.compatible hreg').2
      ⟨k, by omega⟩ |>.2.2.1
  have hchord := hc β s.N b B Y κ C hinput hsc setup.form setup.tower k T T had hm
    ((le_max_right _ _).trans ((le_max_left _ _).trans hB))
  have hch := projected_chord_moments (X.per k) μ p' hp' (q : ℝ) 5
    hqp (D := Cc * (Real.sqrt q + 1)) (g := spinNoise (b k)) (by positivity) hnoise.le
    (fun y d => hchord y d q hqeven hq₂ hqmax)
  obtain ⟨R,hR,_,_,_,hRjet,hRscore⟩ := hs β s.N b B Y κ hinput hsc k hk
    ((le_max_left _ _).trans ((le_max_left _ _).trans hB)) σ hσ₁ hσ₂
  have hsco := hRscore T T had hm p' hp'
  have hsco' : SpinScoreLe K X β b k (fun a q =>
      spinActionMain K k σ (b k) (κ k) a q + spinActionTranslate R a q) p' E₀ := by
    intro w hw hu
    obtain ⟨hsm,hbound⟩ := hsco w hw hu
    refine ⟨hsm,hbound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    change E₀ * b k ^ (-(1:ℝ)) ≤ E₀
    rw [Real.rpow_neg (by linarith : 0 ≤ b k), Real.rpow_one]
    exact mul_le_of_le_one_right hE₀.le (inv_le_one_of_one_le₀ (by linarith))
  have hrem : ∀ w : LocWord (spinActionPatch σ 0) n, ∀ q : Config (spinActionPatch σ 0) n,
      w.IsUnit → w.length = 1 → |rotWord w R (ambientConfig q)| ≤
        Cj 6 * spinNoise (b k)^5 * σ^(d 6) := by
    intro w q hw hw₁
    have h := hRjet w q hw (by omega)
    rw [hw₁, pow_one] at h
    apply (mul_le_mul_iff_right₀ hnoise).mp
    calc
      _ = spinNoise (b k) * |rotWord w R (ambientConfig q)| := by ring
      _ ≤ _ := h
      _ = _ := by ring
  obtain ⟨U,hU,hUtrace⟩ :=
    SpinDivergence.marginal_action_extension (n := n) X K.grid b β Ag (by omega) k hreg'
  have hF := setup.form k
  have hFu : 0 ≤ F.upper := by simpa using hF.decay ∅
  have hfixed := level_fixed_score X K b β μ rfl p' hp' hσ hA.le (setup.coeff k) hQ
    (by linarith : 1 ≤ b k) hLong U hU hUtrace R hR hE₀.le
    hrem hsco' hch hpoly hremBound x
  have hrad := radial_lp (X.per k) hF (by linarith : 1 ≤ σ) (by linarith : 0 < b k)
    μ p' hp' x (zero_le_one.trans hQ) (fun v => by
      simpa only [x, map_add, Nat.cast_ofNat] using hch z v 2 (by decide) (by decide))
  have hrad' : _ ≤ ENNReal.ofReal E₁ := hrad.trans (ENNReal.ofReal_le_ofReal
    (by dsimp [E₁]; rw [max_eq_right hFu]))
  obtain ⟨habs,habsb⟩ := form_absolute_budget hF
  obtain ⟨_,_,hδ,hδsum⟩ := hkernel (κ k) hF σ (by linarith)
  have hforce (q : Config (X.Grp k) n) :
      ‖b k • (∑ v ∈ spinActionSites σ, spinActionKernel σ (κ k) v •
        (q (x + (X.per k).proj v) : Amb n)) -
          B k • ∑' v, κ k v • (q (x + (X.per k).proj v) : Amb n)‖ ≤ E₂ := by
    have h := force_error (X.per k) (spinActionSites σ)
      (fun _ hv => cut_kernel_support (by linarith : 1 ≤ σ) (κ k) hv)
      habs hδ (by linarith : 0 ≤ b k) (setup.strength k hk).2.2 habsb hδsum q x
    exact h.trans (by dsimp [E₂]; rw [max_eq_right hFu]; linarith)
  have hh := vector_score_lp X K.grid b β k hF (by linarith : 1 ≤ σ) U hU hUtrace x μ p' hp'
    (by omega) (by linarith : 0 ≤ E₀+2) hE₁ hE₂ hfixed hrad' hforce
  have eqp : ENNReal.ofReal p = (p' : ℝ≥0∞) := by
    change ENNReal.ofReal (p' : ℝ) = (p' : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  change eLpNorm _ (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C₀
  rw [eqp]
  refine (by simpa only [x, map_add] using hh : _ ≤ _).trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp [C₀]
  linarith

end
end SigmaModel
