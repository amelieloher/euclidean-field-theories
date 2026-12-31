module

public import SigmaModel.Proofs.FieldLimit.Observed.Prediction
public import SigmaModel.Proofs.FieldLimit.Observed.Combine
public import SigmaModel.Proofs.FieldLimit.Observed.Local
public import SigmaModel.Proofs.Spin.MeanLinear.Closed.SpinMeanLinearComparison
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! FieldObservedAverage, L7981–L7985: the signed comparison of the smooth
microscopic mean with the descendant-averaged free predictor. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

open FieldObserved

noncomputable section

private theorem scale_budget {b B M Cs D U V : ℝ} (hM : 0 < M) (hCs : 0 ≤ Cs)
    (hD : 0 ≤ D) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hB : 2 * M + 2 ≤ B) (hclose : |b - B| ≤ M) :
    Real.sqrt B * (2 * (Cs * spinNoise b) * U +
      (Cs * spinNoise b ^ 3 + D / B + Cs * spinNoise b ^ 2) * V) ≤
      (20 * Cs + D + 1) * (U + (Real.sqrt B)⁻¹ * V) := by
  have hb : B / 2 ≤ b := by have := abs_le.mp hclose; linarith
  have hb₁ : 1 ≤ b := by linarith
  have hBp : 0 < B := by linarith
  have hr : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBp
  have hbr : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt B ≤ 2 * Real.sqrt b := by
    apply (sq_le_sq₀ hr.le (by positivity)).mp
    rw [Real.sq_sqrt hBp.le, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ b)]
    linarith
  have hn : spinNoise b ≤ 2 * (Real.sqrt B)⁻¹ := by
    rw [spinNoise, ← one_div, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ hbr hr).mpr
    simpa using hsq
  have hn1 : spinNoise b ≤ 1 := by
    unfold spinNoise
    apply inv_le_one_of_one_le₀
    simpa using Real.sqrt_le_sqrt hb₁
  have hnn : 0 ≤ spinNoise b := by unfold spinNoise; positivity
  have hn2 : spinNoise b ^ 2 ≤ 4 / B := by
    calc
      _ ≤ (2 * (Real.sqrt B)⁻¹) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, inv_pow, Real.sq_sqrt hBp.le]; ring
  have hn3 : spinNoise b ^ 3 ≤ 4 / B :=
    (by nlinarith only [mul_le_mul_of_nonneg_left hn1 (sq_nonneg (spinNoise b))] :
      spinNoise b ^ 3 ≤ spinNoise b ^ 2).trans hn2
  have h₁ : Real.sqrt B * (2 * (Cs * spinNoise b)) ≤ 4 * Cs := by
    calc
      _ ≤ Real.sqrt B * (2 * (Cs * (2 * (Real.sqrt B)⁻¹))) := by gcongr
      _ = _ := by field_simp; ring
  have h₂ : Real.sqrt B * (Cs * spinNoise b ^ 3 + D / B + Cs * spinNoise b ^ 2) ≤
      (8 * Cs + D) * (Real.sqrt B)⁻¹ := by
    calc
      _ ≤ Real.sqrt B * (Cs * (4 / B) + D / B + Cs * (4 / B)) := by gcongr
      _ = _ := by field_simp; nlinarith [Real.sq_sqrt hBp.le]
  calc
    _ ≤ (4 * Cs) * U + ((8 * Cs + D) * (Real.sqrt B)⁻¹) * V := by
      calc
        _ = (Real.sqrt B * (2 * (Cs * spinNoise b))) * U +
          (Real.sqrt B * (Cs * spinNoise b ^ 3 + D / B + Cs * spinNoise b ^ 2)) * V := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h₁ hU)
          (mul_le_mul_of_nonneg_right h₂ hV)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hU)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hr.le)) hV)

private theorem finish {n L k : ℕ} [NeZero L] {T : ℕ → ℕ}
    [∀ i, NeZero (T i)] {φ ρ : ℝ → ℝ} {c β Cs D M₀ : ℝ}
    {Ag : ℕ → ℝ} {F : FormClass} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {p : ℝ≥0}
    (hp : 1 ≤ p) (hCs : 0 ≤ Cs) (hD : 0 ≤ D) (hM₀ : 0 < M₀)
    (hBlarge : 2 * M₀ + 2 ≤ B k) (hclose : |b k - B k| ≤ M₀)
    (hg : g = fun _ => ordinaryGrid φ L) (hreg : (ordinaryGrid φ L).IsRegular Ag)
    (hform : ∀ i, IsForm F (κ i)) (htower : IsFreeTower g κ C)
    (hBzero : B 0 = β) (hfit : L ^ k ≤ T 0)
    (o : Lattice) (w : Lattice →₀ ℝ)
    (hw : Set.InjOn (fun z => ((rectChain T T).per k).proj (o + z)) w.support) :
    let X := rectChain T T
    let μ := X.locHistoryLaw (n := n) g b β k
    (∀ z : Lattice, SpinLpLe μ p (fun q => fieldDirection (L := L) ρ c B k z (q 0) -
      mobMean (mobAmplitude n β (B k)) (square (fieldCorner (T 0) (T 0) (L ^ k) z)
        (L ^ k)) (q 0)) (D / B k)) →
    (∀ (S : Finset Lattice), Set.InjOn (X.per k).proj S →
      ∃ R : S → X.LocHistory k n → ℝ,
        (∀ z, SpinLpLe μ p (R z) (Cs * spinNoise (b k) ^ 2)) ∧
        ∀ (a : S → ℝ), (∀ z, 0 ≤ a z) → (∑ z, a z) = 1 →
          SpinLpLe μ p (fun q => ∑ z, a z •
            (spinMeanVector 0 (L ^ k) (spinAmplitude n 1 (B 0) (B k)) X z.val none (q 0) -
              spinCellMean (L ^ k) z.val none (fun x =>
                ∑ y, (∑' v : {v // (X.per k).proj v = y}, predChain g C 0 k x v.1) •
                  (q (Fin.last k) y : Amb n)) -
              R z q • (q (Fin.last k) ((X.per k).proj z.val) : Amb n)))
            (Cs * (spinNoise (b k) * Real.sqrt (∑ z, a z ^ 2) + spinNoise (b k) ^ 3))) →
    eLpNorm (fun q => Real.sqrt (B k) •
      ((∑ z ∈ w.support, w z • fieldDirection (L := L) ρ c B k (o + z) (q 0)) -
        ∑ z ∈ w.support, w z • ∑' v, fieldAveragePred g C L k v •
          X.fieldObserved (Fin.last k) o q (z + v))) (p : ℝ≥0∞) μ ≤
      ENNReal.ofReal ((20 * Cs + D + 1) * (Real.sqrt (∑ z ∈ w.support, w z ^ 2) +
        (Real.sqrt (B k))⁻¹ * ∑ z ∈ w.support, |w z|)) := by
  classical
  intro X μ hlocal hspin
  have hBpos : 0 < B k := by linarith
  have hb : 1 ≤ b k := by have := abs_le.mp hclose; linarith
  let S := w.support.image (fun z => o + z)
  have hS : Set.InjOn (X.per k).proj S := by
    intro x hx y hy he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [hw hu hv he]
  let w' : S → ℝ := fun z => w (z.val - o)
  obtain ⟨R, hR, hcmp⟩ := hspin S hS
  let y (z : S) (q : X.LocHistory k n) := fieldDirection (L := L) ρ c B k z.val (q 0)
  let x (z : S) (q : X.LocHistory k n) := mobMean (mobAmplitude n β (B k))
    (square (fieldCorner (T 0) (T 0) (L ^ k) z.val) (L ^ k)) (q 0)
  let pred (z : S) (q : X.LocHistory k n) := ∑' v,
    fieldAveragePred g C L k v • (q (Fin.last k) ((X.per k).proj (z.val + v)) : Amb n)
  let e (z : S) (q : X.LocHistory k n) : Amb n := q (Fin.last k) ((X.per k).proj z.val)
  have hloc (z : S) : SpinLpLe μ p (fun q => y z q - x z q) (D / B k) :=
    hlocal z.val
  have hx (z : S) (q : X.LocHistory k n) :
      spinMeanVector 0 (L ^ k) (spinAmplitude n 1 (B 0) (B k)) X z.val none (q 0) =
        x z q := by
    rw [hBzero]
    exact mean_eq hfit hfit z.val _ (q 0)
  have hpred (z : S) (q : X.LocHistory k n) :
      spinCellMean (L ^ k) z.val none (fun x =>
        ∑ y, (∑' v : {v // (X.per k).proj v = y}, predChain g C 0 k x v.1) •
          (q (Fin.last k) y : Amb n)) = pred z q := by
    dsimp [pred]
    rw [hg] at htower ⊢
    exact linear_eq hreg hform htower (X.per k).proj z.val (q (Fin.last k))
  have hcmp (c : S → ℝ) (hc : ∀ z, 0 ≤ c z) (hm : ∑ z, c z = 1) :
      SpinLpLe μ p (fun q => ∑ z, c z • (x z q - pred z q - R z q • e z q))
        ((Cs * spinNoise (b k)) * Real.sqrt (∑ z, c z ^ 2) + Cs * spinNoise (b k) ^ 3) := by
    have hh := hcmp c hc hm
    simp_rw [hx, hpred] at hh
    convert hh using 1
    ring
  have he (z : S) : StronglyMeasurable (e z) := by
    apply Continuous.stronglyMeasurable
    dsimp [e]
    fun_prop
  have hnoise : 0 ≤ spinNoise (b k) := by unfold spinNoise; positivity
  have h := combine hp w' y x pred e R (by positivity) (by positivity) (by positivity)
    (by positivity) hloc hR he (fun z q => by simp [e]) hcmp
  have H := h.smul (Real.sqrt (B k))
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at H
  have H' := H.mono (scale_budget hM₀ hCs hD
    (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _) hBlarge
    hclose)
  have HH := H'.2
  have sum_translate {E : Type} [AddCommMonoid E] (f : Lattice → E) :
      (∑ z : S, f z.val) = ∑ z ∈ w.support, f (o + z) := by
    rw [Finset.sum_coe_sort]
    exact Finset.sum_image (fun a _ b _ h => add_left_cancel h)
  have hsquares : (∑ z : S, w' z ^ 2) = ∑ z ∈ w.support, w z ^ 2 := by
    simpa [w'] using sum_translate (fun z => w (z - o) ^ 2)
  have habs : (∑ z : S, |w' z|) = ∑ z ∈ w.support, |w z| := by
    simpa [w'] using sum_translate (fun z => |w (z - o)|)
  rw [hsquares, habs] at HH
  convert HH using 1
  congr 1
  funext q
  simp only [Pi.smul_apply, y, pred]
  rw [sum_translate (fun z => w (z - o) • fieldDirection (L := L) ρ c B k z (q 0)),
    sum_translate (fun z => w (z - o) • ∑' v,
      fieldAveragePred g C L k v • (q (Fin.last k) ((X.per k).proj (z + v)) : Amb n))]
  simp [fieldDirection, TorusChain.fieldObserved, add_assoc]


theorem FieldObservedAverage.proof_of (hDir : MobDirectionCloseness.Stmt) :
    FieldObservedAverage.Stmt := by
  classical
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Ls, hLs, spin⟩ := SpinMeanLinearComparison.proof n hn φ hφ F
  obtain ⟨Ld, hLd, dir⟩ := hDir n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, mean⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  let L₀ := max 4 (max Ls (max Ld Lm))
  refine ⟨L₀, le_max_left .., ?_⟩
  intro L _ hL hdy K A σ hA hreg κ C O ε P D M₀ hP hM₀
  have h4 : 4 ≤ L := (le_max_left ..).trans hL
  have hsL : Ls ≤ L := (le_max_left Ls _).trans ((le_max_right 4 _).trans hL)
  have hdL : Ld ≤ L := (le_max_left Ld Lm).trans ((le_max_right Ls _).trans
    ((le_max_right 4 _).trans hL))
  have hmL : Lm ≤ L := (le_max_right Ld Lm).trans ((le_max_right Ls _).trans
    ((le_max_right 4 _).trans hL))
  obtain ⟨Hd, hHd, dir⟩ := dir L hdL hdy K A σ hA hreg κ C O ε P D M₀ hP hM₀
  obtain ⟨Hm, hHm, mean⟩ := mean L hmL hdy K A σ hA hreg κ C O ε P D M₀ hP hM₀
  refine ⟨max Hd Hm, hHd.trans (le_max_left ..), ?_⟩
  intro H hH
  obtain ⟨c₀, hc₀, dir⟩ := dir H ((le_max_left ..).trans hH)
  refine ⟨c₀, hc₀, ?_⟩
  intro c hc ρ hρ p hp
  let p' : ℝ≥0 := ⟨p, by linarith⟩
  have hp' : 1 ≤ p' := by exact_mod_cast (show 1 ≤ p by linarith)
  have hpc : (p' : ℝ≥0∞) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  obtain ⟨Cs, Ps, hCs, hPs, spin⟩ := spin L hsL hdy K σ A P D H M₀ hA p' hp'
  obtain ⟨Cd, Pd, hCd, hPd, dir⟩ := dir c hc ρ hρ p 1 hp zero_lt_one
  obtain ⟨Cm, Pm, hCm, hPm, mean⟩ := mean H ((le_max_right ..).trans hH) p hp
  obtain ⟨Bsmooth, hBsmooth, smooth⟩ := MobTelescope.small_epsilon c (hc₀.trans_le hc)
  let P₀ := max Ps (max Pd Pm)
  refine ⟨20 * Cs + (Cd + Cm) + 1, P₀, by positivity,
    hPs.trans_le (le_max_left ..), ?_⟩
  intro Pper hPper
  obtain ⟨Bs, hBs, spin⟩ := spin Pper ((le_max_left ..).trans hPper)
  obtain ⟨Bd, hBd, dir⟩ := dir Pper ((le_max_left Pd Pm).trans
    ((le_max_right Ps _).trans hPper))
  obtain ⟨Bm, hBm, mean⟩ := mean Pper ((le_max_right Pd Pm).trans
    ((le_max_right Ps _).trans hPper))
  let B₀ := max Bs (max Bd (max Bm (max Bsmooth (2 * M₀ + 2))))
  refine ⟨B₀, hBs.trans_le (le_max_left ..), ?_⟩
  intro β b B Y s setup k t _ hk hBk T X had margin o w hw
  have hBs' : Bs ≤ B k := (le_max_left Bs _).trans hBk
  have hBd' : Bd ≤ B k := (le_max_left Bd _).trans ((le_max_right Bs _).trans hBk)
  have hBm' : Bm ≤ B k := (le_max_left Bm _).trans ((le_max_right Bd _).trans
    ((le_max_right Bs _).trans hBk))
  have hBsm : Bsmooth ≤ B k := (le_max_left Bsmooth _).trans ((le_max_right Bm _).trans
    ((le_max_right Bd _).trans ((le_max_right Bs _).trans hBk)))
  have hBlarge : 2 * M₀ + 2 ≤ B k := (le_max_right Bsmooth _).trans
    ((le_max_right Bm _).trans ((le_max_right Bd _).trans ((le_max_right Bs _).trans hBk)))
  have hBpos : 0 < B k := by linarith
  have hwin := window_of_margin h4 margin
  have hrem (i : ℕ) (hi : i ≤ k) : IsRemaining n β ((L : ℝ) ^ i) (B i) :=
    (setup.strength i (hi.trans hk)).2.1
  have hBzero := MobTelescope.remaining_zero hn (hrem 0 (Nat.zero_le _))
  have hsm (i : ℕ) (hi : i ≤ k) : 1 < B i ∧ 3 * c * mobEpsilon (B i) < 1 / 2 := by
    have hBi := hBsm.trans (SpinPredictionBounds.remaining_anti hn (by omega : 2 ≤ L)
      (hrem i hi) (hrem k le_rfl) hi)
    exact ⟨hBsmooth.trans_le hBi, smooth _ hBi⟩
  have hregular (i : ℕ) (hi : i < k) : (K.grid i).IsRegular Ag ∧ 0 < b i := by
    refine ⟨by rw [setup.grid]; exact hreg.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) setup.h_large
      (setup.strength i (hi.le.trans hk)).1)
  let μ := X.locHistoryLaw (n := n) K.grid b β k
  have hpres := Tools.history_level_measurePreserving (β := β) hn had.compatible hregular 0
  have hz := MobMeanProof.locMarginal_zero_rect (t := T) (w := T) (by omega : 0 < n)
    K.grid b β
  change MeasurePreserving (fun q : X.LocHistory k n => q 0) μ
    (X.locMarginal K.grid b β 0) at hpres
  change X.locMarginal K.grid b β 0 = _ at hz
  rw [hz] at hpres
  have hloc (z : Lattice) : SpinLpLe μ p' (fun q =>
      fieldDirection (L := L) ρ c B k z (q 0) -
        mobMean (mobAmplitude n β (B k))
          (square (fieldCorner (T 0) (T 0) (L ^ k) z) (L ^ k)) (q 0))
        ((Cd + Cm) / B k) := by
    let a := fieldCorner (T 0) (T 0) (L ^ k) z
    have hd := dir β b B Y setup k hBd' (T 0) (T 0) hwin a
    have hm := (mean β b B Y setup k hBm' (T 0) (T 0) hwin a).1
    rw [← hpc, Real.rpow_neg hBpos.le, Real.rpow_one, ← div_eq_mul_inv] at hd
    rw [← hpc] at hm
    have hh := local_error (by omega : 2 ≤ L) hρ (hc₀.trans_le hc) hsm hp'
      (div_nonneg hCd hBpos.le) (div_nonneg hCm hBpos.le) a _ hd hm
    rw [← add_div] at hh
    exact hh.pullback hpres
  let M (j : ℕ) : Prop :=
    let T := towerSide L t j
    let X := rectChain T T
    X.IsAdmitted K.grid s A j → LocMargin L s.N j (T 0) (T 0) (B j) Pper →
    ∀ (S : Finset Lattice), Set.InjOn (X.per j).proj S →
      ∃ R : S → X.LocHistory j n → ℝ,
        (∀ z, SpinLpLe (X.locHistoryLaw K.grid b β j) p' (R z) (Cs * spinNoise (b j)^2)) ∧
        ∀ (a : S → ℝ), (∀ z, 0 ≤ a z) → (∑ z, a z) = 1 →
          SpinLpLe (X.locHistoryLaw K.grid b β j) p' (fun q => ∑ z, a z •
            (spinMeanVector 0 (L ^ k) (spinAmplitude n 1 (B 0) (B j)) X z.val none (q 0) -
              spinCellMean (L ^ k) z.val none (fun x =>
                ∑ y, (∑' v : {v // (X.per j).proj v = y}, predChain K.grid C 0 k x v.1) •
                  (q (Fin.last j) y : Amb n)) -
              R z q • (q (Fin.last j) ((X.per j).proj z.val) : Amb n)))
            (Cs * (spinNoise (b j) * Real.sqrt (∑ z, a z ^ 2) + spinNoise (b j) ^ 3))
  have hcmp : M (0 + k) := by
    intro had' margin' S hs
    exact spin s.N β b B Y κ C (SpinMeanSetup.ofRegular setup) 0 k
      (by simpa only [Nat.zero_add] using hk) (by simpa only [Nat.zero_add] using hBs')
      t t had' margin' S hs (fun _ => none)
  have hcmp' : M k := by simpa only [Nat.zero_add] using hcmp
  have h := finish (n := n) (ρ := ρ) (c := c) hp' hCs.le (add_nonneg hCd hCm) hM₀
    hBlarge (setup.strength k hk).2.2 setup.grid hreg.1 setup.form setup.tower hBzero
    hwin.2.2.2.2.1 o w hw hloc (hcmp' had margin)
  rw [hpc] at h
  exact h

end
end SigmaModel
