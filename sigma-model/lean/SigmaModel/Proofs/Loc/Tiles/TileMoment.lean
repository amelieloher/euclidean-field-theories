module

public import SigmaModel.Statements.Loc.Tiles
import SigmaModel.Proofs.Loc.Tiles.Transfer
import SigmaModel.Proofs.Loc.Tiles.Norms
import SigmaModel.Proofs.Loc.Chessboard.Chessboard
import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
import Mathlib.Tactic.LinearCombination

/-! `LocTileMoment`, the translated tile estimate (L3220–L3224, L3228–L3239). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

namespace LocTileProof

variable {n a b W : ℕ} [NeZero a] [NeZero b] [NeZero W]

private noncomputable def disseminated (β : ℝ)
    (o : Site (2 * a * W) (2 * b * W)) (F : LocTileTest W n) : ℝ :=
  ∫ q, ∏ z : Site (2 * a) (2 * b), F (locMirrorTile W o z q)
    ∂torusLaw β (2 * a * W) (2 * b * W) n

private theorem disseminated_translate (hn : 0 < n) (β : ℝ)
    (o : Site (2 * a * W) (2 * b * W)) {F : LocTileTest W n} (hF : Measurable F) :
    disseminated β o F = disseminated (a := a) (b := b) β 0 F := by
  let μ := torusLaw β (2 * a * W) (2 * b * W) n
  let T (q : Config (Site (2 * a * W) (2 * b * W)) n) (x) := q (o + x)
  let f (q : Config (Site (2 * a * W) (2 * b * W)) n) :=
    ∏ z : Site (2 * a) (2 * b), F (locMirrorTile W 0 z q)
  have hf : Measurable f :=
    Finset.measurable_prod _ fun z _ => hF.comp (measurable_mirrorTile 0 z)
  have hT : MeasurePreserving T μ μ := preserve_translation hn β o
  unfold disseminated
  change _ = ∫ q, f q ∂μ
  conv_rhs =>
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun q => Finset.prod_congr rfl fun z _ => ?_)
  congr 1
  funext j
  simp [locMirrorTile, locTileView, T, add_assoc]

private theorem disseminated_eq (hn : 3 ≤ n) (β : ℝ)
    {F : LocTileTest W n} (hF : F.IsAdmissible) :
    disseminated (a := a) (b := b) β 0 F =
      (mirrorNumerator β a b W F).toReal / partitionFn β (2 * a * W) (2 * b * W) n := by
  let f (q : Config (Site (2 * a * W) (2 * b * W)) n) :=
    ∏ z : Site (2 * a) (2 * b), F (locMirrorTile W 0 z q)
  have hf : Measurable f :=
    Finset.measurable_prod _ fun z _ => hF.1.comp (measurable_mirrorTile 0 z)
  have h₀ (q) : 0 ≤ f q := Finset.prod_nonneg fun _ _ => (hF.2.choose_spec _).1
  change (∫ q, f q ∂torusLaw β (2 * a * W) (2 * b * W) n) = _
  rw [integral_torusLaw hn β hf h₀]
  unfold mirrorNumerator
  simp_rw [f, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (hF.2.choose_spec _).1)]

private theorem mirrorNumerator_ne_top (hn : 3 ≤ n) (β : ℝ)
    {F : LocTileTest W n} (hF : F.IsAdmissible) :
    mirrorNumerator β a b W F ≠ ∞ := by
  let t := 2 * a * W
  let w := 2 * b * W
  let ρ := productUnif (Site t w) n
  let D (q : Config (Site t w) n) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  obtain ⟨C, hC⟩ := hF.2
  let K := ENNReal.ofReal C ^ Fintype.card (Site (2 * a) (2 * b))
  have hK : K ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hD : (∫⁻ q, D q ∂ρ) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (PartitionPositive.proof n (by omega) β t w).1
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have h : mirrorNumerator β a b W F ≤ (∫⁻ q, D q ∂ρ) * K := by
    unfold mirrorNumerator torusNumerator
    rw [← lintegral_mul_const K (measurable_weight β)]
    refine lintegral_mono fun q => mul_le_mul' le_rfl ?_
    exact (Finset.prod_le_prod fun z _ => ENNReal.ofReal_le_ofReal (hC _).2).trans_eq
      (by simp [K])
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hD hK) h

private theorem pressure_ratio (hn : 3 ≤ n) {β p : ℝ} (hβ : 0 < β)
    (hp : IsPressure n β p) (hW : 2 ≤ W) :
    partitionFn β (2 * W) (2 * W) n ^ (a * b) /
      partitionFn β (2 * a * W) (2 * b * W) n ≤
      Real.exp (excess n β p (2 * W) (2 * W) / 4) ^ (2 * a * (2 * b)) := by
  let t := 2 * a * W
  let w := 2 * b * W
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (NeZero.ne b)
  have ht : 3 ≤ t := by
    dsimp [t]
    exact (by omega : 3 ≤ 2 * W).trans (Nat.mul_le_mul_right W (by omega))
  have hw : 3 ≤ w := by
    dsimp [w]
    exact (by omega : 3 ≤ 2 * W).trans (Nat.mul_le_mul_right W (by omega))
  have hbig := (LocRectanglePressure.proof n hn β p hβ hp t w ht hw).1
  have hZ := (PartitionPositive.proof n (by omega) β t w).2
  have hZ₀ := (PartitionPositive.proof n (by omega) β (2 * W) (2 * W)).2
  change partitionFn β (2 * W) (2 * W) n ^ (a * b) / partitionFn β t w n ≤ _
  rw [← Real.exp_log hZ₀, ← Real.exp_log hZ, ← Real.exp_nat_mul, ← Real.exp_sub,
    ← Real.exp_nat_mul, Real.exp_le_exp]
  unfold excess at hbig ⊢
  dsimp [t, w] at hbig ⊢
  push_cast at hbig ⊢
  linear_combination hbig

private theorem disseminated_bound (hn : 3 ≤ n) {β p : ℝ} (hβ : 0 < β)
    (hp : IsPressure n β p) (hW : 2 ≤ W)
    (o : Site (2 * a * W) (2 * b * W)) {F : LocTileTest W n} (hF : F.IsAdmissible) :
    disseminated β o F ≤
      (Real.exp (excess n β p (2 * W) (2 * W) / 4) * tileNorm β F) ^ (2 * a * (2 * b)) := by
  let Z₀ := partitionFn β (2 * W) (2 * W) n
  let Z := partitionFn β (2 * a * W) (2 * b * W) n
  have hZ₀ : 0 < Z₀ := (PartitionPositive.proof n (by omega) β (2 * W) (2 * W)).2
  have hZ : 0 < Z := (PartitionPositive.proof n (by omega) β _ _).2
  have h₄ := four_mirror_bound (by omega : 0 < n) β hF
  change disseminated (a := 1) (b := 1) β 0 F ≤ _ at h₄
  rw [disseminated_eq hn β hF] at h₄
  have hsmall : (mirrorNumerator β 1 1 W F).toReal ≤ Z₀ * (tileNorm β F) ^ 4 := by
    simpa only [mul_comm] using (div_le_iff₀ hZ₀).mp h₄
  have hfinite := mirrorNumerator_ne_top (a := 1) (b := 1) hn β hF
  have hcompare := ENNReal.toReal_mono (ENNReal.pow_ne_top hfinite (n := a * b))
    (mirror_numerator_bound (a := a) (b := b) (by omega : 0 < n) hβ.le W hF.1)
  rw [ENNReal.toReal_pow] at hcompare
  rw [disseminated_translate (by omega) β o hF.1, disseminated_eq hn β hF]
  have hm : 4 * (a * b) = 2 * a * (2 * b) := by ring
  calc
    _ ≤ ((mirrorNumerator β 1 1 W F).toReal) ^ (a * b) / Z :=
      div_le_div_of_nonneg_right hcompare hZ.le
    _ ≤ (Z₀ * (tileNorm β F) ^ 4) ^ (a * b) / Z :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ENNReal.toReal_nonneg hsmall _) hZ.le
    _ = (Z₀ ^ (a * b) / Z) * (tileNorm β F) ^ (2 * a * (2 * b)) := by
      rw [mul_pow, ← pow_mul, hm]
      ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pressure_ratio hn hβ hp hW)
        (pow_nonneg (show 0 ≤ tileNorm β F from ENNReal.toReal_nonneg) _)

end LocTileProof

open LocTileProof

theorem LocTileMoment.proof : LocTileMoment.Stmt := by
  classical
  intro n hn β p hβ hp a b W _ _ _ hW o I F hF μ ν g
  let t := 2 * a * W
  let w := 2 * b * W
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β t w
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (NeZero.ne b)
  have ht : 3 ≤ t := (by omega : 3 ≤ 2 * W).trans (Nat.mul_le_mul_right W (by omega))
  have hw : 3 ≤ w := (by omega : 3 ≤ 2 * W).trans (Nat.mul_le_mul_right W (by omega))
  have he (d : Fin 2) : if d = 0 then Even t else Even w := by
    fin_cases d
    · exact ⟨a * W, by dsimp [t]; ring⟩
    · exact ⟨b * W, by dsimp [w]; ring⟩
  let G (z : Site (2 * a) (2 * b)) : LocTileTest W n :=
    if z ∈ I then F z ∘ tileFlip (z.1.val % 2 == 1) (z.2.val % 2 == 1) else fun _ => 1
  have hG (z) : (G z).IsAdmissible := by
    by_cases hz : z ∈ I
    · have h := hF z hz
      simp only [G, ite_eq_left hz]
      exact ⟨h.1.comp (measurable_tileFlip _ _), h.2.imp fun C hC x => hC _⟩
    · simpa only [G, ite_eq_right hz] using
        (show LocTileTest.IsAdmissible (fun _ : Config (Fin W × Fin W) n => (1 : ℝ)) from
          ⟨measurable_const, ⟨1, fun _ => ⟨zero_le_one, le_rfl⟩⟩⟩)
  have hch := LocChessboardLaw.proof n a b W hn hW μ
    (fun o d => (preserve_reflection (n := n) (by omega) β o d).map_eq)
    (fun o d => LocReflectionProof.bare_positive (n := n) (by omega) hβ.le ht hw o d (he d))
    o G hG
  let m := 2 * a * (2 * b)
  let H (z : Site (2 * a) (2 * b)) : ℝ :=
    if z ∈ I then Real.exp (g / 4) * tileNorm β (F z) else 1
  have hH (z) : 0 ≤ H z := by
    by_cases hz : z ∈ I
    · simp only [H, ite_eq_left hz]
      exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    · simp [H, hz]
  have hterm (z) : disseminated β o (G z) ≤ H z ^ m := by
    by_cases hz : z ∈ I
    · have hh := disseminated_bound hn hβ hp hW o (hG z)
      have hN : tileNorm β (G z) = tileNorm β (F z) := by
        simpa only [G, ite_eq_left hz] using tileNorm_flip (by omega) β (hF z hz)
          (z.1.val % 2 == 1) (z.2.val % 2 == 1)
      simpa only [hN, H, ite_eq_left hz] using hh
    · simp [disseminated, G, H, hz]
  have hleft (q : Config (Site t w) n) :
      (∏ z, G z (locMirrorTile W o z q)) =
      ∏ z ∈ I, F z (locTileView W
        (o + ((↑(W * z.1.val) : ZMod t), (↑(W * z.2.val) : ZMod w))) false false q) := by
    rw [← Fintype.prod_ite_mem I]
    apply Finset.prod_congr rfl
    intro z _
    by_cases hz : z ∈ I
    · simp only [G, ite_eq_left hz, Function.comp_apply, locMirrorTile]
      apply congrArg (F z)
      rw [← tileFlip_view _ (z.1.val % 2 == 1) (z.2.val % 2 == 1) q]
      exact tileFlip_involutive _ _ _
    · simp [G, hz]
  have hright : (∏ z, H z) = ∏ z ∈ I, Real.exp (g / 4) * tileNorm β (F z) := by
    rw [← Fintype.prod_ite_mem I]
  change (∫ q, ∏ z, G z (locMirrorTile W o z q) ∂μ) ^ m ≤
    ∏ z, disseminated β o (G z) at hch
  have hprod : (∏ z, disseminated β o (G z)) ≤ ∏ z, H z ^ m := by
    refine Finset.prod_le_prod₀ (fun z _ => ?_) (fun z _ => hterm z)
    exact integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => ((hG z).2.choose_spec _).1
  have hfinal : (∫ q, ∏ z, G z (locMirrorTile W o z q) ∂μ) ^ m ≤ (∏ z, H z) ^ m :=
    hch.trans (hprod.trans_eq (Finset.prod_pow _ _ _))
  have hnonneg : 0 ≤ ∫ q, ∏ z, G z (locMirrorTile W o z q) ∂μ :=
    integral_nonneg fun _ => Finset.prod_nonneg fun z _ => ((hG z).2.choose_spec _).1
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hle := (pow_le_pow_iff_left₀ hnonneg (Finset.prod_nonneg fun z _ => hH z) hm).mp hfinal
  simpa only [hleft, hright, tileNorm] using hle

end SigmaModel
