module

public import KPZ.Defs.Sec08
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.FeynmanKac.PairLaw
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.Bridge

/-!
# Bridge integration over the cuts

Iterate the bridge split of the proof of Lemma 8.7 with a measurable test of
the cut positions.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.CutsProof

open Foundations.Measurability Foundations.FeynmanKac

private theorem clamp_apply_of_mem {s t u : ℝ} (hu : u ∈ Icc s t) (X : Path) :
    Path.clamp s t X u = X u := by
  change X (max s (min t u)) = X u
  rw [min_eq_right hu.2, max_eq_right hu.1]

private theorem ae_bridge_left (s t : ℝ) (x y : Plane) :
    ∀ᵐ b ∂stdBridge, bridgePath s t x y b s = x := by
  filter_upwards [Foundations.split_bridge_endpoints] with b hb
  change x + (_ : ℝ) • (y - x) + Real.sqrt (t - s) • b _ = x
  simp [sub_self, Set.projIcc, hb.1]

private theorem integrate_halves (s r t : ℝ) (x y z : Plane)
    {G : Path → ℝ≥0∞} {H : Plane × Path → ℝ≥0∞}
    (hG : Measurable G) (hH : Measurable H) :
    (∫⁻ b, G (bridgePath s r x z b.1) *
        H (bridgePath r t z y b.2 r, bridgePath r t z y b.2) ∂stdBridge.prod stdBridge) =
      (∫⁻ X, G X ∂bridge s r x z) * ∫⁻ X, H (z, X) ∂bridge r t z y := by
  have hL : Measurable (bridgePath s r x z) :=
    (measurable_bridgePath s r).comp ((measurable_const (a := (x, z))).prodMk measurable_id)
  have hR : Measurable (bridgePath r t z y) :=
    (measurable_bridgePath r t).comp ((measurable_const (a := (z, y))).prodMk measurable_id)
  have hFz : Measurable fun b : C(unitInterval, Plane) × C(unitInterval, Plane) =>
      G (bridgePath s r x z b.1) *
        H (bridgePath r t z y b.2 r, bridgePath r t z y b.2) :=
    (hG.comp (hL.comp measurable_fst)).mul (hH.comp
      (((ContinuousMap.measurable_eval r).comp (hR.comp measurable_snd)).prodMk
        (hR.comp measurable_snd)))
  rw [lintegral_prod _ hFz.aemeasurable]
  have hHz : Measurable fun X => H (z, X) := hH.comp measurable_prodMk_left
  rw [bridge, bridge, lintegral_map hG hL, lintegral_map hHz hR]
  calc
    _ = ∫⁻ b₁, G (bridgePath s r x z b₁) *
          ∫⁻ b₂, H (z, bridgePath r t z y b₂) ∂stdBridge ∂stdBridge := by
      refine lintegral_congr fun b₁ => ?_
      calc
        _ = ∫⁻ b, G (bridgePath s r x z b₁) * H (z, bridgePath r t z y b) ∂stdBridge :=
          lintegral_congr_ae ((ae_bridge_left r t z y).mono fun b hb => by
            dsimp only
            rw [hb])
        _ = _ := lintegral_const_mul _ (hHz.comp hR)
    _ = _ := lintegral_mul_const _ (hG.comp hL)

private theorem lintegral_bridge_cut {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (x y : Plane) {G : Path → ℝ≥0∞} {H : Plane × Path → ℝ≥0∞}
    (hG : Measurable G) (hH : Measurable H) :
    (∫⁻ X, G (Path.clamp s r X) * H (X r, Path.clamp r t X) ∂bridge s t x y) =
      ∫⁻ z, joinDensity s r t x y z *
        ((∫⁻ X, G X ∂bridge s r x z) * ∫⁻ X, H (z, X) ∂bridge r t z y) := by
  let T (p : Path × Path) := G p.1 * H (p.2 r, p.2)
  have hT : Measurable T := (hG.comp measurable_fst).mul
    (hH.comp (((ContinuousMap.measurable_eval r).comp measurable_snd).prodMk measurable_snd))
  let C (X : Path) := (Path.clamp s r X, Path.clamp r t X)
  have hC : Measurable C := (KPZ.measurable_clamp s r).prodMk (KPZ.measurable_clamp r t)
  calc
    _ = ∫⁻ p, T p ∂(bridge s t x y).map C := by
      rw [lintegral_map hT hC]
      simp only [T, C, clamp_apply_of_mem ⟨le_rfl, hrt.le⟩]
    _ = ∫⁻ p, T (halves s r t x y p)
          ∂(((volume : Measure Plane).withDensity (joinDensity s r t x y)).prod
            (stdBridge.prod stdBridge)) := by
      rw [show (bridge s t x y).map C = _ from pair_law hsr hrt x y,
        lintegral_map hT (measurable_halves s r t x y)]
    _ = _ := by
      have hF : Measurable fun p => T (halves s r t x y p) :=
        hT.comp (measurable_halves s r t x y)
      have hdens := measurable_joinDensity s r t x y
      rw [lintegral_prod _ hF.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hdens
        hF.lintegral_prod_right']
      refine lintegral_congr fun z => congrArg (joinDensity s r t x y z * ·) ?_
      exact integrate_halves s r t x y z hG hH

/-- Integration of a test after separating its first coordinate. -/
private theorem lintegral_cons {k : ℕ} {f : (Fin (k + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z) = ∫⁻ a : Plane, ∫⁻ z : Fin k → Plane, f (Fin.cons a z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Plane) 0
  calc
    _ = ∫⁻ p, f (e.symm p) := he.symm.lintegral_map_equiv f e.symm
    _ = _ := by
      change (∫⁻ p, f (e.symm p) ∂(volume : Measure Plane).prod volume) = _
      have hm : Measurable fun p => f (e.symm p) := hf.comp e.symm.measurable
      rw [lintegral_prod _ hm.aemeasurable]
      refine lintegral_congr fun a => lintegral_congr fun z => ?_
      change f (Fin.insertNth 0 a z) = f (Fin.cons a z)
      rw [Fin.insertNth_zero']

/-- The spatial endpoints of the pieces are measurable functions of the cut positions. -/
public theorem measurable_cutPositions {k : ℕ} (x y : Plane) (i : Fin (k + 2)) :
    Measurable fun z : Fin k → Plane => cutPositions x y z i := by
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun a => ?_) j) i
  · simpa only [cutPositions, Fin.cons_zero] using measurable_const (a := x)
  · simpa only [cutPositions, Fin.cons_succ, Fin.snoc_last] using measurable_const (a := y)
  · simpa only [cutPositions, Fin.cons_succ, Fin.snoc_castSucc] using measurable_pi_apply a

private theorem lintegral_fin_zero (f : (Fin 0 → Plane) → ℝ≥0∞) (z : Fin 0 → Plane) :
    (∫⁻ w, f w) = f z := by
  have h : f = fun _ => f z := funext fun w => congrArg f (Subsingleton.elim w z)
  rw [h, lintegral_const]
  simp [volume_pi]

private theorem cutPositions_cons {k : ℕ} (x y a : Plane) (z : Fin k → Plane) (i : Fin (k + 2)) :
    cutPositions x y (Fin.cons a z) i.succ = cutPositions a y z i := by
  simp only [cutPositions, Fin.cons_succ]
  rw [Fin.cons_snoc_eq_snoc_cons]

private theorem measurable_pieceProduct {k : ℕ} (r : Fin (k + 2) → ℝ) (x y : Plane)
    (W : Fin (k + 1) → Path → ℝ≥0∞) (hW : ∀ j, Measurable (W j)) :
    Measurable fun z : Fin k → Plane => ∏ j : Fin (k + 1),
      ENNReal.ofReal (heatKernel (r j.succ - r j.castSucc)
        (cutPositions x y z j.succ - cutPositions x y z j.castSucc)) *
      ∫⁻ X, W j X ∂bridge (r j.castSucc) (r j.succ)
        (cutPositions x y z j.castSucc) (cutPositions x y z j.succ) := by
  refine Finset.measurable_prod _ fun j _ => ?_
  have h₁ := measurable_cutPositions x y j.castSucc
  have h₂ := measurable_cutPositions x y j.succ
  refine (ENNReal.measurable_ofReal.comp ?_).mul
    ((KPZ.measurable_bridge_integral _ _ (hW j)).comp (h₁.prodMk h₂))
  unfold heatKernel
  fun_prop

private theorem heatKernel_mul_joinDensity {s r t : ℝ} (hsr : s < r) (hrt : r < t)
    (x y z : Plane) :
    ENNReal.ofReal (heatKernel (t - s) (y - x)) * joinDensity s r t x y z =
      ENNReal.ofReal (heatKernel (r - s) (z - x)) *
        ENNReal.ofReal (heatKernel (t - r) (y - z)) := by
  have hs := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 (hsr.trans hrt)) (y - x)
  have hr := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 hsr) (z - x)
  rw [joinDensity, ← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul hr.le]
  congr 1
  field_simp

/-- Multiply by the full heat kernel and integrate the individual pieces against their heat kernels. -/
private theorem bridge_cut_integral {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : StrictMono r)
    (x y : Plane) (W : Fin (k + 1) → Path → ℝ≥0∞) (hW : ∀ j, Measurable (W j))
    (φ : (Fin k → Plane) → ℝ≥0∞) (hφ : Measurable φ) :
    ENNReal.ofReal (heatKernel (r (Fin.last (k + 1)) - r 0) (y - x)) *
      (∫⁻ X, (∏ j : Fin (k + 1), W j (Path.clamp (r j.castSucc) (r j.succ) X)) *
          φ (fun i => X (r i.castSucc.succ)) ∂bridge (r 0) (r (Fin.last (k + 1))) x y) =
      ∫⁻ z : Fin k → Plane, (∏ j : Fin (k + 1),
        ENNReal.ofReal (heatKernel (r j.succ - r j.castSucc)
          (cutPositions x y z j.succ - cutPositions x y z j.castSucc)) *
        ∫⁻ X, W j X ∂bridge (r j.castSucc) (r j.succ)
          (cutPositions x y z j.castSucc) (cutPositions x y z j.succ)) * φ z := by
  induction k generalizing x y with
  | zero =>
    let z : Fin 0 → Plane := finZeroElim
    have hz (X : Path) : (fun i : Fin 0 => X (r i.castSucc.succ)) = z := Subsingleton.elim _ _
    rw [lintegral_fin_zero _ z]
    have hone (f : Fin (0 + 1) → ℝ≥0∞) : (∏ j, f j) = f 0 := Fin.prod_univ_one f
    simp only [hone, hz]
    have hst : r 0 < r (Fin.last 1) := hr (show (0 : Fin 2) < Fin.last 1 by decide)
    have hc : Measurable (bridgePath (r 0) (r (Fin.last 1)) x y) :=
      (measurable_bridgePath _ _).comp ((measurable_const (a := (x, y))).prodMk measurable_id)
    have hfun : Measurable fun X => W 0 (Path.clamp (r 0) (r (Fin.last 1)) X) * φ z :=
      ((hW 0).comp (KPZ.measurable_clamp _ _)).mul measurable_const
    have heq : (∫⁻ X, W 0 (Path.clamp (r 0) (r (Fin.last 1)) X) * φ z
        ∂bridge (r 0) (r (Fin.last 1)) x y) = (∫⁻ X, W 0 X
        ∂bridge (r 0) (r (Fin.last 1)) x y) * φ z := by
      unfold bridge
      rw [lintegral_map hfun hc, lintegral_map (hW 0) hc]
      simp only [KPZ.clamp_bridgePath hst]
      exact lintegral_mul_const _ ((hW 0).comp hc)
    change ENNReal.ofReal (heatKernel (r (Fin.last 1) - r 0) (y - x)) *
      (∫⁻ X, W 0 (Path.clamp (r 0) (r (Fin.last 1)) X) * φ z
        ∂bridge (r 0) (r (Fin.last 1)) x y) = _
    rw [heq, mul_assoc]
    rfl
  | succ k ih =>
    let r' : Fin (k + 2) → ℝ := fun i => r i.succ
    let s := r 0
    let u := r' 0
    let t := r (Fin.last (k + 2))
    have hr' : StrictMono r' := fun _ _ h => hr (Fin.succ_lt_succ_iff.2 h)
    have hsu : s < u := hr (show (0 : Fin (k + 3)) < (0 : Fin (k + 2)).succ from Nat.zero_lt_succ _)
    have hut : u < t := hr (show (0 : Fin (k + 2)).succ < Fin.last (k + 2) from by
      change 1 < k + 2
      omega)
    let H (p : Plane × Path) :=
      (∏ j : Fin (k + 1), W j.succ (Path.clamp (r' j.castSucc) (r' j.succ) p.2)) *
        φ (Fin.cons p.1 fun i => p.2 (r' i.castSucc.succ))
    have hH : Measurable H := by
      apply Measurable.mul
      · exact Finset.measurable_prod _ fun j _ =>
          (hW j.succ).comp ((KPZ.measurable_clamp _ _).comp measurable_snd)
      · apply hφ.comp
        apply measurable_pi_iff.2
        intro i
        refine Fin.cases (by simpa only [H, Fin.cons_zero] using measurable_fst) (fun j => ?_) i
        simp only [Fin.cons_succ]
        exact (ContinuousMap.measurable_eval _).comp measurable_snd
    have hWsplit : (∫⁻ X, (∏ j : Fin (k + 2), W j (Path.clamp (r j.castSucc) (r j.succ) X)) *
        φ (fun i => X (r i.castSucc.succ)) ∂bridge s t x y) =
        ∫⁻ X, W 0 (Path.clamp s u X) * H (X u, Path.clamp u t X) ∂bridge s t x y := by
      refine lintegral_congr fun X => ?_
      rw [Fin.prod_univ_succ, mul_assoc]
      congr 1
      unfold H
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [KPZ.clamp_clamp_right]
        · rw [Fin.castSucc_succ]
        · exact hr.monotone (by change 1 ≤ j.val + 1; omega)
        · exact hr.monotone (Fin.le_last _)
        · exact hr.monotone (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_succ _))
      · congr 1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp only [Fin.cons_succ, r', Fin.castSucc_succ]
          rw [KPZ.clamp_eval_inside
            (hr.monotone (by change 1 ≤ j.val + 2; omega)) (hr.monotone (Fin.le_last _))]
    change _ * (∫⁻ X, _ ∂bridge s t x y) = _
    have hcons := lintegral_cons (show Measurable (fun z => _ * φ z) from
      (measurable_pieceProduct r x y W hW).mul hφ)
    rw [hWsplit, lintegral_bridge_cut hsu hut x y (hW 0) hH,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      hcons]
    refine lintegral_congr fun a => ?_
    have hIH := ih r' hr' a y (fun j => W j.succ) (fun j => hW j.succ)
      (fun z => φ (Fin.cons a z)) (hφ.comp (measurable_pi_iff.2 fun i =>
        Fin.cases (by simpa only [Fin.cons_zero] using measurable_const (a := a))
          (fun j => by simpa only [Fin.cons_succ] using measurable_pi_apply j) i))
    have hheat := heatKernel_mul_joinDensity hsu hut x y a
    calc
      _ = (ENNReal.ofReal (heatKernel (u - s) (a - x)) *
            ∫⁻ X, W 0 X ∂bridge s u x a) *
          (ENNReal.ofReal (heatKernel (t - u) (y - a)) *
            ∫⁻ X, H (a, X) ∂bridge u t a y) := by
        rw [← mul_assoc, hheat]
        ac_rfl
      _ = _ := by
        change _ * (_ * (∫⁻ X, (∏ j : Fin (k + 1),
          W j.succ (Path.clamp (r' j.castSucc) (r' j.succ) X)) *
          φ (Fin.cons a fun i => X (r' i.castSucc.succ)) ∂bridge u t a y)) = _
        rw [show t = r' (Fin.last (k + 1)) from rfl, hIH, ← lintegral_const_mul'']
        · refine lintegral_congr fun z => ?_
          conv_rhs => rw [Fin.prod_univ_succ, mul_assoc]
          congr 1
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fin.castSucc_succ, cutPositions_cons, cutPositions_cons]
        · exact ((measurable_pieceProduct r' a y (fun j => W j.succ) (fun j => hW j.succ)).mul
            (hφ.comp (measurable_pi_iff.2 fun i =>
              Fin.cases (by simpa only [Fin.cons_zero] using measurable_const (a := a))
                (fun j => by simpa only [Fin.cons_succ] using measurable_pi_apply j) i))).aemeasurable

/-- Evaluation at the cut times is jointly measurable as a finite family. -/
public theorem measurable_cutValues {k : ℕ} (r : Fin (k + 2) → ℝ) :
    Measurable fun (X : Path) (i : Fin k) => X (r i.castSucc.succ) :=
  measurable_pi_iff.2 fun _ => ContinuousMap.measurable_eval _

/-- The clamped bridge has the prescribed endpoints almost surely. -/
public theorem ae_cutPositions {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : StrictMono r) (x y : Plane) :
    ∀ᵐ X ∂bridge (r 0) (r (Fin.last (k + 1))) x y,
      ∀ i, cutPositions x y (fun j => X (r j.castSucc.succ)) i = X (r i) := by
  let s := r 0
  let t := r (Fin.last (k + 1))
  have hs : s < t := hr (show (0 : Fin (k + 2)) < Fin.last (k + 1) by
    change 0 < k + 1
    omega)
  have hc : Measurable (bridgePath s t x y) :=
    (measurable_bridgePath s t).comp ((measurable_const (a := (x, y))).prodMk measurable_id)
  have hL : ∀ᵐ X ∂bridge s t x y, X s = x := by
    apply (ae_map_iff hc.aemeasurable (measurableSet_eq_fun
      (ContinuousMap.measurable_eval s) measurable_const)).2
    exact ae_bridge_left s t x y
  have hR : ∀ᵐ X ∂bridge s t x y, X t = y := by
    apply (ae_map_iff hc.aemeasurable (measurableSet_eq_fun
      (ContinuousMap.measurable_eval t) measurable_const)).2
    filter_upwards [Foundations.split_bridge_endpoints] with b hb
    change x + (_ : ℝ) • (y - x) + Real.sqrt (t - s) • b _ = y
    rw [div_self (sub_ne_zero.mpr hs.ne')]
    simp [Set.projIcc, hb.2]
  filter_upwards [hL, hR] with X hXl hXr i
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun a => ?_) j) i
  · exact hXl.symm
  · rw [cutPositions, Fin.cons_succ, Fin.snoc_last]
    exact hXr.symm
  · simp only [cutPositions, Fin.cons_succ, Fin.snoc_castSucc]

/-- The free cut density is strictly positive when the times are strictly increasing. -/
public theorem bridgeCutDensity_pos {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : StrictMono r)
    (x y : Plane) (z : Fin k → Plane) : 0 < bridgeCutDensity r x y z := by
  unfold bridgeCutDensity
  apply div_pos (Finset.prod_pos fun i _ => KPZ.Foundations.HeightHeat.kernel_pos
    (sub_pos.2 (hr (Fin.castSucc_lt_succ (i := i)))) _)
  exact KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 (hr (by
    change 0 < k + 1
    omega))) _

/-- The free cut density is measurable. -/
public theorem measurable_bridgeCutDensity {k : ℕ} (r : Fin (k + 2) → ℝ) (x y : Plane) :
    Measurable (bridgeCutDensity r x y) := by
  unfold bridgeCutDensity
  apply Measurable.div_const
  refine Finset.measurable_prod _ fun j _ => ?_
  have h₁ := measurable_cutPositions x y j.castSucc
  have h₂ := measurable_cutPositions x y j.succ
  unfold heatKernel
  fun_prop

/-- The bridge integral after disintegration at all cuts, with the normalized heat-kernel density. -/
public theorem bridge_cut_integral_density {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : StrictMono r)
    (x y : Plane) (W : Fin (k + 1) → Path → ℝ≥0∞) (hW : ∀ j, Measurable (W j))
    (φ : (Fin k → Plane) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ X, (∏ j : Fin (k + 1), W j (Path.clamp (r j.castSucc) (r j.succ) X)) *
          φ (fun i => X (r i.castSucc.succ)) ∂bridge (r 0) (r (Fin.last (k + 1))) x y) =
      ∫⁻ z : Fin k → Plane, (ENNReal.ofReal (bridgeCutDensity r x y z) *
        ∏ j : Fin (k + 1), ∫⁻ X, W j X ∂bridge (r j.castSucc) (r j.succ)
          (cutPositions x y z j.castSucc) (cutPositions x y z j.succ)) * φ z := by
  let h := heatKernel (r (Fin.last (k + 1)) - r 0) (y - x)
  have hp : 0 < h := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 (hr (by
    change 0 < k + 1
    omega))) _
  have hn : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  apply (ENNReal.mul_right_inj hn ENNReal.ofReal_ne_top).1
  dsimp only [h]
  rw [bridge_cut_integral r hr x y W hW φ hφ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have hpos (j : Fin (k + 1)) : 0 < heatKernel (r j.succ - r j.castSucc)
      (cutPositions x y z j.succ - cutPositions x y z j.castSucc) :=
    KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.2 (hr (Fin.castSucc_lt_succ (i := j)))) _
  have he : ENNReal.ofReal h * ENNReal.ofReal (bridgeCutDensity r x y z) =
      ∏ j : Fin (k + 1), ENNReal.ofReal (heatKernel (r j.succ - r j.castSucc)
        (cutPositions x y z j.succ - cutPositions x y z j.castSucc)) := by
    rw [← ENNReal.ofReal_mul hp.le, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (hpos j).le)]
    congr 1
    unfold bridgeCutDensity
    change h * (_ / h) = _
    field_simp
  rw [← mul_assoc, ← mul_assoc, he, Finset.prod_mul_distrib]

/-- The free law of the cut positions is absolutely continuous with respect to volume. -/
public theorem cutValues_absolutelyContinuous {k : ℕ} (r : Fin (k + 2) → ℝ) (hr : StrictMono r)
    (x y : Plane) :
    (bridge (r 0) (r (Fin.last (k + 1))) x y).map (fun X i => X (r i.castSucc.succ)) ≪
      (volume : Measure (Fin k → Plane)) := by
  have hm := measurable_cutValues r
  have he : (bridge (r 0) (r (Fin.last (k + 1))) x y).map
      (fun X i => X (r i.castSucc.succ)) =
      (volume : Measure (Fin k → Plane)).withDensity (fun z =>
        ENNReal.ofReal (bridgeCutDensity r x y z)) := by
    ext B hB
    rw [← lintegral_indicator_one hB, lintegral_map (measurable_one.indicator hB) hm]
    have hi := bridge_cut_integral_density r hr x y (fun _ _ => 1) (fun _ => measurable_one)
      (B.indicator 1) (measurable_one.indicator hB)
    simp only [Finset.prod_const_one, one_mul, lintegral_one, measure_univ, mul_one] at hi
    rw [hi, withDensity_apply _ hB, ← lintegral_indicator hB]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ B <;> simp [hz]
  rw [he]
  exact withDensity_absolutelyContinuous _ _

end KPZ.CutsProof
